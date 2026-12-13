import FormalConjecturesForMathlib.Computability.BitstringEncoding
import Mathlib

/-!
# Executable bounded-code streaming search

Credit: @ipt01titus. The generic invariant in Model and the binary encoding
lemmas in Encoding are adapted from @NotoriousPyro's accepted R2.H2 proof
in this repository (Apache 2.0). Their original proof credit is retained.
This file supplies a brute-force search implementation. It does not prove
polynomial update time, a uniform polynomial-space machine, or P ≠ NP.
-/

namespace OMA.PNPUniformStreamingSearch

namespace Model

variable {Code : Type}

def fits (read : Code → ℕ → Bool) (xs : List Bool) (c : Code) : Prop :=
  ∀ i, i < xs.length → xs[i]? = some (read c i)

private theorem fits_snoc (read : Code → ℕ → Bool) (xs : List Bool) (b : Bool) (c : Code) :
    fits read (xs ++ [b]) c ↔ fits read xs c ∧ read c xs.length = b := by
  unfold fits
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [← List.getElem?_append_left hi (l₂ := [b])]
      exact h i (by simp; omega)
    · have hlast := h xs.length (by simp)
      simpa [List.getElem?_append_right (le_refl xs.length)] using hlast.symm
  · rintro ⟨hp, hb⟩ i hi
    by_cases hi' : i < xs.length
    · rw [List.getElem?_append_left hi']
      exact hp i hi'
    · have he : i = xs.length := by simpa using (show i = xs.length by simp at hi; omega)
      subst i
      rw [List.getElem?_append_right (by rfl)]
      simp [hb]

/-- Extension uses only a description of the old prefix, its length, and the next bit.
    A code is admissible when it fits the given description budget. -/
theorem streaming_correct
    (read : Code → ℕ → Bool) (admissible : Code → Prop)
    (start : Code) (hstart : admissible start)
    (extend : Code → ℕ → Bool → Option Code)
    (limit : ℕ)
    (correct : ∀ c k b, k < limit →
      (∀ d, extend c k b = some d →
        admissible d ∧ (∀ i < k, read d i = read c i) ∧ read d k = b) ∧
      ((∃ d, admissible d ∧ (∀ i < k, read d i = read c i) ∧ read d k = b) →
        (extend c k b).isSome)) :
    let run := fun xs : List Bool =>
      xs.foldl (fun (s : ℕ × Option Code) b => (s.1+1, s.2.bind (fun c => extend c s.1 b)))
        (0, some start)
    ∀ xs : List Bool, xs.length ≤ limit →
      (run xs).1 = xs.length ∧
      (∀ c, (run xs).2 = some c → admissible c ∧ fits read xs c) ∧
      ((∃ c, admissible c ∧ fits read xs c) ↔ (run xs).2.isSome) := by
  dsimp
  intro xs
  induction xs using List.reverseRecOn with
  | nil => simp [fits, hstart, show ∃ c, admissible c from ⟨start, hstart⟩]
  | append_singleton xs b ih =>
    intro bound
    have inside : xs.length < limit := by simp only [List.length_append, List.length_singleton] at bound; omega
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    let state := xs.foldl
      (fun (s : ℕ × Option Code) b => (s.1+1, s.2.bind (fun c => extend c s.1 b)))
      (0, some start)
    have passed := ih inside.le
    change state.1 = xs.length ∧ _ at passed
    obtain ⟨hlen, hsound, hcomplete⟩ := passed
    change state.1 + 1 = xs.length + 1 ∧ _ ∧ _
    rw [hlen]
    refine ⟨rfl, ?_, ?_⟩
    · intro d hd
      obtain ⟨c, hc, hcd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hfit⟩ := hsound c hc
      obtain ⟨ha, hold, hb⟩ := (correct c xs.length b inside).1 d hcd
      refine ⟨ha, (fits_snoc read xs b d).mpr ⟨fun i hi => ?_,hb⟩⟩
      rw [hold i hi]
      exact hfit i hi
    · constructor
      · rintro ⟨d, ha, hd⟩
        obtain ⟨hp, hb⟩ := (fits_snoc read xs b d).mp hd
        have hs := hcomplete.mp ⟨d, ha, hp⟩
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
        have hfit := (hsound c hc).2
        have he : ∀ i < xs.length, read d i = read c i :=
          fun i hi => Option.some.inj ((hp i hi).symm.trans (hfit i hi))
        have hn := (correct c xs.length b inside).2 ⟨d, ha, he, hb⟩
        simpa [hc] using hn
      · intro h
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨c, hc, hcd⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, hfit⟩ := hsound c hc
        obtain ⟨ha, hold, hb⟩ := (correct c xs.length b inside).1 d hcd
        refine ⟨d,ha,(fits_snoc read xs b d).mpr ⟨fun i hi => ?_, hb⟩⟩
        rw [hold i hi]
        exact hfit i hi


end Model

/-- An executable enumeration of all bitstrings of length at most B. -/
def codes : ℕ → List (List Bool)
  | 0 => [[]]
  | B + 1 => [] :: ((codes B).map (false :: ·) ++ (codes B).map (true :: ·))

theorem mem_codes (B : ℕ) (w : List Bool) : w ∈ codes B ↔ w.length ≤ B := by
  induction B generalizing w with
  | zero => simp [codes]
  | succ B ih =>
    cases w with
    | nil => simp [codes]
    | cons b w => cases b <;> simp [codes, ih]

theorem codes_count (B : ℕ) : (codes B).length + 1 = 2 ^ (B + 1) := by
  induction B with
  | zero => decide
  | succ B ih =>
    simp only [codes, List.length_cons, List.length_append, List.length_map]
    rw [pow_succ]
    omega

/-- Returns agreement plus a count of the address comparisons performed.
The counter does not measure total machine time or allocation. -/
def comparePrefix (read : List Bool → ℕ → Bool) (old new : List Bool) : ℕ → Bool × ℕ
  | 0 => (true, 0)
  | k + 1 =>
    let r := comparePrefix read old new k
    (r.1 && (read new k == read old k), r.2 + if r.1 then 1 else 0)

theorem comparePrefix_spec (read : List Bool → ℕ → Bool) (old new : List Bool) (k : ℕ) :
    (comparePrefix read old new k).1 = true ↔ ∀ i < k, read new i = read old i := by
  induction k with
  | zero => simp [comparePrefix]
  | succ k ih =>
    simp only [comparePrefix, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h, last⟩ i hi
      by_cases hik : i < k
      · exact h i hik
      · have : i = k := by omega
        simpa only [this] using last
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

theorem comparePrefix_cost_le (read : List Bool → ℕ → Bool) (old new : List Bool) (k : ℕ) :
    (comparePrefix read old new k).2 ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [comparePrefix]
    split <;> omega

theorem comparePrefix_self (read : List Bool → ℕ → Bool) (c : List Bool) (k : ℕ) :
    comparePrefix read c c k = (true, k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [comparePrefix, ih]

def candidate (read : List Bool → ℕ → Bool) (old : List Bool) (k : ℕ) (b : Bool)
    (new : List Bool) : Bool :=
  (comparePrefix read old new k).1 && (read new k == b)

def extend (B : ℕ) (read : List Bool → ℕ → Bool) (old : List Bool) (k : ℕ) (b : Bool) :
    Option (List Bool) :=
  (codes B).find? (candidate read old k b)

theorem candidate_spec (read : List Bool → ℕ → Bool) (old new : List Bool) (k : ℕ) (b : Bool) :
    candidate read old k b new = true ↔
      (∀ i < k, read new i = read old i) ∧ read new k = b := by
  simp [candidate, comparePrefix_spec]

theorem extend_spec (B : ℕ) (read : List Bool → ℕ → Bool) (old : List Bool) (k : ℕ) (b : Bool) :
    (∀ new, extend B read old k b = some new →
      new.length ≤ B ∧ (∀ i < k, read new i = read old i) ∧ read new k = b) ∧
    ((∃ new, new.length ≤ B ∧ (∀ i < k, read new i = read old i) ∧ read new k = b) →
      (extend B read old k b).isSome) := by
  constructor
  · intro new h
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    exact ⟨(mem_codes B new).1 hm, (candidate_spec read old new k b).1 hp⟩
  · rintro ⟨new, hlen, hp⟩
    exact List.find?_isSome.mpr
      ⟨new, (mem_codes B new).2 hlen, (candidate_spec read old new k b).2 hp⟩

def run (B : ℕ) (read : List Bool → ℕ → Bool) (xs : List Bool) : ℕ × Option (List Bool) :=
  xs.foldl (fun s b => (s.1 + 1, s.2.bind (fun c => extend B read c s.1 b))) (0, some [])

theorem run_spec (B : ℕ) (read : List Bool → ℕ → Bool) (xs : List Bool) :
    (run B read xs).1 = xs.length ∧
    (∀ c, (run B read xs).2 = some c → c.length ≤ B ∧ Model.fits read xs c) ∧
    ((∃ c, c.length ≤ B ∧ Model.fits read xs c) ↔ (run B read xs).2.isSome) := by
  exact Model.streaming_correct read (fun c => c.length ≤ B) [] (by simp)
    (extend B read) xs.length (fun c k b _ => extend_spec B read c k b) xs le_rfl

/-- Even equal descriptions require k address comparisons in this scanner. -/
theorem compare_at_exponential_counter (read : List Bool → ℕ → Bool) (c : List Bool) (n : ℕ) :
    (comparePrefix read c c (2 ^ n)).2 = 2 ^ n := by
  rw [comparePrefix_self]

namespace Encoding

open BitstringEncoding Computability

private theorem positive_length (p : PosNum) :
    2 ^ (encodePosNum p).length ≤ 2 * (p : ℕ) := by
  induction p with
  | one => decide
  | bit0 p ih =>
    simp only [encodePosNum, List.length_cons, pow_succ, PosNum.cast_bit0]
    omega
  | bit1 p ih =>
    simp only [encodePosNum, List.length_cons, pow_succ, PosNum.cast_bit1]
    omega

private theorem num_length (u : Num) : 2 ^ (encodeNum u).length ≤ 2 * (u : ℕ) + 1 := by
  cases u with
  | zero => decide
  | pos p => exact (positive_length p).trans (Nat.le_succ _)

theorem counter_bits (n k : ℕ) (h : k ≤ 2^n) : (bitEncode k).length ≤ n + 1 := by
  have hbound : 2 ^ (bitEncode k).length ≤ 2*k+1 := by
    simpa [bitEncode, toEncoding, encodeNat] using num_length (k : Num)
  by_contra! tooMany
  have lower : 2^(n+2) ≤ 2 ^ (bitEncode k).length := by
    gcongr <;> omega
  rw [pow_succ', pow_succ'] at lower
  have pos : 0 < 2^n := by positivity
  omega

private theorem list_bits (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs retained =>
    change (true :: b :: false :: bitEncode xs).length = _
    simp only [List.length_cons, retained]
    omega

abbrev State := List Bool × ℕ × Bool × List Bool

theorem encoded_state (arity code : List Bool) (counter : ℕ) (live : Bool) :
    (bitEncode ((arity, counter, live, code) : State)).length =
      6 * arity.length + 2 * (bitEncode counter).length + 3 * code.length + 5 := by
  change (delimit (bitEncode arity) ++ (delimit (bitEncode counter) ++
    (delimit (bitEncode live) ++ bitEncode code))).length = _
  have one : (bitEncode live).length = 1 := rfl
  simp only [List.length_append, length_delimit, list_bits, one]
  omega


end Encoding


open BitstringEncoding

/-- The reader is one supplied function for every arity and code. -/
abbrev Reader := List Bool → List Bool → ℕ → Bool

def pack (arity : List Bool) (counter : ℕ) (code : List Bool) : List Bool :=
  bitEncode ((arity, counter, true, code) : Encoding.State)

def unpack (s : List Bool) : Encoding.State :=
  (bitDecode s).getD ([], 0, false, [])

theorem unpack_pack (arity code : List Bool) (counter : ℕ) :
    unpack (pack arity counter code) = (arity, counter, true, code) := by
  simp [unpack, pack]

theorem pack_nonempty (arity code : List Bool) (counter : ℕ) :
    (pack arity counter code).isEmpty = false := by
  have positive : 0 < (pack arity counter code).length := by
    rw [pack, Encoding.encoded_state]
    omega
  cases h : pack arity counter code with
  | nil => simp [h] at positive
  | cons _ _ => rfl

def serialize (arity : List Bool) (s : ℕ × Option (List Bool)) : List Bool :=
  s.2.elim [] (pack arity s.1)

def initialState (arity : List Bool) : List Bool := pack arity 0 []

def update (read : Reader) (input : List Bool × Bool) : List Bool :=
  if input.1.isEmpty then [] else
    let s := unpack input.1
    if s.2.2.1 then
      (extend ((s.1.length + 1) ^ 4) (read s.1) s.2.2.2 s.2.1 input.2).elim []
        (pack s.1 (s.2.1 + 1))
    else []

def result (s : List Bool) : Bool := !s.isEmpty

theorem update_serialize (read : Reader) (arity : List Bool)
    (s : ℕ × Option (List Bool)) (b : Bool) :
    update read (serialize arity s, b) =
      serialize arity (s.1 + 1, s.2.bind (fun c =>
        extend ((arity.length + 1) ^ 4) (read arity) c s.1 b)) := by
  rcases s with ⟨k, flag⟩
  cases flag with
  | none => rfl
  | some c =>
    simp [serialize, update, pack_nonempty, unpack_pack]

def runBits (read : Reader) (arity xs : List Bool) : List Bool :=
  xs.foldl (fun s b => update read (s, b)) (initialState arity)

theorem runBits_serialize (read : Reader) (arity xs : List Bool) :
    runBits read arity xs =
      serialize arity (run ((arity.length + 1) ^ 4) (read arity) xs) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    change (xs ++ [b]).foldl (fun s b => update read (s,b)) (initialState arity) = _
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change update read (runBits read arity xs,b) = _
    rw [ih, update_serialize]
    simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem result_serialize (arity : List Bool) (s : ℕ × Option (List Bool)) :
    result (serialize arity s) = true ↔ s.2.isSome := by
  rcases s with ⟨k, flag⟩
  cases flag <;> simp [result, serialize, pack_nonempty]

/-- One executable update function works for all arities. Its persistent
 state contains only the arity, a binary counter, and one bounded code. -/
theorem runBits_correct (read : Reader) (arity xs : List Bool) :
    result (runBits read arity xs) = true ↔
      ∃ c : List Bool, c.length ≤ (arity.length + 1) ^ 4 ∧ Model.fits (read arity) xs c := by
  rw [runBits_serialize, result_serialize]
  exact (run_spec ((arity.length + 1) ^ 4) (read arity) xs).2.2.symm

/-- This bounds the serialized state between updates, not the workspace
 or time consumed while computing an update. -/
theorem retained_state_bound (read : Reader) (arity xs : List Bool)
    (hxs : xs.length ≤ 2 ^ arity.length) :
    (runBits read arity xs).length ≤ 3 * (arity.length + 1) ^ 4 + 8 * arity.length + 7 := by
  rw [runBits_serialize]
  let s := run ((arity.length + 1) ^ 4) (read arity) xs
  have hs := run_spec ((arity.length + 1) ^ 4) (read arity) xs
  change s.1 = xs.length ∧ _ at hs
  have hk : s.1 ≤ 2 ^ arity.length := hs.1 ▸ hxs
  change (serialize arity s).length ≤ _
  cases flag : s.2 with
  | none => simp [serialize, flag]
  | some c =>
    have hc : c.length ≤ (arity.length + 1) ^ 4 := (hs.2.1 c flag).1
    have hb := Encoding.counter_bits arity.length s.1 hk
    change (serialize arity s).length ≤ _
    simp only [serialize, flag, Option.elim_some, pack]
    rw [Encoding.encoded_state]
    omega

theorem extend_empty_self (B : ℕ) (read : List Bool → ℕ → Bool) (k : ℕ) :
    extend B read [] k (read [] k) = some [] := by
  cases B <;> simp [extend, codes, candidate, comparePrefix_self]

/-- A prefix described by the empty code really retains that code in
 this specific first-match search order. -/
theorem run_empty_code (B : ℕ) (read : List Bool → ℕ → Bool) (xs : List Bool)
    (hx : Model.fits read xs []) : run B read xs = (xs.length, some []) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    obtain ⟨hp, hb⟩ := (Model.fits_snoc read xs b []).mp hx
    change (xs ++ [b]).foldl _ _ = _
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    change ((run B read xs).1 + 1,
      (run B read xs).2.bind (fun c => extend B read c (run B read xs).1 b)) = _
    rw [ih hp, ← hb]
    simp only [Option.bind_some]
    rw [extend_empty_self]

/-- The scanner performs 2^n-1 address comparisons immediately before
 the final bit of a matching 2^n-bit table when the retained code is empty. -/
theorem last_prefix_scan_cost (read : List Bool → ℕ → Bool) (n : ℕ) :
    (comparePrefix read [] [] (2 ^ n - 1)).2 = 2 ^ n - 1 := by
  rw [comparePrefix_self]


end OMA.PNPUniformStreamingSearch

namespace OMA.PNPCircuitSearchExperiment

open OMA.PNPUniformStreamingSearch

def wire (a b : Bool) : ℕ := 2 * a.toNat + b.toNat

/-- Four bits name the two input wires of one NAND gate. Missing wires
 read false; trailing fragments of fewer than four bits are ignored. -/
def gates : List Bool → List Bool → Bool
  | a :: b :: c :: d :: rest, values =>
      gates rest (values ++ [!(values[wire a b]?.getD false && values[wire c d]?.getD false)])
  | _, values => values.getLast?.getD false

def address (n i : ℕ) : List Bool :=
  List.ofFn fun k : Fin n => Nat.testBit i (n - 1 - k.val)

def read (n : ℕ) (code : List Bool) (i : ℕ) : Bool := gates code (address n i)

def table (n : ℕ) (code : List Bool) : List Bool :=
  List.ofFn fun i : Fin (2 ^ n) => read n code i.val

def tables (n : ℕ) : List (List Bool) :=
  (codes (2 ^ n)).filter fun w => w.length == 2 ^ n

def search (n B : ℕ) (t : List Bool) : Bool := (run B (read n) t).2.isSome

def direct (n B : ℕ) (t : List Bool) : Bool :=
  (codes B).any fun c => table n c == t

def images (n B : ℕ) : List (List Bool) := ((codes B).map (table n)).eraseDups

def parity3 : List Bool := [false, true, true, false, true, false, false, true]

structure Summary where
  arity : ℕ
  budget : ℕ
  codeCount : ℕ
  tableCount : ℕ
  accepted : ℕ
  rejected : ℕ
  distinctImages : ℕ
  agreesWithDirect : Bool
  parityRejected : Bool
  deriving Lean.ToJson

def summary (n B : ℕ) : Summary :=
  let rows := (tables n).map fun t => (search n B t, direct n B t)
  { arity := n, budget := B, codeCount := (codes B).length,
    tableCount := rows.length,
    accepted := (rows.filter fun r => r.1).length,
    rejected := (rows.filter fun r => !r.1).length,
    distinctImages := (images n B).length,
    agreesWithDirect := rows.all fun r => r.1 == r.2,
    parityRejected := !search n B parity3 }

def originalBudgetResults : List Bool :=
  (tables 1).map fun t => result (runBits (fun u c i => read u.length c i) [false] t)

end OMA.PNPCircuitSearchExperiment

def main : IO Unit := do
  let start ← IO.monoMsNow
  let s := OMA.PNPCircuitSearchExperiment.summary 3 8
  IO.println ("EXPERIMENT=" ++ (Lean.toJson s).compress)
  IO.println ("ORIGINAL_N1=" ++ (Lean.toJson OMA.PNPCircuitSearchExperiment.originalBudgetResults).compress)
  IO.println ("DEFAULT_N2_CODE_COUNT=" ++ toString (2 ^ ((2 + 1)^4 + 1) - 1 : ℕ))
  IO.println ("EXECUTION_MS=" ++ toString ((← IO.monoMsNow) - start))

namespace OMA.PNPCircuitSearchExperiment

open OMA.PNPUniformStreamingSearch

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem parity3_search_rejected : search 3 8 parity3 = false := by decide

theorem parity3_no_short_code :
    ¬ ∃ code : List Bool, code.length ≤ 8 ∧ Model.fits (read 3) parity3 code := by
  intro h
  have live : search 3 8 parity3 = true := (run_spec 8 (read 3) parity3).2.2.mp h
  rw [parity3_search_rejected] at live
  cases live

theorem each_short_code_misses_parity (code : List Bool) (hc : code.length ≤ 8) :
    ∃ i : ℕ, i < 8 ∧ parity3[i]? ≠ some (read 3 code i) := by
  by_contra! h
  exact parity3_no_short_code ⟨code, hc, fun i hi => h i (by simpa only [parity3, List.length_cons,
    List.length_nil] using hi)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem image_count_23 : (images 3 8).length = 23 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem original_n1_all_accepted : originalBudgetResults = [true, true, true, true] := by decide

/-- The excluded finite-model function still has a direct two-XOR formula. -/
def xorParity3 : List Bool := List.ofFn fun i : Fin 8 =>
  Bool.xor (Nat.testBit i.val 2)
    (Bool.xor (Nat.testBit i.val 1) (Nat.testBit i.val 0))

theorem parity3_two_xor : xorParity3 = parity3 := by decide

/-- Derived symbolically from codes_count; the enormous list is not built. -/
theorem default_n2_enumeration_size :
    (codes 81).length = 4835703278458516698824703 := by
  have h := codes_count 81
  norm_num at h
  omega

#print axioms parity3_search_rejected
#print axioms parity3_no_short_code
#print axioms each_short_code_misses_parity
#print axioms image_count_23
#print axioms original_n1_all_accepted
#print axioms parity3_two_xor
#print axioms default_n2_enumeration_size

end OMA.PNPCircuitSearchExperiment
