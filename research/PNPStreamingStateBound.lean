import Mathlib

/-!
# State count for finite-language streaming recognition

A prefix-trie recognizer and a finite encoding of its states. This elementary
upper bound is relevant to the state-count-only variant of R2.H3. It makes no
claim that the encoded transition function is uniformly polynomial-time.
-/

namespace OMA.PNPStreamingStateBound

/-- Prefixes of words in the finite family. -/
def prefixes (T : Finset (List Bool)) : Finset (List Bool) :=
  T.biUnion fun t => t.inits.toFinset

theorem mem_prefixes (T : Finset (List Bool)) (w : List Bool) :
    w ∈ prefixes T ↔ ∃ t ∈ T, w <+: t := by
  simp [prefixes, List.mem_inits]

theorem mem_prefixes_of_mem {T : Finset (List Bool)} {w : List Bool} (h : w ∈ T) :
    w ∈ prefixes T :=
  (mem_prefixes T w).2 ⟨w, h, List.prefix_rfl⟩

theorem prefix_closed {T : Finset (List Bool)} {w : List Bool} {b : Bool}
    (h : w ++ [b] ∈ prefixes T) : w ∈ prefixes T := by
  obtain ⟨t, ht, hp⟩ := (mem_prefixes T _).1 h
  exact (mem_prefixes T _).2 ⟨t, ht, (List.prefix_append w [b]).trans hp⟩

abbrev State (T : Finset (List Bool)) := Option {w : List Bool // w ∈ prefixes T}

/-- The extra none state is the rejecting sink. -/
def canonical (T : Finset (List Bool)) (w : List Bool) : State T :=
  if h : w ∈ prefixes T then some ⟨w, h⟩ else none

def step (T : Finset (List Bool)) : State T → Bool → State T
  | none, _ => none
  | some w, b => canonical T (w.val ++ [b])

def output (T : Finset (List Bool)) : State T → Bool
  | none => false
  | some w => decide (w.val ∈ T)

def run (T : Finset (List Bool)) (w : List Bool) : State T :=
  w.foldl (step T) (canonical T [])

theorem step_canonical (T : Finset (List Bool)) (w : List Bool) (b : Bool) :
    step T (canonical T w) b = canonical T (w ++ [b]) := by
  by_cases hw : w ∈ prefixes T
  · simp [canonical, hw, step]
  · have hwb : w ++ [b] ∉ prefixes T := fun h => hw (prefix_closed h)
    simp [canonical, hw, hwb, step]

theorem run_eq_canonical (T : Finset (List Bool)) (w : List Bool) :
    run T w = canonical T w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    change (w ++ [b]).foldl (step T) (canonical T []) = _
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change step T (run T w) b = _
    rw [ih, step_canonical]

theorem recognizes (T : Finset (List Bool)) (w : List Bool) :
    output T (run T w) = true ↔ w ∈ T := by
  rw [run_eq_canonical]
  by_cases hw : w ∈ prefixes T
  · simp [canonical, hw, output]
  · have hnot : w ∉ T := fun h => hw (mem_prefixes_of_mem h)
    simp [canonical, hw, output, hnot]

theorem prefix_count_bound (T : Finset (List Bool)) (N : ℕ)
    (hlen : ∀ t ∈ T, t.length ≤ N) :
    (prefixes T).card ≤ T.card * (N + 1) := by
  calc
    (prefixes T).card ≤ ∑ t ∈ T, t.inits.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, (N + 1) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have hc := List.toFinset_card_le (l := t.inits)
      rw [List.length_inits] at hc
      exact hc.trans (Nat.add_le_add_right (hlen t ht) 1)
    _ = T.card * (N + 1) := by simp

theorem state_count (T : Finset (List Bool)) :
    Fintype.card (State T) = (prefixes T).card + 1 := by
  simp [State]

theorem state_count_bound (T : Finset (List Bool)) (N : ℕ)
    (hlen : ∀ t ∈ T, t.length ≤ N) :
    Fintype.card (State T) ≤ T.card * (N + 1) + 1 := by
  rw [state_count]
  exact Nat.add_le_add_right (prefix_count_bound T N hlen) 1

/-- Every word family of at most 2^B words of length at most 2^n admits
 state names of at most B+n+2 bits. -/
theorem state_count_power_bound (T : Finset (List Bool)) (B n : ℕ)
    (hcard : T.card ≤ 2 ^ B) (hlen : ∀ t ∈ T, t.length ≤ 2 ^ n) :
    Fintype.card (State T) ≤ 2 ^ (B + n + 2) := by
  have hn : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  calc
    Fintype.card (State T) ≤ T.card * (2 ^ n + 1) + 1 := state_count_bound T _ hlen
    _ ≤ 2 ^ B * (2 ^ n + 1) + 1 := by gcongr
    _ ≤ 2 ^ B * 2 ^ (n + 1) + 1 := by
      gcongr
      rw [pow_succ]
      omega
    _ = 2 ^ (B + n + 1) + 1 := by
      simpa only [Nat.add_assoc] using
        congrArg (fun z : ℕ => z + 1) (pow_add 2 B (n + 1)).symm
    _ ≤ 2 ^ (B + n + 2) := by
      rw [show B + n + 2 = (B + n + 1) + 1 by omega, pow_succ]
      have hp : 0 < 2 ^ (B + n + 1) := by positivity
      omega

/-- Renumbering the finite recognizer yields a transition function on actual
 bounded-width state names. There is no complexity or uniformity bound. -/
theorem exists_encoded_recognizer (T : Finset (List Bool)) (bits : ℕ)
    (hcount : Fintype.card (State T) ≤ 2 ^ bits) :
    ∃ (init : Fin (2 ^ bits)) (next : Fin (2 ^ bits) → Bool → Fin (2 ^ bits))
      (out : Fin (2 ^ bits) → Bool),
      ∀ w : List Bool, out (w.foldl next init) = true ↔ w ∈ T := by
  classical
  let enc : State T → Fin (2 ^ bits) :=
    fun s => Fin.castLE hcount ((Fintype.equivFin (State T)) s)
  have he : Function.Injective enc :=
    (Fin.castLE_injective hcount).comp (Fintype.equivFin (State T)).injective
  let dec := Function.invFun enc
  have hd : Function.LeftInverse dec enc := Function.leftInverse_invFun he
  let next := fun s b => enc (step T (dec s) b)
  refine ⟨enc (canonical T []), next, fun s => output T (dec s), ?_⟩
  have lift (w : List Bool) :
      w.foldl next (enc (canonical T [])) = enc (run T w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w b ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih]
      change enc (step T (dec (enc (run T w))) b) = enc (run T (w ++ [b]))
      rw [hd]
      simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
  intro w
  rw [lift]
  change output T (dec (enc (run T w))) = true ↔ w ∈ T
  rw [hd]
  exact recognizes T w

/-- All Boolean words with length at most B, represented by length and bits. -/
abbrev ShortCode (B : ℕ) := (l : Fin (B + 1)) × (Fin l.val → Bool)

def codeWord {B : ℕ} (c : ShortCode B) : List Bool := List.ofFn c.2

theorem codeWord_length {B : ℕ} (c : ShortCode B) : (codeWord c).length ≤ B := by
  simp only [codeWord, List.length_ofFn]
  exact Nat.le_of_lt_succ c.1.isLt

theorem every_short_word (B : ℕ) (w : List Bool) (hw : w.length ≤ B) :
    ∃ c : ShortCode B, codeWord c = w := by
  refine ⟨⟨⟨w.length, by omega⟩, w.get⟩, ?_⟩
  exact List.ofFn_get w

theorem sum_powers_two (m : ℕ) : (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem short_code_count (B : ℕ) : Fintype.card (ShortCode B) + 1 = 2 ^ (B + 1) := by
  have h := sum_powers_two (B + 1)
  simpa [ShortCode, Fintype.card_sigma, Fin.sum_univ_eq_sum_range] using h

def codeImages (B : ℕ) (render : List Bool → List Bool) : Finset (List Bool) :=
  Finset.univ.image fun c : ShortCode B => render (codeWord c)

theorem mem_codeImages (B : ℕ) (render : List Bool → List Bool) (w : List Bool) :
    w ∈ codeImages B render ↔ ∃ code : List Bool, code.length ≤ B ∧ render code = w := by
  constructor
  · intro h
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp h
    exact ⟨codeWord c, codeWord_length c, hc⟩
  · rintro ⟨code, hlen, hcode⟩
    obtain ⟨c, hc⟩ := every_short_word B code hlen
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, by simpa only [hc] using hcode⟩

theorem codeImages_count (B : ℕ) (render : List Bool → List Bool) :
    (codeImages B render).card ≤ 2 ^ (B + 1) := by
  have h := Finset.card_image_le (s := Finset.univ) (f := fun c : ShortCode B => render (codeWord c))
  have hc := short_code_count B
  simp only [Finset.card_univ] at h
  exact h.trans (by omega)

/-- At each fixed n, every image family of codes of length <=B has a
 one-pass recognizer whose state names need only B+n+3 bits. -/
theorem short_code_image_recognizer (B n : ℕ) (render : List Bool → List Bool)
    (hlen : ∀ code : List Bool, code.length ≤ B → (render code).length ≤ 2 ^ n) :
    ∃ (init : Fin (2 ^ (B + n + 3)))
      (next : Fin (2 ^ (B + n + 3)) → Bool → Fin (2 ^ (B + n + 3)))
      (out : Fin (2 ^ (B + n + 3)) → Bool),
      ∀ w : List Bool, out (w.foldl next init) = true ↔
        ∃ code : List Bool, code.length ≤ B ∧ render code = w := by
  have image_len : ∀ t ∈ codeImages B render, t.length ≤ 2 ^ n := by
    intro t ht
    obtain ⟨code, hc, rfl⟩ := (mem_codeImages B render t).1 ht
    exact hlen code hc
  have count := state_count_power_bound (codeImages B render) (B + 1) n
    (codeImages_count B render) image_len
  have count' : Fintype.card (State (codeImages B render)) ≤ 2 ^ (B + n + 3) := by
    have same : B + 1 + n + 2 = B + n + 3 := by omega
    rw [same] at count
    exact count
  obtain ⟨start, next, out, correct⟩ :=
    exists_encoded_recognizer (codeImages B render) (B + n + 3) count'
  exact ⟨start, next, out, fun w => (correct w).trans (mem_codeImages B render w)⟩

#print axioms recognizes
#print axioms state_count_bound
#print axioms state_count_power_bound
#print axioms exists_encoded_recognizer
#print axioms short_code_count
#print axioms mem_codeImages
#print axioms short_code_image_recognizer

end OMA.PNPStreamingStateBound
