import Mathlib

/-! Local verification of the comparison and threshold gadgets in the
parameterized reduction from partitioned subgraph isomorphism. -/
namespace ScanThreshold
inductive Side where | left | right deriving DecidableEq
open Side
abbrev Q := Fin 3

def swap : Side → Q → Q
  | left, q => if q=0 then 1 else if q=1 then 0 else 2
  | right, q => if q=0 then 0 else if q=1 then 2 else 1

def gate (s : Side) (b : Bool) (q : Q) := if b then swap s q else q
def finish (q : Q) : Q := if q=0 then 1 else 0
theorem cancel : ∀ s a b q, gate s b (gate s a q) = gate s (xor a b) q := by
  intro s
  cases s <;> decide

theorem single_marker (j t : ℕ) :
    xor (decide (t<j)) (decide (t≤j)) = decide (t=j) := by
  rcases lt_trichotomy t j with h|h|h
  · simp [h, Nat.le_of_lt h, ne_of_lt h]
  · simp [h]
  · simp [Nat.not_lt.mpr h.le, Nat.not_le.mpr h, ne_of_gt h]

abbrev Record := Side × Bool × Bool

def markers : List Record → List Side
  | [] => []
  | (s,a,b)::rs => if xor a b then s::markers rs else markers rs

def records : List Record → Q → Q
  | [], q => q
  | (s,a,b)::rs, q => records rs (gate s b (gate s a q))
theorem active_only (rs : List Record) (q : Q) :
    records rs q = (markers rs).foldl (fun u s => swap s u) q := by
  induction rs generalizing q with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨s,a,b⟩
    rw [records, cancel, ih]
    cases e : xor a b <;> simp [markers,gate,e]

theorem check_order (rs : List Record) (q : Q) (live : q=0 ∨ q=1) :
    (markers rs = [left,right] → finish (records rs q) = q) ∧
    (markers rs = [right,left] → finish (records rs q) = 0) := by
  rw [active_only]
  constructor <;> intro h <;> rw [h] <;> rcases live with rfl|rfl <;> decide

def nextAnchor (q : Q) (b : Bool) : Q :=
  if q=0 then 0 else if b then 2 else if q=1 then 1 else 0

def copyBit (q : Q) (b : Bool) : Q :=
  if (q=1 ∧ b=false) ∨ (q=2 ∧ b=true) then q else 0

theorem copy_block (q : Q) (b : Bool) (rest : List Bool) :
    rest.foldl copyBit (nextAnchor q b) =
      if rest.all (· == b) then nextAnchor q b else 0 := by
  have dead (ls : List Bool) : ls.foldl copyBit 0 = 0 := by
    induction ls with
    | nil => rfl
    | cons h t ih => simpa [copyBit] using ih
  have same : ∀ q b, copyBit (nextAnchor q b) b = nextAnchor q b := by decide
  have diff : ∀ q a b, a ≠ b → copyBit (nextAnchor q b) a = 0 := by decide
  induction rest with
  | nil => simp
  | cons a t ih =>
    by_cases h : a=b
    · simp [h,same,ih]
    · simp [h,diff q a b h,dead]

/-- A group must switch exactly once to true before its end. -/
theorem anchors (bits : List Bool) :
    bits.foldl nextAnchor 1 = 2 ↔
      ∃ a b : ℕ, bits = List.replicate a false ++ true :: List.replicate b true := by
  have dead (ls : List Bool) : ls.foldl nextAnchor 0 = 0 := by
    induction ls with
    | nil => rfl
    | cons h t ih => simpa [nextAnchor] using ih
  have after (ls : List Bool) : ls.foldl nextAnchor 2 = 2 ↔ ∃ b : ℕ, ls = List.replicate b true := by
    induction ls with
    | nil => exact ⟨fun _ => ⟨0,rfl⟩,fun _ => rfl⟩
    | cons h ls ih =>
      cases h
      · simp [nextAnchor,dead]
        intro n
        cases n <;> simp [List.replicate_succ]
      · rw [List.foldl_cons, show nextAnchor 2 true = 2 by decide, ih]
        constructor
        · rintro ⟨n,rfl⟩
          exact ⟨n+1,rfl⟩
        · rintro ⟨n,hn⟩
          cases n with
          | zero => simp at hn
          | succ n => exact ⟨n,by simpa [List.replicate_succ] using hn⟩
  induction bits with
  | nil =>
    simp only [List.foldl_nil, show (1 : Q) ≠ 2 by decide, false_iff, not_exists]
    intro a b
    cases a <;> simp
  | cons h bs ih =>
    cases h
    · change (bs.foldl nextAnchor 1 = 2) ↔ _
      apply Iff.trans ih
      constructor
      · rintro ⟨a,b,rfl⟩
        exact ⟨a+1,b,rfl⟩
      · rintro ⟨a,b,eqn⟩
        cases a with
        | zero => simp at eqn
        | succ a => exact ⟨a,b,by simpa [List.replicate_succ] using eqn⟩
    · rw [List.foldl_cons, show nextAnchor 1 true = 2 by decide, after]
      constructor
      · rintro ⟨b,rfl⟩
        exact ⟨0,b,rfl⟩
      · rintro ⟨a,b,eqn⟩
        cases a with
        | zero => exact ⟨b,by simpa using eqn⟩
        | succ a => simp [List.replicate_succ] at eqn

theorem endpoint_constraints {I J : Type*} (selected : I → ℕ) (edge : J → ℕ × ℕ)
    (ends : J → I × I) :
    (∀ e, edge e = (selected (ends e).1, selected (ends e).2)) ↔
    (∀ e, (edge e).1 ≤ selected (ends e).1 ∧ selected (ends e).1 ≤ (edge e).1 ∧
      (edge e).2 ≤ selected (ends e).2 ∧ selected (ends e).2 ≤ (edge e).2) := by
  constructor
  · intro h e
    simp [h e]
  · intro h e
    obtain ⟨a,b,c,d⟩ := h e
    exact Prod.ext (Nat.le_antisymm a b) (Nat.le_antisymm c d)

#print axioms single_marker
#print axioms check_order
#print axioms copy_block
#print axioms anchors
#print axioms endpoint_constraints
end ScanThreshold
