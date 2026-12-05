import PNPScanStreamRows

/-! Guards give each scanner three reachable and pairwise distinguishable states.
The first two bits are s,p; the final bit z is shared as well. -/
namespace ScanStreamThreeLive
open ScanStreamRows
variable {I : Type}

abbrev State := Option Bool

def startA (s p : Bool) : State :=
  if s then some true else if p then none else some false

def startB (s p : Bool) : State := if s then none else some p

def stepA (q : State) (bit expected : Bool) : State :=
  match q with
  | none => none
  | some true => some true
  | some false => if bit = expected then some false else none

def stepB (q : State) (bit mask : Bool) : State := q.map fun t => xor t (mask && bit)

def endA (q : State) (z : Bool) := q == some z
def endB (q : State) (z : Bool) := q == some (!z)

def runA (x w : I → Bool) (is : List I) (q : State) : State :=
  is.foldl (fun u i => stepA u (w i) (x i)) q
def runB (y w : I → Bool) (is : List I) (q : State) : State :=
  is.foldl (fun u i => stepB u (w i) (y i)) q

theorem a_dead (x w : I → Bool) (is : List I) : runA x w is none = none := by
  induction is with | nil => rfl | cons i is ih => exact ih
theorem a_alt (x w : I → Bool) (is : List I) : runA x w is (some true) = some true := by
  induction is with | nil => rfl | cons i is ih => exact ih
theorem b_dead (y w : I → Bool) (is : List I) : runB y w is none = none := by
  induction is with | nil => rfl | cons i is ih => exact ih

theorem a_live (x w : I → Bool) (is : List I) :
    runA x w is (some false) = if ∀ i ∈ is, x i = w i then some false else none := by
  classical
  induction is with
  | nil => simp [runA]
  | cons i is ih =>
    change runA x w is (stepA (some false) (w i) (x i)) = _
    by_cases h : x i = w i
    · simp [h, stepA, ih]
    · simp [h, Ne.symm h, stepA, a_dead]

theorem b_live (y w : I → Bool) (is : List I) (v : Bool) :
    runB y w is (some v) = some (parity y w is v) := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih => exact ih _

open scoped Classical in
theorem joint (x y : I → Bool) (a b : List I) (all : ∀ i, i ∈ a) :
    (∃ s p z w, endA (runA x w a (startA s p)) z = true ∧
      endB (runB y w b (startB s p)) z = true) ↔ inner x y b = true := by
  classical
  constructor
  · rintro ⟨s,p,z,w,hA,hB⟩
    cases s with
    | true => simp [startB, b_dead, endB] at hB
    | false =>
      cases p with
      | true => simp [startA, a_dead, endA] at hA
      | false =>
        by_cases ok : ∀ i ∈ a, x i = w i
        · have e := funext (fun i => ok i (all i))
          subst w
          cases z <;> simp_all [startA, startB, endA, endB, a_live, b_live, parity_eval]
        · simp [startA, a_live, ok, endA] at hA
  · intro h
    exact ⟨false,false,false,x,by simp [startA, a_live, endA],
      by simp [startB, b_live, parity_eval, endB, h]⟩

theorem reachA : ∀ q : State, ∃ s p, startA s p = q := by decide
theorem reachB : ∀ q : State, ∃ s p, startB s p = q := by decide

theorem keepA (x : I → Bool) (is : List I) (q : State) : runA x x is q = q := by
  cases q with
  | none => exact a_dead _ _ _
  | some u => cases u <;> simp [a_live, a_alt]

theorem keepB (y : I → Bool) (is : List I) (q : State) :
    runB y (fun _ => false) is q = q := by
  induction is generalizing q with
  | nil => rfl
  | cons i is ih =>
    change runB _ _ _ (stepB q false (y i)) = _
    have hz : stepB q false (y i) = q := by cases q <;> simp [stepB]
    rw [hz, ih]

theorem separateA : ∀ q r : State, q ≠ r → ∃ z, endA q z ≠ endA r z := by decide
theorem separateB : ∀ q r : State, q ≠ r → ∃ z, endB q z ≠ endB r z := by decide

#print axioms joint
#print axioms keepA
#print axioms keepB
#print axioms separateA
#print axioms separateB
end ScanStreamThreeLive
