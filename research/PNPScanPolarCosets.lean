import Mathlib
/-! Mixed differences remove all quadratic terms on a common isotropic subspace. -/
namespace ScanPolarCosets

def second (a b c d : Bool) := xor (xor a b) (xor c d)

theorem product_polar : ∀ a b u v s t : Bool,
    second (a && b) ((xor a u) && (xor b v)) ((xor a s) && (xor b t))
      ((xor (xor a u) s) && (xor (xor b v) t)) = xor (u && t) (v && s) := by decide

theorem distribute : ∀ a b c d a' b' c' d' : Bool,
    second (xor a a') (xor b b') (xor c c') (xor d d') =
      xor (second a b c d) (second a' b' c' d') := by decide

theorem missing_corner : ∀ a b c d : Bool, second a b c d = false →
    d = xor a (xor (xor b a) (xor c a)) := by decide
theorem cancel : ∀ a b c : Bool, xor a (xor (xor b a) (xor (xor a c) a)) =
    xor a (xor (xor b a) c) := by decide

variable {V : Type} [AddCommGroup V]

def coeffSum (q : V → Bool) (o : V) : List V → Bool
  | [] => false
  | u :: us => xor (xor (q (o+u)) (q o)) (coeffSum q o us)

theorem affine_on_coset (q : V → Bool) (o : V) (U : AddSubgroup V)
    (flat : ∀ u ∈ U, ∀ v ∈ U, second (q o) (q (o+u)) (q (o+v)) (q (o+(u+v))) = false)
    (us : List V) (inside : ∀ u ∈ us, u ∈ U) :
    q (o+us.sum) = xor (q o) (coeffSum q o us) := by
  induction us with
  | nil => simp [coeffSum]
  | cons u us ih =>
    have hu := inside u List.mem_cons_self
    have hs : ∀ v ∈ us, v ∈ U := fun v hv => inside v (List.mem_cons_of_mem u hv)
    have hsum : us.sum ∈ U := U.list_sum_mem hs
    have corner := missing_corner _ _ _ _ (flat u hu us.sum hsum)
    rw [ih hs] at corner
    simpa only [List.sum_cons,coeffSum,cancel] using corner

theorem all_equations {J : Type} (q : J → V → Bool) (o : V) (U : AddSubgroup V)
    (flat : ∀ j, ∀ u ∈ U, ∀ v ∈ U,
      second (q j o) (q j (o+u)) (q j (o+v)) (q j (o+(u+v))) = false)
    (us : List V) (inside : ∀ u ∈ us, u ∈ U) :
    (∀ j, q j (o+us.sum) = false) ↔ ∀ j, xor (q j o) (coeffSum (q j) o us) = false := by
  simp only [affine_on_coset _ o U (flat _) us inside]

#print axioms all_equations
#print axioms product_polar
end ScanPolarCosets
