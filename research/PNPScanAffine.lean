import Mathlib

/-! A sum of products of unary factors for a three-state scan with affine transitions.
Each variable is Boolean. States and weights lie in the field of three elements. -/
namespace ScanAffine

abbrev K := ZMod 3

theorem affine_iff (f : K → K) :
    (∃ a b : K, ∀ z, f z = a*z+b) ↔
      ((f 0 = f 1 ∧ f 1 = f 2) ∨ (f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2)) := by
  have classify : ∀ u v w : K, w = (v-u)*2+u ↔
    ((u=v ∧ v=w) ∨ (u≠v ∧ u≠w ∧ v≠w)) := by decide
  rw [← classify]
  constructor
  · rintro ⟨a,b,h⟩
    rw [h 0,h 1,h 2]
    ring
  · intro h
    refine ⟨f 1 - f 0, f 0, ?_⟩
    intro z
    have three : ∀ t : K, t=0 ∨ t=1 ∨ t=2 := by decide
    rcases three z with rfl | rfl | rfl
    · simp
    · ring
    · exact h

variable {V : Type*}
abbrev Factor (V : Type*) := V × (Bool → K)
abbrev Term (V : Type*) := K × List (Factor V)
abbrev Expansion (V : Type*) := List (Term V)

def weight (x : V → Bool) (t : Term V) : K :=
  t.1 * (t.2.map (fun p => p.2 (x p.1))).prod

def value (x : V → Bool) (terms : Expansion V) : K :=
  (terms.map (weight x)).sum

def multiply (t u : Term V) : Term V := (t.1*u.1, t.2 ++ u.2)

theorem weight_multiply (x : V → Bool) (t u : Term V) :
    weight x (multiply t u) = weight x t * weight x u := by
  simp [weight, multiply, List.prod_append]
  ring

def cross (a b : Expansion V) : Expansion V :=
  a.flatMap (fun t => b.map (multiply t))

theorem value_append (x : V → Bool) (a b : Expansion V) :
    value x (a++b) = value x a + value x b := by simp [value]

theorem value_scaled (x : V → Bool) (t : Term V) (b : Expansion V) :
    value x (b.map (multiply t)) = weight x t * value x b := by
  induction b with
  | nil => simp [value]
  | cons u b ih =>
    simp only [List.map_cons, value, List.sum_cons] at ih ⊢
    rw [weight_multiply, ih, mul_add]

theorem value_cross (x : V → Bool) (a b : Expansion V) :
    value x (cross a b) = value x a * value x b := by
  induction a with
  | nil => simp [value, cross]
  | cons t a ih =>
    change value x (_ ++ cross a b) = _
    rw [value_append, value_scaled, ih]
    simp [value, add_mul]

theorem cross_length (a b : Expansion V) : (cross a b).length = a.length*b.length := by
  induction a with
  | nil => simp [cross]
  | cons t a ih =>
    change (b.map (multiply t) ++ cross a b).length = _
    simp [ih, Nat.add_mul, Nat.add_comm]

structure Layer (V : Type*) where
  coord : V
  slope : Bool → K
  offset : Bool → K

def unary (v : V) (g : Bool → K) : Term V := (1, [(v,g)])
def constTerm (k : K) : Term V := (k, [])

/-- Store the last transition at the head. -/
def compile (start : K) : List (Layer V) → Expansion V
  | [] => [constTerm start]
  | l :: ls => unary l.coord l.offset ::
      (compile start ls).map (multiply (unary l.coord l.slope))

def run (x : V → Bool) (start : K) : List (Layer V) → K
  | [] => start
  | l :: ls => l.slope (x l.coord) * run x start ls + l.offset (x l.coord)

theorem compile_correct (x : V → Bool) (s : K) (ls : List (Layer V)) :
    value x (compile s ls) = run x s ls := by
  induction ls with
  | nil => simp [compile, value, weight, constTerm, run]
  | cons l ls ih =>
    change weight x (unary l.coord l.offset) + value x (_) = _
    rw [value_scaled, ih]
    simp [run, weight, unary, add_comm]

theorem compile_length (s : K) (ls : List (Layer V)) :
    (compile s ls).length = ls.length+1 := by
  induction ls <;> simp [compile, *]

def detect (f : K → K) (terms : Expansion V) : Expansion V :=
  [constTerm (f 0)] ++ terms.map (multiply (constTerm (f 2 - f 1))) ++
    (cross terms terms).map (multiply (constTerm (-(f 0 + f 1 + f 2))))

theorem detect_correct (f : K → K) (x : V → Bool) (ts : Expansion V) :
    value x (detect f ts) = f (value x ts) := by
  simp only [detect, value_append, value_scaled, value_cross]
  have interp : ∀ u v w z : K, u + (w-v)*z + (-(u+v+w))*(z*z) =
      (if z=0 then u else if z=1 then v else w) := by decide
  have single : value x [constTerm (f 0)] = f 0 := by simp [value, weight, constTerm]
  have constant (a : K) : weight x (constTerm a) = a := by simp [weight, constTerm]
  rw [single, constant, constant, interp]
  have three : ∀ t : K, t=0 ∨ t=1 ∨ t=2 := by decide
  rcases three (value x ts) with e | e | e <;> rw [e] <;>
    simp [show (2 : K) ≠ 0 by decide, show (2 : K) ≠ 1 by decide]


theorem detect_length (f : K → K) (ts : Expansion V) :
    (detect f ts).length = 1+ts.length+ts.length*ts.length := by
  simp [detect, cross_length]
  omega

#print axioms affine_iff
#print axioms compile_correct
#print axioms detect_correct
#print axioms detect_length
end ScanAffine
