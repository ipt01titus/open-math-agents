import Mathlib
/-! A Boolean quadratic step has a unique valid trace on every scan order. -/
namespace ScanQuadraticTrace

inductive State | zero | one | two deriving DecidableEq
abbrev Bits := Bool × Bool

def code : State → Bits
  | .zero => (false,false)
  | .one => (true,false)
  | .two => (false,true)

def affine (f : State → Bool) (x : Bits) : Bool :=
  xor (f .zero) (xor ((xor (f .zero) (f .one)) && x.1) ((xor (f .zero) (f .two)) && x.2))

theorem interp (f : State → Bool) (s : State) : affine f (code s) = f s := by
  cases s <;> cases h0 : f .zero <;> cases h1 : f .one <;> cases h2 : f .two <;>
    simp [affine,code,h0,h1,h2]

def select (b l r : Bool) := xor l (b && xor l r)
theorem select_ok : ∀ b l r : Bool, select b l r = (if b then r else l) := by decide

abbrev Step := Bool → State → State
def bitStep (δ : Step) (b : Bool) (x : Bits) (f : State → Bool) :=
  select b (affine (fun s => f (δ false s)) x) (affine (fun s => f (δ true s)) x)

def quad (δ : Step) (b : Bool) (x : Bits) : Bits :=
  (bitStep δ b x (fun s => (code s).1), bitStep δ b x (fun s => (code s).2))

theorem step_ok (δ : Step) (b : Bool) (s : State) : quad δ b (code s) = code (δ b s) := by
  cases b <;> simp [quad,bitStep,interp,select_ok]

variable {I : Type}
abbrev Row (I : Type) := I × Step

def run (w : I → Bool) : List (Row I) → State → State
  | [], s => s
  | (i,δ)::rs, s => run w rs (δ (w i) s)

def trace (w : I → Bool) : List (Row I) → State → List Bits
  | [], _ => []
  | (i,δ)::rs, s => let t := δ (w i) s; code t :: trace w rs t

def checks (w : I → Bool) (accept : State → Bool) : List (Row I) → Bits → List Bits → Prop
  | [], x, [] => affine accept x = true
  | (i,δ)::rs, x, y::ys => y = quad δ (w i) x ∧ checks w accept rs y ys
  | _, _, _ => False

theorem checks_iff (w : I → Bool) (accept : State → Bool) (rows : List (Row I)) (s : State)
    (ys : List Bits) : checks w accept rows (code s) ys ↔
      ys = trace w rows s ∧ accept (run w rows s) = true := by
  induction rows generalizing s ys with
  | nil => cases ys <;> simp [checks,trace,run,interp]
  | cons row rs ih =>
    rcases row with ⟨i,δ⟩
    cases ys with
    | nil => simp [checks,trace]
    | cons y ys =>
      simp only [checks,step_ok,trace,run,List.cons.injEq]
      constructor
      · rintro ⟨rfl,h⟩
        obtain ⟨rfl,hy⟩ := (ih _ _).mp h
        exact ⟨⟨rfl,rfl⟩,hy⟩
      · rintro ⟨⟨rfl,rfl⟩,hy⟩
        exact ⟨rfl,(ih _ _).mpr ⟨rfl,hy⟩⟩

theorem joint (w : I → Bool) (ra rb : List (Row I)) (sa sb : State) (fa fb : State → Bool) :
    (∃ ta tb, checks w fa ra (code sa) ta ∧ checks w fb rb (code sb) tb) ↔
    fa (run w ra sa) = true ∧ fb (run w rb sb) = true := by
  simp only [checks_iff]
  constructor
  · rintro ⟨_,_,⟨_,a⟩,_,b⟩
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨_,_,⟨rfl,a⟩,rfl,b⟩

#print axioms joint
end ScanQuadraticTrace
