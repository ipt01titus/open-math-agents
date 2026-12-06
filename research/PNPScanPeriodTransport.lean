import Mathlib

/-! A nonempty set of translations carrying one residual function to another
is one coset. Two nonempty first-bit slices have identical direction spaces. -/
namespace ScanPeriodTransport
variable {G Y : Type} [AddCommGroup G]

def Moves (f g : G → Y) (t : G) := ∀ x, f x = g (x+t)

theorem shift_iff {f g : G → Y} {a : G} (ha : Moves f g a) (t : G) :
    Moves f g t ↔ Moves f f (t-a) := by
  constructor
  · intro ht x
    rw [ht x, ha (x+(t-a))]
    congr 1
    abel
  · intro ht x
    rw [ht x, ha (x+(t-a))]
    congr 1
    abel

def periods (f : G → Y) : AddSubgroup G where
  carrier := {t | Moves f f t}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro a b ha hb x
    change f x = f (x+(a+b))
    exact (ha x).trans (by simpa [add_assoc] using hb (x+a))
  neg_mem' := by
    intro a ha x
    exact (by simpa using ha (x + -a) : f (x + -a) = f x).symm

theorem coset {f g : G → Y} {a : G} (ha : Moves f g a) (t : G) :
    Moves f g t ↔ t-a ∈ periods f := shift_iff ha t

abbrev Bit := ZMod 2

def branch (f : Bit → G → Y) : Bit × G → Y := fun x => f x.1 x.2

theorem layer (f g : Bit → G → Y) (i : Bit) (t : G) :
    Moves (branch f) (branch g) (i,t) ↔
      Moves (f 0) (g i) t ∧ Moves (f 1) (g (1+i)) t := by
  constructor
  · intro h
    exact ⟨fun x => by simpa [branch] using h (0,x), fun x => h (1,x)⟩
  · rintro ⟨h0,h1⟩ ⟨b,x⟩
    have bits : ∀ k : ZMod 2, k=0 ∨ k=1 := by decide
    rcases bits b with rfl | rfl
    · simpa [branch] using h0 x
    · exact h1 x

theorem parallel_slices {f g : Bit × G → Y} {a b : G}
    (h0 : Moves f g (0,a)) (h1 : Moves f g (1,b)) (v : G) :
    Moves f g (0,a+v) ↔ Moves f g (1,b+v) := by
  rw [shift_iff h0, shift_iff h1]
  have low : (0,a+v) - ((0,a) : Bit × G) = (0,v) := by ext <;> simp
  have high : (1,b+v) - ((1,b) : Bit × G) = (0,v) := by ext <;> simp
  rw [low,high]

section Scanner
variable {Q : Type}
def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Bit × Word n

def plus : (n : ℕ) → Word n → Word n → Word n
  | 0, _, _ => ()
  | n+1, x, t => (x.1+t.1,plus n x.2 t.2)

def run (final : Q → Y) : (rows : List (Bit → Q → Q)) → Q → Word rows.length → Y
  | [], q, _ => final q
  | r::rs, q, x => run final rs (r x.1 q) x.2

def check (final : Q → Y) : (rows : List (Bit → Q → Q)) → Q → Q → Word rows.length → Prop
  | [], p, q, _ => final p = final q
  | r::rs, p, q, t => ∀ b : Bit, check final rs (r b p) (r (b+t.1) q) t.2

theorem all_layers (final : Q → Y) (rows : List (Bit → Q → Q)) (p q : Q) (t : Word rows.length) :
    check final rows p q t ↔
      ∀ x, run final rows p x = run final rows q (plus rows.length x t) := by
  induction rows generalizing p q with
  | nil => simp [check,run,Word]
  | cons r rs ih =>
    constructor
    · intro ok ⟨b,x⟩
      exact (ih _ _ t.2).mp (ok b) x
    · intro ok b
      exact (ih _ _ t.2).mpr (fun x => ok (b,x))
end Scanner

#print axioms all_layers
#print axioms coset
#print axioms layer
#print axioms parallel_slices
end ScanPeriodTransport
