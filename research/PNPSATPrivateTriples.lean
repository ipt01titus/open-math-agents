import PNPSATJointEncoding

/-! # Eliminating private literals from exact-one triples

Each private coordinate occurs in just its own row, with the supplied sign.
Projection gives a binary clause and the deleted bit has a unique decoder.
For h other triples it suffices to try choices in Fin 3 for those h rows,
and solve the resulting binary and unit constraints.
-/
namespace OMA.SATFeedback.PrivateTriples

def value {V : Type} (a : Word V) (l : Lit V) : Bool := decide (a l.1 = l.2)

def one (x y z : Bool) : Prop := x.toNat + y.toNat + z.toNat = 1

def privateBit (x y sign : Bool) : Bool := if x || y then !sign else sign

theorem private_iff (x y q sign : Bool) :
    one x y (decide (q=sign)) ↔ (x && y)=false ∧ q=privateBit x y sign := by
  unfold one privateBit
  revert x y q sign
  decide

def pairwise (row : Fin 3 → Bool) : Prop :=
  ∀ i j, i ≠ j → ¬ (row i=true ∧ row j=true)

private theorem hard_iff (row : Fin 3 → Bool) :
    one (row 0) (row 1) (row 2) ↔ pairwise row ∧ ∃ i, row i=true := by
  unfold one pairwise
  revert row
  decide

variable {V D H : Type}
def original (left right : D → Lit V) (sign : D → Bool) (hard : H → Fin 3 → Lit V)
    (a : Word V) (q : Word D) : Prop :=
  (∀ i, one (value a (left i)) (value a (right i)) (decide (q i=sign i))) ∧
  ∀ j, one (value a (hard j 0)) (value a (hard j 1)) (value a (hard j 2))

def decode (left right : D → Lit V) (sign : D → Bool) (a : Word V) : Word D :=
  fun i => privateBit (value a (left i)) (value a (right i)) (sign i)

/-- The selected literal is a unit clause. All other tests are binary. -/
def binaryBranch (left right : D → Lit V) (hard : H → Fin 3 → Lit V)
    (choose : H → Fin 3) (a : Word V) : Prop :=
  (∀ i, (value a (left i) && value a (right i))=false) ∧
  ∀ j, pairwise (fun i => value a (hard j i)) ∧ value a (hard j (choose j))=true

/-- Bijection of complete models with the projected models; every projected
model has just one extension on private variables. -/
theorem reconstruction (left right : D → Lit V) (sign : D → Bool) (hard : H → Fin 3 → Lit V)
    (a : Word V) (q : Word D) :
    original left right sign hard a q ↔
      (∃ choose, binaryBranch left right hard choose a) ∧ q=decode left right sign a := by
  constructor
  · rintro ⟨priv,rest⟩
    have choices (j) := (hard_iff (fun i => value a (hard j i))).mp (rest j)
    choose c hc using fun j => (choices j).2
    exact ⟨⟨c,fun i => ((private_iff _ _ _ _).mp (priv i)).1,fun j => ⟨(choices j).1,hc j⟩⟩,
      funext (fun i => ((private_iff _ _ _ _).mp (priv i)).2)⟩
  · rintro ⟨⟨c,priv,rest⟩,rfl⟩
    exact ⟨fun i => (private_iff _ _ _ _).mpr ⟨priv i,rfl⟩,
      fun j => (hard_iff (fun i => value a (hard j i))).mpr ⟨(rest j).1,c j,(rest j).2⟩⟩

theorem branch_count [Fintype H] [DecidableEq H] : Fintype.card (H → Fin 3)=3^(Fintype.card H) := by simp

#print axioms private_iff
#print axioms reconstruction
#print axioms branch_count
end OMA.SATFeedback.PrivateTriples
