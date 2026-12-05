import Mathlib
/-! An EXACT1 scan block per edge incidence checks one matching constraint. -/
namespace ScanMatchingCarry

def weight (xs : List Bool) := (xs.map Bool.toNat).sum

def Runs : Bool → List Bool → Bool → Prop
  | start, [], finish => start = finish
  | start, b :: bs, finish => ∃ c : Bool, b.toNat + c.toNat = start.toNat ∧ Runs c bs finish

theorem signed_row : ∀ a b c : Bool,
    (!a).toNat + b.toNat + c.toNat = 1 ↔ b.toNat + c.toNat = a.toNat := by decide

theorem runs_iff (xs : List Bool) (start finish : Bool) :
    Runs start xs finish ↔ weight xs + finish.toNat = start.toNat := by
  induction xs generalizing start with
  | nil => cases start <;> cases finish <;> simp [Runs,weight]
  | cons b bs ih =>
    simp only [Runs,ih,weight,List.map_cons,List.sum_cons,Bool.exists_bool]
    cases start <;> cases b <;> cases finish <;> simp

theorem accepted_iff (xs : List Bool) : Runs true xs false ↔ weight xs = 1 := by
  simpa using runs_iff xs true false

#print axioms accepted_iff
end ScanMatchingCarry
