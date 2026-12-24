import EMFrontier
namespace EM
open Leaf ED EC EK EL

theorem slope : 2^9757 < 3^6156 := by decide +kernel

theorem power (K D y : Nat) (le : 6156*K≤9756*D) (c : 3^D≤2^K*y) :
    2^K≤y^9756 := by
  have q := Nat.pow_le_pow_left c 9756
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at q
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=K*9756))
  calc
    _ = (2^9757)^K := by rw [← Nat.pow_add,← Nat.pow_mul];congr 1;omega
    _ ≤ (3^6156)^K := Nat.pow_le_pow_left (Nat.le_of_lt slope) _
    _ = 3^(6156*K) := (Nat.pow_mul _ _ _).symm
    _ ≤ 3^(D*9756) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := q

theorem finite (n i m k z : Nat) (raw : Raw n i m k z) :
    2^k ≤ (go i n+1)^9756 := by
  obtain ⟨alive,unit,goal,pos,cap,paid⟩ := raw
  have t : 17*i≤27*count i n := by
    by_cases h : i=0
    · subst i;omega
    · have h' := (meaning _ _ _).1 alive i (by omega) (by omega)
      omega
  have le : 6156*k ≤ 9756*count k m := by omega
  have b := EK.lower k m
  rw [goal] at b
  have c := Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0<m+1 by omega)) b
  exact power _ _ _ le c
end EM
#print axioms EM.finite
