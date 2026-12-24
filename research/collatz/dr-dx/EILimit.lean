import EI
namespace EI
open Leaf ED EC
theorem decay (q : Nat) (hq : 20 ≤ q) :
    q*((5*q+3)*29^q) ≤ 1000*32^q := by
  induction hq with
  | refl => decide
  | step h ih =>
    rename_i q
    have low : 20 ≤ q := h
    have t := Nat.mul_le_mul_right q h
    have p : (q+1)*(5*(q+1)+3)*29 ≤ q*(5*q+3)*32 := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one, Nat.mul_assoc 5,
        Nat.mul_comm q 3,Nat.mul_comm q 5,Nat.mul_comm q 8]
      rw [Nat.mul_left_comm q 5 q]
      omega
    rw [Nat.pow_succ,Nat.pow_succ,Nat.succ_eq_add_one]
    calc
      _ = (q+1)*(5*(q+1)+3)*29*29^q := by ac_rfl
      _ ≤ q*(5*q+3)*32*29^q := Nat.mul_le_mul_right _ p
      _ = q*((5*q+3)*29^q)*32 := by ac_rfl
      _ ≤ (1000*32^q)*32 := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

theorem negligible (M q : Nat) (big : 20+1000*M<q) (S : List Nat) (nd : S.Nodup)
    (bound : ∀ x ∈ S, x<32^q)
    (hit : ∀ x ∈ S, ∃ m k, m<32^q ∧ 5*q≤k ∧ live k m 0=1 ∧ go k m=x) :
    M*S.length < 32^q := by
  have v := Nat.le_trans (Nat.mul_le_mul_left q (rate q S nd bound hit)) (decay q (by omega))
  apply Nat.lt_of_mul_lt_mul_left (a:=q)
  calc
    _ = M*(q*S.length) := by ac_rfl
    _ ≤ M*(1000*32^q) := Nat.mul_le_mul_left _ v
    _ = 1000*M*32^q := by ac_rfl
    _ < q*32^q := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
end EI
#print axioms EI.negligible
