import EMFinite
namespace EM
open Leaf ED EC EK EL

theorem uniform (n i m k z : Nat) (big : 1000≤n) (raw : Raw n i m k z) :
    2^(k-count k m)≤(n+1)^3600 := by
  obtain ⟨alive,unit,goal,pos,cap,paid⟩ := raw
  obtain ⟨s,a,f,_⟩ := EK.control n i n 0 big (by simp [G,R]) alive
  have b := EK.lower k m
  rw [goal] at b
  have c := Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0<m+1 by omega)) b
  have h := Nat.pow_le_pow_left c 10
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at h
  have len := (EE.bounds k m).2.2.1
  let K := k*10-s
  let D := count k m*10-s
  rw [show count k m*10=s+D by unfold D;omega,
      show k*10=K+s by unfold K;omega,Nat.pow_add,Nat.pow_add 2,Nat.mul_assoc] at h
  have r : 3^D≤2^K*(n+1)^10 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=s))
    exact Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left (2^K) f)
      (Nat.le_of_eq (by unfold R;ac_rfl)))
  have g := power K D _ (by unfold K D;omega) r
  apply Nat.le_of_not_gt
  intro gt
  have p := Nat.pow_lt_pow_left gt (by decide : 271≠0)
  rw [← Nat.pow_mul,← Nat.pow_mul] at p
  rw [← Nat.pow_mul] at g
  exact Nat.not_lt_of_le (Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0<2) (show (k-count k m)*271≤K*10 by unfold K;omega))
    (by have q := Nat.pow_le_pow_left g 10;rw [← Nat.pow_mul,← Nat.pow_mul] at q;exact q)) p
end EM
#print axioms EM.uniform
