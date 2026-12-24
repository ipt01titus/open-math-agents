import EG
namespace EG
open Leaf ED EE
theorem exactSlope (n N A m j k h : Nat) (pos : 0<n)
    (left : A*n ≤ N) (right : N < A*(n+1)) (div : 3^h ∣ A*(n-1))
    (full : count j N=j) (meet : go k m=go j N)
    (b : count k m=h+j) : 3^h ≤ 2^(k-count k m+h)*A := by
  have ap : 0 < A := by
    apply Nat.lt_of_not_ge
    intro e
    have : A=0 := by omega
    simp [this] at right
  have cap := (bounds k m).2.2.1
  let l := k-j
  have step : l+j=k := by unfold l;omega
  rw [← step] at meet b cap ⊢
  obtain ⟨step',counts⟩ := EE.add l j m
  rw [step'] at meet
  obtain ⟨lo,hi⟩ := window N (go l m) j full meet
  let M := 3^(j-count j (go l m))
  have p : 0<M := Nat.pow_pos (by decide)
  have mp : 0<M*A := Nat.mul_pos p ap
  have low := Nat.mul_le_mul_left M left
  have high := Nat.mul_lt_mul_of_pos_left right p
  rw [← Nat.mul_assoc] at low high
  rw [Nat.mul_succ] at high
  change M*N ≤ go l m at lo
  change go l m < M*N+M at hi
  have u : M*N+M ≤ M*A*n+M*A := by
    rw [← Nat.mul_succ,← Nat.mul_succ,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ right
  have dv : 3^(count l m) ∣ M*A*(n-1) := by
    rw [Nat.mul_assoc]
    apply Nat.dvd_trans _ (Nat.mul_dvd_mul_left M div)
    unfold M
    rw [← Nat.pow_add]
    apply Nat.pow_dvd_pow
    omega
  obtain ⟨t,eq⟩ := dv
  have id : M*A*n = 3^(count l m)*t+M*A := by
    rw [← eq, ← Nat.mul_succ, show (n-1).succ=n by omega]
  have le := compare m l (M*A) t (by omega) (by omega)
  have cap' := (bounds j (go l m)).2.2.1
  have poweq : 3^(count l m) = 3^h*M := by
    unfold M
    rw [← Nat.pow_add,show count l m=h+(j-count j (go l m)) by omega]
  rw [poweq, Nat.mul_comm M A, ← Nat.mul_assoc] at le
  rw [show l+j-count (l+j) m+h=l by omega]
  exact Nat.le_of_mul_le_mul_right le p

theorem slope (n N A m j k h : Nat) (pos : 0<n)
    (left : A*n ≤ N) (right : N < A*(n+1)) (div : 3^h ∣ A*(n-1))
    (full : count j N=j) (meet : go k m=go j N)
    (b : h+j≤count k m) : 3^h ≤ 2^(k-count k m+h)*A := by
  induction k generalizing m with
  | zero => exact exactSlope n N A m j 0 h pos left right div full meet (by simp [count] at *;omega)
  | succ k ih =>
    by_cases q : count (k+1) m=h+j
    · exact exactSlope n N A m j (k+1) h pos left right div full meet q
    rw [go] at meet
    rw [count] at q b ⊢
    have d := ih (T m) meet (by omega)
    exact Nat.le_trans d (Nat.mul_le_mul_right A
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))

theorem cost (n m r k h a : Nat) (small : m<n) (div : 3^h ∣ n-1)
    (len : 2≤r) (full : count r n=r) (endpt : go r n=12*a+2)
    (meet : go k m=9*a+2) :
    3^h ≤ 2^(k-count k m-1+h) := by
  obtain ⟨low,kl⟩ := after01 n m r k h a small div len full endpt meet
  let l := k-2
  obtain ⟨step,counts⟩ := EE.add l 2 m
  rw [show l+2=k by unfold l;omega] at step counts
  rw [step] at meet
  have cap := (bounds l m).2.2.1
  rcases splitTwo _ _ meet with ⟨e,c⟩ | ⟨e,c⟩
  · have u := slope n n 1 m r l h (by omega) (by omega) (by omega)
      (by simpa using div) full (by omega) (by omega)
    rw [Nat.mul_one] at u
    rw [show k-count k m-1+h=l-count l m+h by unfold l at *;omega]
    exact u
  · obtain ⟨_,f,g⟩ := rise r n full
    have u := slope n (2*n+1) 2 m (r+1) l h (by omega) (by omega) (by omega)
      (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.mul_dvd_mul_left 2 div)) f (by omega) (by omega)
    rw [show k-count k m-1+h=l-count l m+h+1 by unfold l at *;omega,Nat.pow_succ]
    exact u
end EG
#print axioms EG.cost
