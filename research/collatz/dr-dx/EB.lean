import EA
namespace EB
open EA

structure Ray where
  x : Nat → Nat
  a : Nat → Nat
  w : Nat → List Nat
  big : ∀ i, 3 ≤ x i
  odd : ∀ i, 2 ∣ x i + 1
  pos : ∀ i, 1 ≤ a i
  edge : ∀ i, 2^(a i)*x i = 3*x (i+1)+1
  word : ∀ i, w (i+1) = a i :: w i

variable (r : Ray)

theorem twos (s d : Nat) (all : ∀ i, s ≤ i → i < s+d → r.a i = 2) :
    3^d ∣ r.x s - 1 := by
  have eq : 4^d * (r.x s-1) = 3^d * (r.x (s+d)-1) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have e := r.edge (s+d)
      rw [all (s+d) (by omega) (by omega)] at e
      change 4*r.x (s+d) = 3*r.x (s+d+1)+1 at e
      have q : 4*(r.x (s+d)-1) = 3*(r.x (s+d+1)-1) := by omega
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_right_comm (4^d) 4,
          ih (fun i a b => all i a (by omega)), Nat.mul_assoc,
          Nat.mul_comm _ 4, q, Nat.mul_assoc, Nat.add_assoc s d 1]
  have cop : Nat.gcd (3^d) (4^d) = 1 := by
    apply Nat.gcd_pow_left_of_gcd_eq_one
    rw [Nat.gcd_comm]
    apply Nat.gcd_pow_left_of_gcd_eq_one
    decide
  have dv : 3^d ∣ 4^d*(r.x s-1) := ⟨_,eq⟩
  have g := Nat.dvd_gcd (Nat.dvd_mul_right (3^d) (r.x s-1)) dv
  rw [Nat.gcd_mul_right, cop, Nat.one_mul] at g
  exact g

theorem notTwo (s : Nat) : ∃ i, s ≤ i ∧ r.a i ≠ 2 := by
  apply Classical.byContradiction
  intro no
  have dv := twos r s (r.x s) (fun i hi _ => Classical.byContradiction
    (fun h => no ⟨i,hi,h⟩))
  have b := r.big s
  have lt : ∀ d : Nat, d < 3^d := by
    intro d
    induction d with
    | zero => decide
    | succ d ih => rw [Nat.pow_succ]; omega
  have h := Nat.le_of_dvd (by omega : 0 < r.x s-1) dv
  have t := lt (r.x s)
  omega

theorem notOne (s : Nat) : ∃ i, s ≤ i ∧ r.a i ≠ 1 := by
  apply Classical.byContradiction
  intro no
  have h : ∀ d, r.x (s+d)+d ≤ r.x s := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have e := r.edge (s+d)
      have a : r.a (s+d) = 1 := Classical.byContradiction (fun g => no ⟨s+d,by omega,g⟩)
      rw [a, Nat.pow_one] at e
      rw [← Nat.add_assoc s d 1]
      omega
  have g := h (r.x s)
  have f := r.big (s+r.x s)
  omega

-- Monotone fractions with a common denominator recurrence and repeated 26/25 gains.
theorem persist (D N : Nat → Nat) (hd : ∀ i, D (i+1) = 4*D i)
    (hn : ∀ i, 4*N i ≤ N (i+1)) (a b s : Nat) (h : a*D s ≤ b*N s) :
    ∀ j, s ≤ j → a*D j ≤ b*N j := by
  intro j hj
  induction j with
  | zero => have e : s=0 := by omega
            subst s
            exact h
  | succ i ih =>
    by_cases e : s=i+1
    · subst s; exact h
    have u := ih (by omega)
    rw [hd, Nat.mul_left_comm a 4]
    have t := Nat.mul_le_mul_left b (hn i)
    rw [Nat.mul_left_comm b 4] at t
    omega

theorem grows (D N : Nat → Nat) (hd : ∀ i, D (i+1) = 4*D i)
    (hn : ∀ i, 4*N i ≤ N (i+1)) (h0 : 1 ≤ N 0)
    (gain : ∀ s, ∃ i, s ≤ i ∧ 26*(4*N i) ≤ 25*N (i+1))
    (K : Nat) : ∃ s, ∀ j, s ≤ j → K*D j ≤ N j := by
  let b := D 0 + 1
  have pos : 0 < b := by unfold b; omega
  have base : ∀ j, D j ≤ b*N j := by
    have e := Nat.mul_le_mul_left b h0
    intro j
    have l : 1*D 0 ≤ b*N 0 := by rw [Nat.one_mul]; rw [Nat.mul_one] at e; unfold b at *; omega
    simpa using persist D N hd hn 1 b 0 l j (Nat.zero_le _)
  have many : ∀ k : Nat, ∃ s, k*D s ≤ 25*(b*N s) := by
    intro k
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨i,hi,hg⟩ := gain s
      rw [← Nat.mul_assoc] at hs
      have g := persist D N hd hn k (25*b) s hs i hi
      rw [Nat.mul_assoc] at g
      have t := Nat.mul_le_mul_left b hg
      rw [Nat.mul_left_comm b 26, Nat.mul_left_comm b 4, Nat.mul_left_comm b 25] at t
      have v := base i
      refine ⟨i+1,?_⟩
      rw [hd, Nat.mul_left_comm (k+1) 4, Nat.add_mul, Nat.one_mul]
      omega
  obtain ⟨s,hs⟩ := many ((25*b)*K)
  rw [Nat.mul_assoc, ← Nat.mul_assoc 25 b] at hs
  have le := Nat.le_of_mul_le_mul_left hs (Nat.mul_pos (by decide) pos)
  refine ⟨s,fun j hj => ?_⟩
  simpa using persist D N hd hn K 1 s (by simpa using le) j hj

variable (B : Nat)
def D (i : Nat) := 4^((r.w i).length+B+1)
def A (i : Nat) := 3^((r.w i).length+B+rises (r.w i))
def P (i : Nat) := A r B i*(r.x i-1)
def S (i : Nat) := A r B i*(r.x i+1)^2

theorem denom (i : Nat) : D r B (i+1) = 4*D r B i := by
  unfold D
  rw [r.word, List.length_cons, show (r.w i).length+1+B+1 =
    (r.w i).length+B+1+1 by omega, Nat.pow_succ, Nat.mul_comm]

theorem factor (i : Nat) : A r B (i+1) = A r B i * 3^(1+bit (r.a i)) := by
  unfold A
  rw [r.word, List.length_cons, rises, ← Nat.pow_add]
  congr 1
  omega

theorem scale (c d x y a t : Nat) (h : c*(4*x) ≤ d*(t*y)) :
    c*(4*(a*x)) ≤ d*(a*t*y) := by
  calc
    _ = a*(c*(4*x)) := by ac_rfl
    _ ≤ a*(d*(t*y)) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

theorem linear (K : Nat) : ∃ s, ∀ j, s ≤ j → K*D r B j ≤ P r B j := by
  apply grows _ _ (denom r B)
  · intro i
    have e := (DX.edgeCost (DX.cover _ _ _ (r.big (i+1)) (r.big i) (r.pos i) (r.edge i))).2
    unfold P
    rw [factor]
    rw [Nat.mul_left_comm 4, Nat.mul_assoc (A r B i)]
    exact Nat.mul_le_mul_left _ e
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (by have := r.big 0; omega)
  · intro s
    obtain ⟨i,hi,ne⟩ := notTwo r s
    refine ⟨i,hi,?_⟩
    unfold P
    rw [factor]
    have h := DZ.gainP _ _ _ (r.big (i+1)) (r.big i) (r.pos i) (r.edge i) ne
    apply scale
    unfold bit
    omega

theorem square (K : Nat) : ∃ s, ∀ j, s ≤ j → K*D r B j ≤ S r B j := by
  apply grows _ _ (denom r B)
  · intro i
    have e := (DX.edgeCost (DX.cover _ _ _ (r.big (i+1)) (r.big i) (r.pos i) (r.edge i))).1
    unfold S
    rw [factor]
    rw [Nat.mul_left_comm 4, Nat.mul_assoc (A r B i)]
    exact Nat.mul_le_mul_left _ e
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos _))
  · intro s
    obtain ⟨i,hi,ne⟩ := notOne r s
    refine ⟨i,hi,?_⟩
    unfold S
    rw [factor]
    have ha := r.pos i
    have l := Nat.mul_le_mul_right (r.x i)
      (show 2^2 ≤ 2^(r.a i) from Nat.pow_le_pow_right (by decide) (by omega))
    rw [r.edge] at l
    have g := DZ.gainS _ _ (r.big i) l
    apply scale
    rw [show bit (r.a i)=0 by simp [bit,ne], Nat.add_zero, Nat.pow_one]
    omega

theorem segment (s j : Nat) (le : s ≤ j) :
    ∃ p, Path (r.x j) p (r.x s) ∧ r.w j = p ++ r.w s := by
  induction j with
  | zero =>
    have e : s=0 := by omega
    subst s
    exact ⟨[],Path.nil _ (r.big 0) (r.odd 0),rfl⟩
  | succ i ih =>
    by_cases h : s=i+1
    · subst s
      exact ⟨[],Path.nil _ (r.big _) (r.odd _),rfl⟩
    obtain ⟨p,hp,hw⟩ := ih (by omega)
    exact ⟨r.a i::p,Path.step (r.big _) (r.odd _) (r.pos _) (r.edge _) hp,
      by rw [r.word,hw,List.cons_append]⟩

theorem boundaryLater (n : Nat) : ∃ j, n ≤ j ∧ first (r.w j) = 0 := by
  obtain ⟨i,hi,ne⟩ := notOne r n
  exact ⟨i+1,by omega,by simp [r.word,first,ne]⟩

theorem high : ∃ n, ∀ j, n ≤ j →
    4^((r.w j).length+B+1) ≤ 2*(r.x j-1)*3^((r.w j).length+B+rises (r.w j)) := by
  obtain ⟨n,h⟩ := linear r B 1
  refine ⟨n,fun j hj => ?_⟩
  have g := h j hj
  rw [Nat.one_mul] at g
  unfold P A D at g
  rw [Nat.mul_assoc, Nat.mul_comm (r.x j-1)]
  omega

theorem low (j : Nat) (testj : test (r.x j) B (r.w j)) :
    S r B j ≤ 3^(longest (r.w j))*D r B j := by
  have sz := (sizes (r.w j)).2
  unfold S A
  rw [show (r.w j).length+B+rises (r.w j) =
    longest (r.w j)+((r.w j).length+B+(rises (r.w j)-longest (r.w j))) by omega,
    Nat.pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ testj

theorem eventuallyFails : ∃ n, ∀ j, n ≤ j → ¬ test (r.x j) B (r.w j) := by
  obtain ⟨m,hm⟩ := high r B
  obtain ⟨s,hs,cut⟩ := boundaryLater r m
  obtain ⟨k,hk⟩ := square r B (3^(longest (r.w s))+1)
  refine ⟨s+k,fun j hj hit => ?_⟩
  obtain ⟨p,path,word⟩ := segment r s j (by omega)
  have ok := hit
  rw [word] at ok
  have lt := (safe path cut ok (hm s hs)).1
  have same : longest (r.w j) = longest (r.w s) := by
    rw [word,(boundary p (r.w s) cut).2]
    omega
  have g := low r B j hit
  rw [same] at g
  have h := hk j (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  have pos : 0 < D r B j := Nat.pow_pos (by decide)
  omega

theorem excluded (start : Nat) :
    ∃ j, start ≤ j ∧ first (r.w j) = 0 ∧
      4^((r.w j).length+B+1) ≤ 2*(r.x j-1)*3^((r.w j).length+B+rises (r.w j)) ∧
      ¬ test (r.x j) B (r.w j) := by
  obtain ⟨m,hm⟩ := high r B
  obtain ⟨n,hn⟩ := eventuallyFails r B
  obtain ⟨j,hj,h⟩ := boundaryLater r (start+m+n)
  exact ⟨j,by omega,h,hm j (by omega),hn j (by omega)⟩

end EB
#print axioms EB.twos
#print axioms EB.linear
#print axioms EB.square
#print axioms EB.eventuallyFails
#print axioms EB.excluded
