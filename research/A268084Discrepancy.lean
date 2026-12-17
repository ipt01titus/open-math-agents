import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Infix
import Mathlib.Data.Multiset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Abelian squares under adjacent discrepancy at most two

Partial result for Left to Solve, oeis-a268084. Lean 4.33.1 and Mathlib.
https://lefttosolve.com/p/oeis-a268084
The four definitions below are from statements/oeis-a268084.lean by
Sudharsan Rajendiran. The switch lemma and the adjacent-length argument
adapt Qianfanshuihe’s notes 2538276, 2538780 and 2538876.
The odd-part count builds on ipt01titus’s R2 file.

Theorem A268084.lower proves a bound for any depth t and cutoff k with
4k + floor(k / 2^t) ≤ n. A268084.explicitBound gives a convenient consequence
for both the number of anagram classes and the number of different factors,
floor(4715 n / 21879) − 3. Subtraction of natural numbers truncates at zero.
The target of floor(n/4) for unrestricted words remains open here.

Call d missing when there is no abelian square of half-length d.
If d and 2md are both missing then d + 4md > n by the switch lemma.
Group the half-lengths 1 through 2k by odd part. For two misses in one group
m = 2^a, and d must belong to (floor(n/(4m+1)), floor(k/m)].
The cutoff excludes a ≥ t. In each remaining interval at most half its
members, rounded up, can be missing because neighboring misses are impossible.
Add these exceptional missing lengths to the set of realized lengths.
Its complement has at most one member per odd part. Removing the added
lengths costs at most loss n k t. This proves the bound k − loss n k t.
-/

namespace OMA.S_oeis_a268084

/-- `u` is an abelian square: an even-length nonempty word whose halves are anagrams. -/
def IsAbSq (u : List Bool) : Prop :=
  ∃ l : ℕ, 0 < l ∧ u.length = 2 * l ∧ (u.take l).Perm (u.drop l)

/-- The set of abelian squares occurring as factors of `w`. -/
def abSq (w : List Bool) : Set (List Bool) := {u | u <:+: w ∧ IsAbSq u}

/-- Number of distinct abelian squares in `w`. -/
noncomputable def numDistinct (w : List Bool) : ℕ := (abSq w).ncard

/-- Number of nonequivalent (pairwise non-anagram) abelian squares in `w`. -/
noncomputable def numNonequiv (w : List Bool) : ℕ :=
  (((↑) : List Bool → Multiset Bool) '' abSq w).ncard

end OMA.S_oeis_a268084

namespace A268084
open OMA.S_oeis_a268084

set_option maxHeartbeats 2000000 in
theorem moveLocal (A B x y a b c h : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (h₁ : -2 ≤ B-A+c-x ∧ B-A+c-x ≤ 2)
    (h₂ : -2 ≤ B-A-y+a ∧ B-A-y+a ≤ 2)
    (h₃ : -2 ≤ B-A ∧ B-A ≤ 2)
    (hn : -2 ≤ B+c-b-(A+b-a) ∧ B+c-b-(A+b-a) ≤ 2)
    (h₄ : B+c-b ≠ A+b-a)
    (s : (A ≤ h ∧ h < B ∨ B ≤ h ∧ h < A) ∧
      (A < h → y = 0) ∧ (h+1 < A → y = 1) ∧
      (B < h → x = 1) ∧ (h+1 < B → x = 0)) :
    (A+b-a ≤ h ∧ h < B+c-b ∨ B+c-b ≤ h ∧ h < A+b-a) ∧
    (A+b-a < h → c = 0) ∧ (h+1 < A+b-a → c = 1) ∧
    (B+c-b < h → a = 1) ∧ (h+1 < B+c-b → a = 0) := by
  rcases s with ⟨s,s₁,s₂,s₃,s₄⟩
  rcases s with s|s <;> constructor
  · omega
  · refine ⟨?_,?_,?_,?_⟩ <;> omega
  · omega
  · refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem thresholdLocal {N d : ℕ} {f : ℕ → ℤ}
    (hd : 0 < d) (hN : 4*d ≤ N)
    (step : ∀ i, i < N → 0 ≤ f (i+1) - f i ∧ f (i+1) - f i ≤ 1)
    (disc : ∀ i r : ℕ, i+2*r ≤ N → r+1 ≥ d → (r ≤ d+1 ∨ r = 2*d) →
      -2 ≤ f (i+2*r) - 2*f (i+r) + f i ∧ f (i+2*r) - 2*f (i+r) + f i ≤ 2)
    (W : ℕ → ℤ) (hw : ∀ i, W i = f (i+d) - f i)
    (miss : ∀ i, i+2*d ≤ N → W (i+d) ≠ W i) :
    ∃ h : ℤ, ∀ i, i+2*d ≤ N → (W i ≤ h ∧ h < W (i+d) ∨ W (i+d) ≤ h ∧ h < W i) := by
  have gap (i : ℕ) (hi : i+2*d ≤ N) : -2 ≤ W (i+d)-W i ∧ W (i+d)-W i ≤ 2 := by
    have := disc i d hi (by omega) (by omega)
    simp only [hw,show i+d+d=i+2*d by omega]
    omega
  have ex : ∃ j, j+2*d ≤ N ∧ -1 ≤ W (j+d)-W j ∧ W (j+d)-W j ≤ 1 := by
    by_contra! no
    have fixed (i : ℕ) (hi : i ≤ 2*d) : W (i+d)-W i = W d - W 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        have a := no i (by omega)
        have b := no (i+1) (by omega)
        have c := gap i (by omega)
        have e := gap (i+1) (by omega)
        have g := step i (by omega)
        have l := step (i+d) (by omega)
        have m := step (i+d+d) (by omega)
        specialize ih (by omega)
        simp only [hw] at a b c e ih ⊢
        rw [show i+1+d=i+d+1 by omega, show i+d+1+d=i+d+d+1 by omega] at b e ⊢
        omega
    have a := fixed d (by omega)
    have b := fixed (d+d) (by omega)
    have c := disc 0 (2*d) (by omega) (by omega) (by omega)
    have e := no 0 (by omega)
    simp only [hw, Nat.zero_add,show d+d=2*d by omega, show 2*d+d=3*d by omega,
      show 3*d+d=2*(2*d) by omega] at a b c e
    omega
  let j := Nat.find ex
  obtain ⟨hj, hj₁, hj₂⟩ := (show j+2*d ≤ N ∧ -1 ≤ W (j+d)-W j ∧ W (j+d)-W j ≤ 1 from Nat.find_spec ex)
  have ne := miss j hj
  let h := min (W j) (W (j+d))
  have hj₃ : W j = h ∧ W (j+d) = h+1 ∨ W j = h+1 ∧ W (j+d) = h := by
    unfold h
    omega
  have right (i : ℕ) (hi : i+2*d ≤ N) (ji : j ≤ i) :
      (W i ≤ h ∧ h < W (i+d) ∨ W (i+d) ≤ h ∧ h < W i) ∧
      (W i < h → f (i+2*d) - f (i+2*d-1) = 0) ∧
      (h+1 < W i → f (i+2*d) - f (i+2*d-1) = 1) ∧
      (W (i+d) < h → f i - f (i-1) = 1) ∧
      (h+1 < W (i+d) → f i - f (i-1) = 0) := by
    induction i, ji using Nat.le_induction with
    | base => omega
    | succ i ji ih =>
      have prev := ih (by omega)
      have plus : -2 ≤ W (i+d)-W i+(f (i+2*d+1)-f (i+2*d))-(f i-f (i-1)) ∧
          W (i+d)-W i+(f (i+2*d+1)-f (i+2*d))-(f i-f (i-1)) ≤ 2 := by
        by_cases hi0 : i = 0
        · have : j = i := by omega
          rw [this] at hj₃
          have := step (i+2*d) (by omega)
          rw [show i-1=i by omega]
          omega
        have u := disc (i-1) (d+1) (by omega) (by omega) (by omega)
        rw [show i-1+2*(d+1)=i+2*d+1 by omega,show i-1+(d+1)=i+d by omega] at u
        simp only [hw, show i+d+d=i+2*d by omega]
        omega
      have minus : -2 ≤ W (i+d)-W i-(f (i+2*d)-f (i+2*d-1))+(f (i+1)-f i) ∧
          W (i+d)-W i-(f (i+2*d)-f (i+2*d-1))+(f (i+1)-f i) ≤ 2 := by
        have u := disc (i+1) (d-1) (by omega) (by omega) (by omega)
        rw [show i+1+2*(d-1)=i+2*d-1 by omega,show i+1+(d-1)=i+d by omega] at u
        simp only [hw, show i+d+d=i+2*d by omega]
        omega
      have u : W (i+1) = W i + (f (i+d+1)-f (i+d)) - (f (i+1)-f i) := by
        simp only [hw, show i+1+d=i+d+1 by omega]
        omega
      have v : W (i+1+d) = W (i+d) + (f (i+2*d+1)-f (i+2*d)) - (f (i+d+1)-f (i+d)) := by
        simp only [hw, show i+1+d=i+d+1 by omega, show i+d+1+d=i+2*d+1 by omega,
          show i+d+d=i+2*d by omega]
        omega
      have nxt := gap (i+1) hi
      have bad := miss (i+1) hi
      rw [v,u] at nxt bad
      rw [v,u,show i+1+2*d=i+2*d+1 by omega,Nat.add_sub_cancel,Nat.add_sub_cancel]
      exact moveLocal _ _ _ _ _ _ _ _ (step i (by omega)) (step (i+d) (by omega))
        (step (i+2*d) (by omega)) plus minus (gap i (by omega)) nxt bad prev
  refine ⟨h,fun i hi => ?_⟩
  by_cases hji : j ≤ i
  · exact (right i hi hji).1
  have before (u : ℕ) (hu : u ≤ j) :
      W u ≤ h ∧ h < W (u+d) ∨ W (u+d) ≤ h ∧ h < W u := by
    induction hu using Nat.decreasingInduction with
    | self => omega
    | of_succ u hu ih =>
      have no := Nat.find_min ex (show u < j by omega)
      have t := gap u (by omega)
      have inc (v : ℕ) (hv : v+d < N) : -1 ≤ W (v+1)-W v ∧ W (v+1)-W v ≤ 1 := by
        have := step v (by omega)
        have := step (v+d) hv
        simp only [hw,show v+1+d=v+d+1 by omega]
        omega
      have a := inc u (by omega)
      have b := inc (u+d) (by omega)
      have together : -1 ≤ W (u+1)+W (u+d+1)-(W u+W (u+d)) ∧
          W (u+1)+W (u+d+1)-(W u+W (u+d)) ≤ 1 := by
        have := step u (by omega)
        have := step (u+d+d) (by omega)
        simp only [hw,show u+1+d=u+d+1 by omega,show u+d+1+d=u+d+d+1 by omega]
        omega
      have later := gap (u+1) (by omega)
      rw [show u+1+d=u+d+1 by omega] at ih later
      omega
  exact before i (by omega)

theorem forced {N d m : ℕ} {f : ℕ → ℤ}
    (hd : 0 < d) (hm : 0 < m) (fit : d + 2*(m*(2*d)) ≤ N)
    (step : ∀ i, i < N → 0 ≤ f (i+1) - f i ∧ f (i+1) - f i ≤ 1)
    (disc : ∀ i r : ℕ, i+2*r ≤ N → r+1 ≥ d → (r ≤ d+1 ∨ r = 2*d) →
      -2 ≤ f (i+2*r) - 2*f (i+r) + f i ∧ f (i+2*r) - 2*f (i+r) + f i ≤ 2)
    (miss : ∀ i, i+2*d ≤ N → f (i+2*d) + f i ≠ 2*f (i+d)) :
    ∃ j, j < d ∧ f (j+2*(m*(2*d))) + f j = 2*f (j+m*(2*d)) := by
  have ge := Nat.mul_le_mul_right (2*d) hm
  rw [Nat.one_mul] at ge
  have hN : 4*d ≤ N := by omega
  let W := fun i => f (i+d)-f i
  obtain ⟨h, cut⟩ := thresholdLocal hd hN step disc W (fun _ => rfl) (by
    intro i hi
    have := miss i hi
    unfold W
    rw [show i+d+d=i+2*d by omega]
    omega)
  have rise (i : ℕ) (hi : i+d < N) : -1 ≤ W (i+1)-W i ∧ W (i+1)-W i ≤ 1 := by
    have := step i (by omega)
    have := step (i+d) hi
    unfold W
    rw [show i+1+d=i+d+1 by omega]
    omega
  have sw : ∃ j, j < d ∧ (W j ≤ h ∧ h < W (j+1) ∨ W (j+1) ≤ h ∧ h < W j) := by
    by_contra! no
    have same (i : ℕ) (hi : i ≤ d) : W i ≤ h ↔ W 0 ≤ h := by
      induction i with
      | zero => rfl
      | succ i ih =>
        specialize ih (by omega)
        have := no i (by omega)
        omega
    have := same d le_rfl
    have a := cut 0 (by omega)
    rw [zero_add] at a
    omega
  obtain ⟨j,hj,s⟩ := sw
  let flip := fun i => (W i ≤ h ∧ h < W (i+1) ∨ W (i+1) ≤ h ∧ h < W i)
  have propagate (i : ℕ) (hi : i+1+2*d ≤ N) (v : flip i) : flip (i+d) := by
    have a := cut i (by omega)
    have b := cut (i+1) hi
    unfold flip at v ⊢
    rw [show i+d+1=i+1+d by omega]
    omega
  have pair (i : ℕ) (hi : i+1+2*d ≤ N) (v : flip i) :
      f (i+2*d) = f i + (2*h+1) := by
    have a := cut i (by omega)
    have b := propagate i hi v
    have p := rise i (by omega)
    have q := rise (i+d) (by omega)
    have sum : W i + W (i+d) = 2*h+1 := by
      unfold flip at v b
      omega
    unfold W at sum
    rw [show i+d+d=i+2*d by omega] at sum
    omega
  have walk2 (t : ℕ) (bound : j+1+t*(2*d) ≤ N) :
      f (j+t*(2*d)) = f j + (t : ℤ)*(2*h+1) ∧
      (j+1+t*(2*d)+d ≤ N → flip (j+t*(2*d))) := by
    induction t with
    | zero => simp only [Nat.cast_zero, zero_mul, add_zero, true_and]; exact fun _ => s
    | succ t ih =>
      rw [Nat.succ_mul] at bound ⊢
      have aux := ih (by omega)
      have v := aux.2 (by omega)
      rw [← Nat.add_assoc]
      constructor
      · have e := pair _ (by omega) v
        rw [e,aux.1, Nat.cast_succ, add_mul, one_mul, add_assoc]
      · intro he
        rw [show j+t*(2*d)+2*d=j+t*(2*d)+d+d by omega]
        exact propagate _ (by omega) (propagate _ (by omega) v)
  have a := (walk2 m (by omega)).1
  have b := (walk2 (2*m) (by rw [Nat.mul_assoc]; omega)).1
  rw [Nat.mul_assoc, Nat.cast_mul,Nat.cast_ofNat, Int.mul_assoc] at b
  exact ⟨j,hj,by omega⟩

/-- Qianfanshuihe’s neighboring-length comparison, in threshold form. -/
theorem neighbors {N d : ℕ} {f : ℕ → ℤ}
    (hd : 0 < d) (hn : 4*(d+1) ≤ N)
    (step : ∀ i, i < N → 0 ≤ f (i+1) - f i ∧ f (i+1) - f i ≤ 1)
    (disc : ∀ i r : ℕ, i+2*r ≤ N → r ≤ 2*(d+1) →
      -2 ≤ f (i+2*r) - 2*f (i+r) + f i ∧ f (i+2*r) - 2*f (i+r) + f i ≤ 2)
    (miss : ∀ i, i+2*d ≤ N → f (i+2*d) + f i ≠ 2*f (i+d))
    (miss' : ∀ i, i+2*(d+1) ≤ N → f (i+2*(d+1)) + f i ≠ 2*f (i+(d+1))) : False := by
  let A := fun i => f (i+d)-f i
  let B := fun i => f (i+(d+1))-f i
  obtain ⟨h,c⟩ := thresholdLocal hd (show 4*d ≤ N by omega) step
    (fun i r hi _ hr => disc i r hi (by omega)) A (fun _ => rfl) (by
      intro i hi
      have := miss i hi
      unfold A
      rw [show i+d+d=i+2*d by omega]
      omega)
  obtain ⟨t,e⟩ := thresholdLocal (by omega) hn step
    (fun i r hi _ hr => disc i r hi (by omega)) B (fun _ => rfl) (by
      intro i hi
      have := miss' i hi
      unfold B
      rw [show i+(d+1)+(d+1)=i+2*(d+1) by omega]
      omega)
  let S := fun i => if t ≤ h then h < A i else A i ≤ h
  let T := fun i => if t ≤ h then t < B i else B i ≤ t
  have flip (i : ℕ) (hi : i+2*d ≤ N) : S (i+d) ↔ ¬ S i := by
    have := c i hi
    unfold S
    split <;> omega
  have contain (i : ℕ) (hi : i+(d+1) ≤ N) : (S i ∨ S (i+1)) → T i := by
    have l : A i ≤ B i ∧ B i ≤ A i+1 ∧ A (i+1) ≤ B i ∧ B i ≤ A (i+1)+1 := by
      have := step i (by omega)
      have := step (i+d) (by omega)
      unfold A B
      rw [show i+(d+1)=i+d+1 by omega,show i+1+d=i+d+1 by omega]
      omega
    unfold S T
    split <;> omega
  have two (i : ℕ) (hi : i+2 ≤ 2*d) : (S i → S (i+1)) ∧ (S (i+1) → S (i+2)) := by
    have flip' : T (i+(d+1)) ↔ ¬ T i := by
      have := e i (by omega)
      unfold T
      split <;> omega
    have b := contain (i+(d+1)) (by omega)
    rw [show i+(d+1)+1=i+2+d by omega] at b
    rw [show i+(d+1)=i+1+d by omega] at b flip'
    rw [flip _ (by omega),flip _ (by omega),flip'] at b
    have a := contain i (by omega)
    tauto
  have up (i : ℕ) (hi : i < 2*d) : S i → S (i+1) := by
    by_cases v : i+2 ≤ 2*d
    · exact (two i v).1
    have t := (two (i-1) (by omega)).2
    rwa [show i-1+1=i by omega,show i-1+2=i+1 by omega] at t
  have climb (a b : ℕ) (ha : a ≤ b) (hb : b ≤ 2*d) (h : S a) : S b := by
    induction b, ha using Nat.le_induction with
    | base => exact h
    | succ b _ ih => exact up b (by omega) (ih (by omega))
  have a := flip 0 (by omega)
  rw [zero_add] at a
  have b := flip d (by omega)
  have p := climb 0 d (by omega) (by omega)
  have q := climb d (d+d) (by omega) (by omega)
  tauto

theorem split_off (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, p % 2 = 1 ∧ p ≤ n ∧ ∃ a : ℕ, n = 2^a*p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n % 2 = 1
    · exact ⟨n,h,le_rfl,0,by simp⟩
    obtain ⟨p, hp, le, a, ea⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨p,hp,by omega,a+1,?_⟩
    rw [pow_succ', Nat.mul_assoc, ← ea]
    omega

theorem comparable {p a b : ℕ} (h : a < b) :
    ∃ m : ℕ, 0 < m ∧ (∃ a : ℕ, m = 2^a) ∧ 2^b*p = m*(2*(2^a*p)) := by
  refine ⟨2^(b-(a+1)),Nat.pow_pos (by omega),⟨_,rfl⟩,?_⟩
  rw [← Nat.mul_assoc 2 (2^a), ← pow_succ', ← Nat.mul_assoc, ← pow_add,
    Nat.sub_add_cancel h]

theorem repeated_gap (k : ℕ) (S : Set ℕ) (hs : S.ncard < k) (fin : S.Finite) :
    ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ (∃ a : ℕ, m = 2^a) ∧ d ≤ k ∧ m*(2*d) ≤ 2*k ∧ d ∉ S ∧ m*(2*d) ∉ S := by
  classical
  by_contra! no
  let I := (↑(Finset.Icc 1 (2*k)) : Set ℕ)
  let J := (↑(Finset.Icc 1 k) : Set ℕ)
  have ci : I.ncard = 2*k := by unfold I; rw [Set.ncard_coe_finset,Nat.card_Icc]; omega
  have cj : J.ncard = k := by unfold J; rw [Set.ncard_coe_finset,Nat.card_Icc]; omega
  let M := I \ S
  have aux (n : ℕ) : ∃ p, n ∈ M → p % 2 = 1 ∧ p ≤ n ∧ ∃ a : ℕ, n = 2^a*p := by
    by_cases h : n ∈ M
    · have hn : 1 ≤ n ∧ n ≤ 2*k := Finset.mem_Icc.mp h.1
      obtain ⟨p,hp⟩ := split_off n hn.1
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0,fun t => (h t).elim⟩
  choose p hp using aux
  have once (x y : ℕ) (hx : x ∈ M) (hy : y ∈ M)
      (a b : ℕ) (e : x = 2^a*p x) (g : y = 2^b*p x) (h : a < b) : False := by
    obtain ⟨m,hm,pm,u⟩ := comparable (p:=p x) h
    rw [← e, ← g] at u
    have xx : 1 ≤ x ∧ x ≤ 2*k := Finset.mem_Icc.mp hx.1
    have yy : 1 ≤ y ∧ y ≤ 2*k := Finset.mem_Icc.mp hy.1
    have l := Nat.mul_le_mul_right (2*x) hm
    rw [Nat.one_mul] at l
    exact hy.2 (u.symm ▸ no x m xx.1 hm pm (by omega) (by omega) hx.2)
  have small : M.ncard ≤ J.ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun n => p n/2 + 1) _ _ (Finset.finite_toSet _)
    · intro n hn
      obtain ⟨a,b,_⟩ := hp n hn
      have nn : 1 ≤ n ∧ n ≤ 2*k := Finset.mem_Icc.mp hn.1
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro x hx y hy eq
      obtain ⟨a,_,i,ei⟩ := hp x hx
      obtain ⟨b,_,j,ej⟩ := hp y hy
      have u : p x = p y := by dsimp at eq; omega
      rcases lt_trichotomy i j with l|l|l
      · rw [← u] at ej
        exact (once x y hx hy i j ei ej l).elim
      · rw [ei,ej,u,l]
      · rw [u] at ei
        exact (once y x hy hx j i ej ei l).elim
  have le : I.ncard ≤ M.ncard + S.ncard := by
    have hm : M.Finite := (Finset.finite_toSet _).subset Set.sdiff_subset
    apply le_trans _ (Set.ncard_union_le M S)
    apply Set.ncard_le_ncard _ (hm.union fin)
    intro i hi
    by_cases h : i ∈ S
    · exact Or.inr h
    · exact Or.inl ⟨hi,h⟩
  omega

theorem counts (v : List Bool) : v.count false + v.count true = v.length := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> simp <;> omega

theorem step_type (w : List Bool) (i d : ℕ) (hd : 0 < d) (h : i + 2*d ≤ w.length)
    (e : (w.take i).count true + (w.take (i+2*d)).count true = 2 * (w.take (i+d)).count true) :
    (w.drop i).take (2*d) ∈ abSq w := by
  have hl : ((w.drop i).take (2*d)).length = 2*d := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  refine ⟨(List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix, d, hd, hl, ?_⟩
  rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, show 2*d-d=d by omega,
    List.drop_drop, List.perm_iff_count]
  rw [show i+2*d=i+d+d by omega, List.take_add (i:=i+d), List.count_append,
      List.take_add (i:=i) (j:=d), List.count_append] at e
  have h₁ := counts ((w.drop i).take d)
  have h₂ := counts ((w.drop (i+d)).take d)
  simp only [List.length_take, List.length_drop] at h₁ h₂
  intro b
  cases b <;> omega

theorem walk {w : List Bool} {f : ℕ → ℤ} (hf : ∀ i, f i = ((w.take i).count true : ℤ))
    (i : ℕ) (_ : i < w.length) : 0 ≤ f (i+1)-f i ∧ f (i+1)-f i ≤ 1 := by
  rw [hf,hf,List.take_add_one,List.count_append]
  cases w[i]? with
  | none => simp
  | some b => cases b <;> simp

/-- Independent subsets of an interval have at most one element per pair. -/
theorem sparse (a b : ℕ) (S : Set ℕ)
    (sep : ∀ i, a < i → i+1 ≤ b → i ∉ S → i+1 ∉ S → False) :
    let U := {i | a < i ∧ i ≤ b ∧ i ∉ S}
    U.Finite ∧ U.ncard ≤ (b-a+1)/2 := by
  let J := (↑(Finset.Icc 1 ((b-a+1)/2)) : Set ℕ)
  have cj : J.ncard = (b-a+1)/2 := by
    unfold J
    rw [Set.ncard_coe_finset,Nat.card_Icc]
    omega
  constructor
  · apply (Finset.finite_toSet (Finset.Icc a b)).subset
    exact fun i h => Finset.mem_Icc.mpr ⟨h.1.le,h.2.1⟩
  · rw [← cj]
    apply Set.ncard_le_ncard_of_injOn (fun i => (i-a+1)/2) _ _ (Finset.finite_toSet _)
    · rintro i ⟨hi,hu,_⟩
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro i ⟨hi,hu,hv⟩ j ⟨hj,hx,hy⟩ eq
      dsimp only at eq
      have : i = j ∨ i+1 = j ∨ j+1 = i := by omega
      rcases this with rfl|rfl|rfl
      · rfl
      · exact (sep i hi hx hv hy).elim
      · exact (sep j hj hu hy hv).elim

/-- At step a we allow a collision only in (n/(4·2^a+1), k/2^a]. -/
def loss (n k : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => loss n k a + (k/2^a - n/(4*2^a+1) + 1)/2

theorem cover (n k : ℕ) (S : Set ℕ)
    (sep : ∀ i, 0 < i → i+1 ≤ k → i ∉ S → i+1 ∉ S → False) (t : ℕ) :
    ∃ U : Set ℕ, U.Finite ∧ U.ncard ≤ loss n k t ∧
      ∀ a d : ℕ, a < t → 2^a*d ≤ k → n < d+2*(2^a*(2*d)) → d ∉ S → d ∈ U := by
  induction t with
  | zero =>
    exact ⟨∅,Set.finite_empty,by simp [loss],fun a d ha => by omega⟩
  | succ t ih =>
    obtain ⟨U,fin,bnd,all⟩ := ih
    let V := {i | n/(4*2^t+1) < i ∧ i ≤ k/2^t ∧ i ∉ S}
    have p : 0 < (2:ℕ)^t := Nat.pow_pos (by omega)
    have le := Nat.div_le_self k (2^t)
    obtain ⟨fv,cv⟩ := sparse (n/(4*2^t+1)) (k/2^t) S (fun i hi hi' => sep i (Nat.zero_lt_of_lt hi) (hi'.trans le))
    refine ⟨U ∪ V,fin.union fv,le_trans (Set.ncard_union_le _ _) (Nat.add_le_add bnd cv),?_⟩
    intro a d ha hd bad nd
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h|rfl
    · exact Or.inl (all a d h hd bad nd)
    · right
      refine ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr ?_,(Nat.le_div_iff_mul_le p).mpr ?_,nd⟩
      · rw [show d*(4*2^a+1) = d+2*(2^a*(2*d)) by
          rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]; congr 1; rw [show 4=2*2 by rfl]; ac_rfl]
        exact bad
      · rwa [Nat.mul_comm]

theorem count_lengths (n k t : ℕ) (S : Set ℕ) (fin : S.Finite)
    (stop : k/2^t + 4*k ≤ n)
    (sep : ∀ i, 0 < i → i+1 ≤ k → i ∉ S → i+1 ∉ S → False)
    (hit : ∀ d m, 0 < d → 0 < m → d+2*(m*(2*d)) ≤ n → d ∉ S → m*(2*d) ∈ S) :
    k-loss n k t ≤ S.ncard := by
  obtain ⟨U,fu,bu,all⟩ := cover n k S sep t
  by_contra! h
  have small : (S ∪ U).ncard < k := by
    have := Set.ncard_union_le S U
    omega
  obtain ⟨d,m,hd,hm,⟨a,pa⟩,_,bound,nd,ne⟩ := repeated_gap k (S ∪ U) small (fin.union fu)
  have ns : d ∉ S := fun mem => nd (Or.inl mem)
  have bad : n < d+2*(m*(2*d)) := by
    by_contra! fit
    exact ne (Or.inl (hit d m hd hm fit ns))
  subst m
  have hdk : 2^a*d ≤ k := by
    rw [show 2^a*(2*d)=2*(2^a*d) by ac_rfl] at bound
    omega
  by_cases ha : a < t
  · exact nd (Or.inr (all a d ha hdk bad ns))
  have smallp : (2:ℕ)^t ≤ 2^a := Nat.pow_le_pow_right (by omega) (by omega)
  have sd : d ≤ k/2^t := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (by
    rw [Nat.mul_comm]
    exact le_trans (Nat.mul_le_mul_right d smallp) hdk)
  omega

def Disc (w : List Bool) : Prop :=
  let f := fun j => ((w.take j).count true : ℤ)
  ∀ i r : ℕ, i+2*r ≤ w.length →
    -2 ≤ f (i+2*r)-2*f (i+r)+f i ∧ f (i+2*r)-2*f (i+r)+f i ≤ 2

/-- A family of lower bounds, allowing any depth t and cutoff k
with four times k plus floor(k/2^t) at most the word length. -/
theorem lower (w : List Bool) (disc : Disc w) (k t : ℕ)
    (stop : k/2^t+4*k ≤ w.length) :
    k-loss w.length k t ≤ numNonequiv w ∧ k-loss w.length k t ≤ numDistinct w := by
  let f := fun j => ((w.take j).count true : ℤ)
  have hf : ∀ j, f j = ((w.take j).count true : ℤ) := fun _ => rfl
  let T := ((↑) : List Bool → Multiset Bool) '' abSq w
  let S := (fun s : Multiset Bool => s.card/2) '' T
  have finite : (abSq w).Finite := by
    apply (w.sublists.toFinset.finite_toSet).subset
    intro v hv
    simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists] using hv.1.sublist
  have ft : T.Finite := finite.image _
  have miss (a : ℕ) (ha : 0 < a) (hna : a ∉ S) (i : ℕ) (hi : i+2*a ≤ w.length)
      (e : f (i+2*a)+f i = 2*f (i+a)) : False := by
    simp only [hf] at e
    apply hna
    refine ⟨↑((w.drop i).take (2*a)), ⟨_,step_type w i a ha hi (by omega),rfl⟩,?_⟩
    simp only [Multiset.coe_card,List.length_take,List.length_drop]
    omega
  have bd : k-loss w.length k t ≤ S.ncard := by
    have h4 : 4*k ≤ w.length := le_trans (Nat.le_add_left _ _) stop
    refine count_lengths _ _ _ S (ft.image _) stop ?_ ?_
    · intro i hi hi' n m
      exact neighbors hi (by omega) (walk hf) (fun j r hj _ => disc j r hj)
        (miss i hi n) (miss (i+1) (by omega) m)
    · intro d m hd hm fit nd
      by_contra ne
      obtain ⟨j,hj,eq⟩ := forced hd hm fit (walk hf) (fun j r hj _ _ => disc j r hj)
        (miss d hd nd)
      exact miss _ (Nat.mul_pos hm (by omega)) ne j (by omega) eq
  have low : k-loss w.length k t ≤ numNonequiv w := bd.trans (Set.ncard_image_le ft)
  exact ⟨low,low.trans (Set.ncard_image_le finite)⟩

theorem levelFour (w : List Bool) (disc : Disc w) :
    let k := 16*w.length/65
    k-loss w.length k 4 ≤ numNonequiv w ∧ k-loss w.length k 4 ≤ numDistinct w := by
  apply lower w disc _ 4
  change 16*w.length/65/16+4*(16*w.length/65) ≤ w.length
  omega

set_option maxHeartbeats 1200000 in
theorem arithmetic (n : ℕ) :
    4715*n/21879 - 3 ≤ 16*n/65 - loss n (16*n/65) 4 := by
  simp only [loss, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.div_one, Nat.zero_add]
  omega

theorem explicitBound (w : List Bool) (disc : Disc w) :
    4715*w.length/21879 - 3 ≤ numNonequiv w ∧
    4715*w.length/21879 - 3 ≤ numDistinct w := by
  have q := levelFour w disc
  exact ⟨(arithmetic _).trans q.1, (arithmetic _).trans q.2⟩

end A268084

#print axioms A268084.lower
#print axioms A268084.explicitBound
