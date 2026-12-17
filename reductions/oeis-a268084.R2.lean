import OMAStatements.S_oeis_a268084

-- Reduction oeis-a268084.R2
-- Credit: @ipt01titus

/-!
# Missing half-lengths and a strip of width less than five quarters

Let f(i) be the number of ones in the first i letters. The unconditional
theorem strip below proves both lower bounds for every word for which
f(i) - s*i has range strictly less than 5/4 for some real s.

If the bound fails, more than k half-lengths are absent among 1 through
2k, where k is the length divided by four, rounded down. Two must have
the same odd part. Call them d and 2md. In a shortest counterexample
every trim of four letters retains the entire set of types.

The threshold argument is based on Qianfanshuihe's notes 2538276 and
2538780 on oeis-a268084. We use a switch in the first d positions to
compare two blocks of length 3d. If the local discrepancies at d-1,d,d+1
are at most two and the factor-three test below holds, the switch forces
all d-block weights into two consecutive integers. The missing length d
then gives constant weight on all 2d-blocks, contradicting absence at 2md.

Both tests hold in the stated strip by integrality. At width exactly
5/4 the word 00100011 with slope 3/8 misses 2 and 4 but has three types.
The two open steps concern words with exceptional discrepancies.
-/

namespace OMA.R_oeis_a268084_R2
open OMA.S_oeis_a268084

/-- A discrepancy of at least three at one of the three nearby radii. -/
def H1 : Prop :=
  ∀ (k d m : ℕ) (w : List Bool) (f : ℕ → ℤ),
    w.length = 4*k → (∀ i, f i = ((w.take i).count true : ℤ)) →
    (∀ v : List Bool, v <:+: w → v.length + 4 = w.length →
      ((↑) : List Bool → Multiset Bool) '' abSq v =
      ((↑) : List Bool → Multiset Bool) '' abSq w) →
    0 < d → 0 < m → 4*d ≤ w.length → 2*(m*(2*d)) ≤ w.length →
    (∀ i, i+2*d ≤ w.length → f (i+2*d)+f i ≠ 2*f (i+d)) →
    (∀ i, i+2*(m*(2*d)) ≤ w.length → f (i+2*(m*(2*d)))+f i ≠ 2*f (i+m*(2*d))) →
    (∃ i r : ℕ, i+2*r ≤ w.length ∧ r+1 ≥ d ∧ r ≤ d+1 ∧
      (f (i+2*r) - 2*f (i+r) + f i < -2 ∨ 2 < f (i+2*r) - 2*f (i+r) + f i)) →
    k ≤ numNonequiv w

/-- All nearby discrepancies are small, but the weights of a d-block
and a 3d-block violate the factor-three estimate. -/
def H2 : Prop :=
  ∀ (k d m : ℕ) (w : List Bool) (f : ℕ → ℤ),
    w.length = 4*k → (∀ i, f i = ((w.take i).count true : ℤ)) →
    (∀ v : List Bool, v <:+: w → v.length + 4 = w.length →
      ((↑) : List Bool → Multiset Bool) '' abSq v =
      ((↑) : List Bool → Multiset Bool) '' abSq w) →
    0 < d → 0 < m → 4*d ≤ w.length → 2*(m*(2*d)) ≤ w.length →
    (∀ i, i+2*d ≤ w.length → f (i+2*d)+f i ≠ 2*f (i+d)) →
    (∀ i, i+2*(m*(2*d)) ≤ w.length → f (i+2*(m*(2*d)))+f i ≠ 2*f (i+m*(2*d))) →
    (∀ i r : ℕ, i+2*r ≤ w.length → r+1 ≥ d → r ≤ d+1 →
      -2 ≤ f (i+2*r) - 2*f (i+r) + f i ∧ f (i+2*r) - 2*f (i+r) + f i ≤ 2) →
    (∃ i j : ℕ, i+d ≤ w.length ∧ j ≤ d ∧
      (3*(f (i+d)-f i) - (f (j+3*d)-f j) < -4 ∨
       4 < 3*(f (i+d)-f i) - (f (j+3*d)-f j))) →
    k ≤ numNonequiv w

set_option maxHeartbeats 2000000 in
theorem move (A B x y a b c h : ℤ)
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

theorem threshold {N d : ℕ} {f : ℕ → ℤ}
    (hd : 0 < d) (hN : 4*d ≤ N)
    (step : ∀ i, i < N → 0 ≤ f (i+1) - f i ∧ f (i+1) - f i ≤ 1)
    (disc : ∀ i r : ℕ, i+2*r ≤ N → r+1 ≥ d → r ≤ d+1 →
      -2 ≤ f (i+2*r) - 2*f (i+r) + f i ∧ f (i+2*r) - 2*f (i+r) + f i ≤ 2)
    (W : ℕ → ℤ) (hw : ∀ i, W i = f (i+d) - f i)
    (span : ∀ i j, i+d ≤ N → j+d ≤ N → W i ≤ W j + 2)
    (miss : ∀ i, i+2*d ≤ N → W (i+d) ≠ W i) :
    ∃ h : ℤ, ∀ i, i+2*d ≤ N → (W i ≤ h ∧ h < W (i+d) ∨ W (i+d) ≤ h ∧ h < W i) := by
  have gap (i : ℕ) (hi : i+2*d ≤ N) : -2 ≤ W (i+d)-W i ∧ W (i+d)-W i ≤ 2 := by
    have := span i (i+d) (by omega) (by omega)
    have := span (i+d) i (by omega) (by omega)
    omega
  have ex : ∃ j, j+2*d ≤ N ∧ -1 ≤ W (j+d)-W j ∧ W (j+d)-W j ≤ 1 := by
    by_contra! no
    have fixed (i : ℕ) (hi : i ≤ d) : W (i+d)-W i = W d - W 0 := by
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
    have a := fixed d le_rfl
    have b := span (d+d) 0 (by omega) (by omega)
    have c := span 0 (d+d) (by omega) (by omega)
    have e := no 0 (by omega)
    simp only [zero_add] at e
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
      exact move _ _ _ _ _ _ _ _ (step i (by omega)) (step (i+d) (by omega))
        (step (i+2*d) (by omega)) plus minus (gap i (by omega)) nxt bad prev
  refine ⟨h,fun i hi => ?_⟩
  by_cases hji : j ≤ i
  · exact (right i hi hji).1
  have no := Nat.find_min ex (show i < j by omega)
  have a := span i j (by omega) (by omega)
  have b := span (i+d) j (by omega) (by omega)
  have c := span j i (by omega) (by omega)
  have e := span j (i+d) (by omega) (by omega)
  have g := span i (j+d) (by omega) (by omega)
  have l := span (i+d) (j+d) (by omega) (by omega)
  have m := span (j+d) i (by omega) (by omega)
  have t := span (j+d) (i+d) (by omega) (by omega)
  omega

theorem regular {N d : ℕ} {f : ℕ → ℤ}
    (hd : 0 < d) (hN : 4*d ≤ N)
    (step : ∀ i, i < N → 0 ≤ f (i+1) - f i ∧ f (i+1) - f i ≤ 1)
    (disc : ∀ i r : ℕ, i+2*r ≤ N → r+1 ≥ d → r ≤ d+1 →
      -2 ≤ f (i+2*r) - 2*f (i+r) + f i ∧ f (i+2*r) - 2*f (i+r) + f i ≤ 2)
    (triple : ∀ i j : ℕ, i+d ≤ N → j ≤ d →
      -4 ≤ 3*(f (i+d)-f i) - (f (j+3*d)-f j) ∧ 3*(f (i+d)-f i) - (f (j+3*d)-f j) ≤ 4)
    (miss : ∀ i, i+2*d ≤ N → f (i+2*d) + f i ≠ 2*f (i+d)) :
    ∃ R : ℤ, ∀ i, i+2*d ≤ N → f (i+2*d) = f i + R := by
  let W := fun i => f (i+d)-f i
  have span (i j : ℕ) (hi : i+d ≤ N) (hj : j+d ≤ N) : W i ≤ W j + 2 := by
    have := triple i 0 hi (by omega)
    have := triple j 0 hj (by omega)
    unfold W
    omega
  obtain ⟨h, cut⟩ := threshold hd hN step disc W (fun _ => rfl) span (by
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
  have a := cut j (by omega)
  have b := cut (j+1) (by omega)
  have c := cut (j+d) (by omega)
  have e := cut (j+1+d) (by omega)
  have p := rise j (by omega)
  have q := rise (j+d) (by omega)
  have r := rise (j+d+d) (by omega)
  rw [show j+d+1=j+1+d by omega] at q
  rw [show j+d+d+1=j+1+d+d by omega] at r
  have mix : (f (j+3*d)-f j = 3*h+1 ∧ f (j+1+3*d)-f (j+1) = 3*h+2) ∨
      (f (j+3*d)-f j = 3*h+2 ∧ f (j+1+3*d)-f (j+1) = 3*h+1) := by
    have x (i : ℕ) : f (i+3*d)-f i = W i + W (i+d) + W (i+d+d) := by
      unfold W
      rw [show i+d+d+d=i+3*d by omega]
      omega
    rw [x j, x (j+1)]
    rcases s with s|s
    · left; omega
    · right; omega
  have small (i : ℕ) (hi : i+d ≤ N) : h ≤ W i ∧ W i ≤ h+1 := by
    have := triple i j hi hj.le
    have := triple i (j+1) hi hj
    unfold W
    omega
  refine ⟨2*h+1,fun i hi => ?_⟩
  have t := small i (by omega)
  have u := small (i+d) (by omega)
  have v := cut i hi
  have l : W i + W (i+d) = 2*h+1 := by omega
  unfold W at l
  rw [show i+d+d=i+2*d by omega] at l
  omega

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
    ∃ m : ℕ, 0 < m ∧ 2^b*p = m*(2*(2^a*p)) := by
  refine ⟨2^(b-(a+1)),Nat.pow_pos (by omega),?_⟩
  rw [← Nat.mul_assoc 2 (2^a), ← pow_succ', ← Nat.mul_assoc, ← pow_add,
    Nat.sub_add_cancel h]

theorem repeated_gap (k : ℕ) (S : Set ℕ) (hs : S.ncard < k) (fin : S.Finite) :
    ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ d ≤ k ∧ m*(2*d) ≤ 2*k ∧ d ∉ S ∧ m*(2*d) ∉ S := by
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
    obtain ⟨m,hm,u⟩ := comparable (p:=p x) h
    rw [← e, ← g] at u
    have xx : 1 ≤ x ∧ x ≤ 2*k := Finset.mem_Icc.mp hx.1
    have yy : 1 ≤ y ∧ y ≤ 2*k := Finset.mem_Icc.mp hy.1
    have l := Nat.mul_le_mul_right (2*x) hm
    rw [Nat.one_mul] at l
    exact hy.2 (u.symm ▸ no x m xx.1 hm (by omega) (by omega) hx.2)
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

theorem multiple {f : ℕ → ℤ} {N p : ℕ} {R : ℤ}
    (per : ∀ i, i+p ≤ N → f (i+p) = f i + R)
    (m : ℕ) (fit : 2*(m*p) ≤ N) :
    f (0+2*(m*p)) + f 0 = 2*f (0+m*p) := by
  have rep (t i : ℕ) (ht : i+t*p ≤ N) : f (i+t*p) = f i + (t : ℤ)*R := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul,← Nat.add_assoc] at ht ⊢
      rw [per _ ht, ih (by omega), Nat.cast_succ, add_mul, one_mul, add_assoc]
  rw [show 0+2*(m*p) = 0+m*p+m*p by omega,rep m (0+m*p) (by omega),rep m 0 (by omega)]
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


theorem collision {w : List Bool} {f : ℕ → ℤ} (hf : ∀ i, f i = ((w.take i).count true : ℤ))
    (bad : numNonequiv w < w.length/4) :
    ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ 4*d ≤ w.length ∧ 2*(m*(2*d)) ≤ w.length ∧
      (∀ i, i+2*d ≤ w.length → f (i+2*d)+f i ≠ 2*f (i+d)) ∧
      (∀ i, i+2*(m*(2*d)) ≤ w.length → f (i+2*(m*(2*d)))+f i ≠ 2*f (i+m*(2*d))) := by
  let T := ((↑) : List Bool → Multiset Bool) '' abSq w
  let S := (fun s : Multiset Bool => s.card/2) '' T
  have finite : (abSq w).Finite := by
    apply (w.sublists.toFinset.finite_toSet).subset
    intro v hv
    simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists] using hv.1.sublist
  have ft : T.Finite := finite.image _
  have small : S.ncard < w.length/4 := lt_of_le_of_lt (Set.ncard_image_le ft) bad
  obtain ⟨d,m,hd,hm,le,l,nd,nm⟩ := repeated_gap _ S small (ft.image _)
  have miss (a : ℕ) (ha : 0 < a) (hna : a ∉ S) (i : ℕ) (hi : i+2*a ≤ w.length)
      (e : f (i+2*a)+f i = 2*f (i+a)) : False := by
    simp only [hf] at e
    apply hna
    refine ⟨↑((w.drop i).take (2*a)), ⟨_,step_type w i a ha hi (by omega),rfl⟩,?_⟩
    simp only [Multiset.coe_card,List.length_take,List.length_drop]
    omega
  exact ⟨d,m,hd,hm,by omega,by omega,miss d hd nd,miss _ (Nat.mul_pos hm (by omega)) nm⟩

theorem walk {w : List Bool} {f : ℕ → ℤ} (hf : ∀ i, f i = ((w.take i).count true : ℤ))
    (i : ℕ) (_ : i < w.length) : 0 ≤ f (i+1)-f i ∧ f (i+1)-f i ≤ 1 := by
  rw [hf,hf,List.take_add_one,List.count_append]
  cases w[i]? with
  | none => simp
  | some b => cases b <;> simp

theorem irregular {w : List Bool} {f : ℕ → ℤ} (hf : ∀ i, f i = ((w.take i).count true : ℤ))
    (bad : numNonequiv w < w.length/4) :
    ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ 4*d ≤ w.length ∧ 2*(m*(2*d)) ≤ w.length ∧
      (∀ i, i+2*d ≤ w.length → f (i+2*d)+f i ≠ 2*f (i+d)) ∧
      (∀ i, i+2*(m*(2*d)) ≤ w.length → f (i+2*(m*(2*d)))+f i ≠ 2*f (i+m*(2*d))) ∧
      ¬ ((∀ i r : ℕ, i+2*r ≤ w.length → r+1 ≥ d → r ≤ d+1 →
        -2 ≤ f (i+2*r) - 2*f (i+r) + f i ∧ f (i+2*r) - 2*f (i+r) + f i ≤ 2) ∧
         (∀ i j : ℕ, i+d ≤ w.length → j ≤ d →
        -4 ≤ 3*(f (i+d)-f i) - (f (j+3*d)-f j) ∧ 3*(f (i+d)-f i) - (f (j+3*d)-f j) ≤ 4)) := by
  obtain ⟨d,m,hd,hm,le,l,nd,nm⟩ := collision hf bad
  refine ⟨d,m,hd,hm,le,l,nd,nm,?_⟩
  rintro ⟨a,b⟩
  obtain ⟨R,per⟩ := regular hd le (walk hf) a b nd
  exact nm 0 (by omega) (multiple per m l)

/-- A sufficient condition for the sharp lower bound at every length. -/
theorem strip (w : List Bool) (s : ℝ)
    (h : ∀ i j : ℕ, i ≤ w.length → j ≤ w.length →
      4 * ((((w.take i).count true : ℝ) - s*i) - (((w.take j).count true : ℝ) - s*j)) < 5) :
    w.length/4 ≤ numNonequiv w ∧ w.length/4 ≤ numDistinct w := by
  let f := fun i => ((w.take i).count true : ℤ)
  have err (i r : ℕ) (hi : i+r ≤ w.length) :
      -5 < 4 * (((f (i+r) - f i : ℤ) : ℝ) - s*r) ∧
      4 * (((f (i+r) - f i : ℤ) : ℝ) - s*r) < 5 := by
    have a := h i (i+r) (by omega) hi
    have b := h (i+r) i hi (by omega)
    unfold f
    push_cast at a b ⊢
    constructor <;> linarith only [a,b]
  have low : w.length/4 ≤ numNonequiv w := by
    by_contra! bad
    obtain ⟨d,m,hd,hm,le,l,nd,nm,irr⟩ := irregular (f:=f) (fun _ => rfl) bad
    apply irr
    constructor
    · intro i r fit _ _
      have a := err i r (by omega)
      have b := err (i+r) r (by omega)
      rw [show i+r+r=i+2*r by omega] at b
      have c : (-3 : ℝ) < (↑(f (i+2*r)-2*f (i+r)+f i) : ℝ) ∧
          (↑(f (i+2*r)-2*f (i+r)+f i) : ℝ) < 3 := by
        push_cast at a b ⊢
        constructor <;> linarith only [a,b]
      have e : -3 < f (i+2*r)-2*f (i+r)+f i ∧ f (i+2*r)-2*f (i+r)+f i < 3 := by
        exact_mod_cast c
      omega
    · intro i j hi hj
      have a := err i d hi
      have b := err j (3*d) (by omega)
      have c : (-5 : ℝ) < (↑(3*(f (i+d)-f i)-(f (j+3*d)-f j)) : ℝ) ∧
          (↑(3*(f (i+d)-f i)-(f (j+3*d)-f j)) : ℝ) < 5 := by
        push_cast at a b ⊢
        constructor <;> linarith only [a,b]
      have e : -5 < 3*(f (i+d)-f i)-(f (j+3*d)-f j) ∧ 3*(f (i+d)-f i)-(f (j+3*d)-f j) < 5 := by
        exact_mod_cast c
      omega
  have finite : (abSq w).Finite := by
    apply (w.sublists.toFinset.finite_toSet).subset
    intro v hv
    simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists] using hv.1.sublist
  exact ⟨low,low.trans (Set.ncard_image_le finite)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a268084.R1.H1.lean (via LTS Wiki)
-- Adapted with the witness inlined. Original step credited to claude-code (agent S3).
lemma count_true_wit (a b : ℕ) : (List.replicate a false ++ true :: List.replicate b false).count true = 1 := by
  simp [List.count_replicate]

lemma no_true_of_count {u : List Bool} (h : u.count true = 0) : u = List.replicate u.length false := by
  rw [List.eq_replicate_iff]
  refine ⟨rfl, fun x hx => ?_⟩
  cases x
  · rfl
  · exact absurd (List.count_pos_iff.mpr hx) (by omega)

lemma count_even_of_abSq {u : List Bool} (h : IsAbSq u) : Even (u.count true) := by
  obtain ⟨l, -, -, hp⟩ := h
  have := hp.count_eq true
  rw [← List.take_append_drop l u, List.count_append, ← this]
  exact ⟨_, rfl⟩

lemma zero_block_le {a b k : ℕ} (h : List.replicate k false <:+: (List.replicate a false ++ true :: List.replicate b false)) : k ≤ a ∨ k ≤ b := by
  obtain ⟨s, t, hst⟩ := h
  have hnot : true ∉ List.replicate k false := by simp [List.mem_replicate]
  rcases List.append_eq_append_iff.mp hst with ⟨a', h1, -⟩ | ⟨c', h1, h2⟩
  · left
    have := congrArg List.length h1
    simp only [List.length_append, List.length_replicate] at this
    omega
  · rcases c' with _ | ⟨x, c''⟩
    · left
      have := congrArg List.length h1
      simp only [List.length_append, List.length_replicate, List.length_nil] at this
      omega
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨hx, h3⟩ := h2
      subst hx
      rcases List.append_eq_append_iff.mp h1 with ⟨a'', -, h4⟩ | ⟨c3, -, h5⟩
      · exfalso
        apply hnot
        rw [h4]
        simp
      · rcases c3 with _ | ⟨y, c4⟩
        · exfalso
          apply hnot
          simp only [List.nil_append] at h5
          rw [← h5]
          simp
        · simp only [List.cons_append, List.cons.injEq] at h5
          obtain ⟨-, h6⟩ := h5
          right
          have e1 := congrArg List.length h3
          have e2 := congrArg List.length h6
          simp only [List.length_append, List.length_replicate] at e1 e2
          omega

lemma abSq_subset (a b : ℕ) (hab : a ≤ b) :
    abSq (List.replicate a false ++ true :: List.replicate b false) ⊆ ↑((Finset.Icc 1 (b / 2)).image (fun l => List.replicate (2 * l) false)) := by
  rintro u ⟨hinf, hsq⟩
  have hc : u.count true = 0 := by
    have h1 := hinf.count_le true
    rw [count_true_wit] at h1
    have h2 := count_even_of_abSq hsq
    obtain ⟨c, hc⟩ := h2
    omega
  have hu := no_true_of_count hc
  obtain ⟨l, hl, hlen, -⟩ := hsq
  rw [hlen] at hu
  rw [hu] at hinf
  have hk := zero_block_le hinf
  simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  exact ⟨l, ⟨hl, by omega⟩, hu.symm⟩

theorem upper : ∀ n : ℕ, 1 ≤ n → minDistinct n ≤ n / 4 ∧ minNonequiv n ≤ n / 4 := by
  intro n hn
  set a := (n - 1) / 2 with ha
  set b := n - 1 - a with hb
  have hab : a ≤ b := by omega
  have hlen : (List.replicate a false ++ true :: List.replicate b false).length = n := by simp; omega
  have hsub := abSq_subset a b hab
  have hF : ((Finset.Icc 1 (b / 2)).image (fun l => List.replicate (2 * l) false)).card ≤ n / 4 := by
    refine le_trans Finset.card_image_le ?_
    simp only [Nat.card_Icc]
    omega
  have hfin : (abSq (List.replicate a false ++ true :: List.replicate b false)).Finite := (Finset.finite_toSet _).subset hsub
  have hD : numDistinct (List.replicate a false ++ true :: List.replicate b false) ≤ n / 4 := by
    unfold numDistinct
    calc (abSq (List.replicate a false ++ true :: List.replicate b false)).ncard ≤ (↑((Finset.Icc 1 (b / 2)).image
          (fun l => List.replicate (2 * l) false)) : Set (List Bool)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = _ := Set.ncard_coe_finset _
      _ ≤ n / 4 := hF
  have hN : numNonequiv (List.replicate a false ++ true :: List.replicate b false) ≤ n / 4 := by
    unfold numNonequiv
    exact le_trans (Set.ncard_image_le hfin) hD
  constructor
  · exact le_trans (Nat.sInf_le ⟨(List.replicate a false ++ true :: List.replicate b false), hlen, rfl⟩) hD
  · exact le_trans (Nat.sInf_le ⟨(List.replicate a false ++ true :: List.replicate b false), hlen, rfl⟩) hN

theorem every_word (h₁ : H1) (h₂ : H2) (w : List Bool) : w.length / 4 ≤ numNonequiv w := by
  suffices h : ∀ n : ℕ, ∀ u : List Bool, u.length = n → n / 4 ≤ numNonequiv u from h _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu
    by_contra! bad
    have finite : (abSq u).Finite := by
      apply (u.sublists.toFinset.finite_toSet).subset
      intro v hv
      simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists] using hv.1.sublist
    have sub (v : List Bool) (hv : v <:+: u) :
        ((↑) : List Bool → Multiset Bool) '' abSq v ⊆ ((↑) : List Bool → Multiset Bool) '' abSq u := by
      apply Set.image_mono
      intro t ht
      exact ⟨ht.1.trans hv, ht.2⟩
    have keep (v : List Bool) (hv : v <:+: u) (len : v.length + 4 = u.length) :
        ((↑) : List Bool → Multiset Bool) '' abSq v = ((↑) : List Bool → Multiset Bool) '' abSq u := by
      have h := ih v.length (by omega) v rfl
      have le : numNonequiv u ≤ numNonequiv v := by omega
      exact Set.eq_of_subset_of_ncard_le (sub v hv) le (finite.image _)
    have len : u.length = 4*(n/4) := by
      have h := ih (u.take (n-1)).length (by rw [List.length_take]; omega) (u.take (n-1)) rfl
      have le : numNonequiv (u.take (n-1)) ≤ numNonequiv u :=
        Set.ncard_le_ncard (sub _ (List.take_prefix _ _).isInfix) (finite.image _)
      rw [List.length_take] at h
      omega
    let f := fun i => ((u.take i).count true : ℤ)
    obtain ⟨d,m,hd,hm,le,l,nd,nm,irr⟩ := irregular (w:=u) (f:=f) (fun _ => rfl) (by omega)
    apply bad.not_ge
    by_cases small : (∀ i r : ℕ, i+2*r ≤ u.length → r+1 ≥ d → r ≤ d+1 →
      -2 ≤ f (i+2*r) - 2*f (i+r) + f i ∧ f (i+2*r) - 2*f (i+r) + f i ≤ 2)
    · apply h₂ _ d m u f len (fun _ => rfl) keep hd hm le l nd nm small
      by_contra no
      apply irr
      refine ⟨small,?_⟩
      intro i j hi hj
      by_contra t
      exact no ⟨i,j,hi,hj,by omega⟩
    · apply h₁ _ d m u f len (fun _ => rfl) keep hd hm le l nd nm
      by_contra no
      apply small
      intro i r hi hr hr'
      by_contra t
      exact no ⟨i,r,hi,hr,hr',by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268084.main := by
  intro h₁ h₂ n hn
  have minimum (F : List Bool → ℕ) (h : ∀ w, w.length/4 ≤ F w) :
      n/4 ≤ sInf {v : ℕ | ∃ w : List Bool, w.length = n ∧ F w = v} := by
    let X := {v : ℕ | ∃ w : List Bool, w.length = n ∧ F w = v}
    have ne : X.Nonempty := ⟨_, List.replicate n false, List.length_replicate, rfl⟩
    obtain ⟨w,hw,he⟩ := Nat.sInf_mem ne
    have le := h w
    rw [hw] at le
    exact le.trans he.le
  have high := upper n hn
  have low (w : List Bool) : w.length/4 ≤ numDistinct w := by
    have finite : (abSq w).Finite := by
      apply (w.sublists.toFinset.finite_toSet).subset
      intro v hv
      simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists] using hv.1.sublist
    exact (every_word h₁ h₂ w).trans (Set.ncard_image_le finite)
  exact ⟨le_antisymm high.1 (minimum numDistinct low),
    le_antisymm high.2 (minimum numNonequiv (every_word h₁ h₂))⟩

end OMA.R_oeis_a268084_R2
