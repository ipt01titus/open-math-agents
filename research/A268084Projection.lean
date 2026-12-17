import A268084Rigidity

/-!
# A268084. Guaranteed projections in arbitrary binary words

For a word with R copies of a and B of the other letter, all positive
a-half-counts x with (2⌊√B⌋+3)x ≤ R+1 occur. One may add the pure
types of the other letter. In particular n < 8(T+2)² for the number T of
anagram types of abelian squares. This partial bound applies without
any regularity, discrepancy, or run assumption.

Consider the prefix walk recording the number of a's. Write g(j) for
the first prefix position with j copies of a, adding g(R+1)=n+1.
If width x is absent, the second differences

  g(j)+g(j+2x)−2g(j+x)

are nonzero, and a negative one cannot be followed by a positive one.
Otherwise the endpoints can be adjusted independently within their two
columns until the middle is exact. Thus successive increments at spacing x
increase strictly and then decrease strictly, allowing a peak at an end.
Each increment is at least x, and the i-th one must exceed x by at least
its distance to the nearer end. A sequence of 2s+1 such increments costs
at least s² copies of the other letter.

The proof uses the prefix walk, inverse_walk, and tally from A268084Rigidity.
The two endpoints of the cone need no prescribed heights.
-/

namespace Extremal.Projection
open OMA.S_oeis_a268084 AbelianSquareObstruction

/-- If every adjacent comparison is strict and there is no valley, each
entry is at least its distance from the nearer endpoint above the floor. -/
theorem cone (d : ℕ → ℕ) (m x : ℕ)
    (base : ∀ i, i ≤ m → x ≤ d i)
    (novalley : ∀ i j, i ≤ j → j < m → d (i+1) ≤ d i → d (j+1) < d j)
    (i : ℕ) (hi : i ≤ m) : x + min i (m-i) ≤ d i := by
  by_cases h : ∀ j, j < i → d j < d (j+1)
  · have left (k : ℕ) (hk : k ≤ i) : x + k ≤ d k := by
      induction k with
      | zero => simpa using base 0 (by omega)
      | succ k ih =>
        have := ih (by omega)
        have := h k (by omega)
        omega
    have := left i le_rfl
    omega
  push Not at h
  obtain ⟨a,ha,hb⟩ := h
  have right (k : ℕ) (hk : k ≤ m-i) : x+k ≤ d (m-k) := by
    induction k with
    | zero => simpa using base m le_rfl
    | succ k ih =>
      have := ih (by omega)
      have v := novalley a (m-(k+1)) (by omega) (by omega) hb
      rw [show m-(k+1)+1=m-k by omega] at v
      omega
  have r := right (m-i) le_rfl
  rw [show m-(m-i)=i by omega] at r
  omega

/-- Add the two flanks of the cone and then its central value. -/
theorem cone_mass (h : ℕ → ℕ) (s x : ℕ)
    (base : ∀ i, i ≤ 2*s → h i + x ≤ h (i+1))
    (novalley : ∀ i j, i ≤ j → j < 2*s → h (i+1+1) + h i ≤ 2*h (i+1) →
      h (j+1+1) + h j < 2*h (j+1)) :
    (2*s+1)*x + s*s ≤ h (2*s+1) := by
  let d (i : ℕ) := h (i+1) - h i
  have fl (i : ℕ) (hi : i ≤ 2*s) : x ≤ d i := by
    have := base i hi
    unfold d; omega
  have nv (i j : ℕ) (l : i ≤ j) (r : j < 2*s)
      (le : d (i+1) ≤ d i) : d (j+1) < d j := by
    have := base i (by omega)
    have := base (i+1) (by omega)
    have := base j (by omega)
    have := base (j+1) (by omega)
    unfold d at *
    have := novalley i j l r (by omega)
    omega
  have lower (i : ℕ) (hi : i ≤ 2*s) :
      h i + x + min i (2*s-i) ≤ h (i+1) := by
    have := cone d (2*s) x fl nv i hi
    have := base i hi
    unfold d at *
    omega
  have wings (k : ℕ) (hk : k ≤ s) :
      h (2*s+1-k) + 2*(k*x) + k*k ≤ h k + h (2*s+1) + k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := ih (by omega)
      have := lower k (by omega)
      have r := lower (2*s-k) (by omega)
      rw [show 2*s-k+1=2*s+1-k by omega] at r
      rw [show 2*s+1-(k+1)=2*s-k by omega,Nat.succ_mul k x,Nat.succ_mul k (k+1),Nat.mul_succ k k]
      omega
  have z := wings s le_rfl
  rw [show 2*s+1-s=s+1 by omega] at z
  have := lower s (by omega)
  rw [Nat.succ_mul (2*s) x,Nat.mul_assoc]
  omega

def found (f : ℕ → ℕ) (N x : ℕ) : Prop :=
  ∃ i d, 0 < d ∧ i+2*d ≤ N ∧
    f (i+d) = f i + x ∧ f (i+2*d) = f (i+d) + x

/-- Columns of a binary prefix walk, described by the first visit to each
abscissa and a final sentinel one beyond the endpoint. -/
theorem columns {f : ℕ → ℕ} {N : ℕ} (h0 : f 0 = 0)
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1) :
    ∃ g : ℕ → ℕ, (∀ j, j ≤ f N + 1 → g j ≤ N+1 ∧ g j + f N ≤ N+j) ∧
      (∀ j k, j ≤ k → k ≤ f N + 1 → g j + (k-j) ≤ g k) ∧
      (∀ j i, j ≤ f N → g j ≤ i → i < g (j+1) → f i = j) := by
  let F (i : ℕ) := if i ≤ N then f i else f N + 1
  have eq (i : ℕ) (h : i ≤ N) : F i = f i := if_pos h
  have endF : F (N+1) = f N + 1 := if_neg (by omega)
  have step (i : ℕ) (hi : i < N+1) : F i ≤ F (i+1) ∧ F (i+1) ≤ F i+1 := by
    rw [eq i (by omega)]
    rcases Nat.eq_or_lt_of_le (show i ≤ N by omega) with e|l
    · rw [e,endF]; omega
    rw [eq _ l]; exact hs i l
  obtain ⟨g,hg⟩ := inverse_walk ((eq 0 (by omega)).trans h0) step
  rw [endF] at hg
  have mono (i j : ℕ) (h : i ≤ j) (hj : j ≤ N+1) :
      F i ≤ F j ∧ F j ≤ F i + (j-i) := by
    have b := slope_bound F step i (j-i) (by omega)
    rw [show i+(j-i)=j by omega] at b
    exact b
  have advance (j k : ℕ) (h : j ≤ k) (hk : k ≤ f N + 1) :
      g j + (k-j) ≤ g k := by
    obtain ⟨hj,ej,_⟩ := hg j (by omega)
    obtain ⟨hK,ek,_⟩ := hg k hk
    have l : g j ≤ g k := by
      by_contra! b
      have := (hg j (by omega)).2.2 (g k) b
      omega
    have := mono _ _ l hK
    omega
  refine ⟨g,?_,advance,?_⟩
  · intro j hj
    have := advance j (f N+1) hj le_rfl
    have := (hg (f N+1) le_rfl).1
    omega
  intro j i hj lo hi
  obtain ⟨h,_,p⟩ := hg (j+1) (by omega)
  have := p i hi
  have := mono _ _ lo (by omega)
  have := (hg j (by omega)).2.1
  rw [←eq i (by omega)]
  omega

/-- The three columns at abscissas j, j+x, j+2x give a square whenever
the endpoint sums pass upwards across twice the middle first visit. -/
theorem up {f g : ℕ → ℕ} {N x j : ℕ}
    (fin : ∀ j, j ≤ f N + 1 → g j ≤ N+1 ∧ g j + f N ≤ N+j)
    (adv : ∀ j k, j ≤ k → k ≤ f N + 1 → g j + (k-j) ≤ g k)
    (flat : ∀ j i, j ≤ f N → g j ≤ i → i < g (j+1) → f i = j)
    (hx : 0 < x) (room : j+2*x ≤ f N)
    (lo : g j + g (j+2*x) ≤ 2*g (j+x))
    (hi : 2*g (j+x+1) ≤ g (j+1) + g (j+2*x+1)) :
    found f N x := by
  have h1 := adv j (j+1) (by omega) (by omega)
  have h2 := adv (j+x) (j+x+1) (by omega) (by omega)
  have h3 := adv (j+2*x) (j+2*x+1) (by omega) (by omega)
  have h4 := adv (j+1) (j+x) (by omega) (by omega)
  have h5 := fin (j+2*x+1) (by omega)
  let a := max (g j) (2*g (j+x)+1-g (j+2*x+1))
  have ha : g j ≤ a ∧ a < g (j+1) := by unfold a; omega
  have hb : g (j+2*x) ≤ 2*g (j+x)-a ∧ 2*g (j+x)-a < g (j+2*x+1) := by unfold a; omega
  have fa := flat j a (by omega) ha.1 ha.2
  have fb := flat (j+2*x) (2*g (j+x)-a) (by omega) hb.1 hb.2
  have fc := flat (j+x) (g (j+x)) (by omega) le_rfl (by omega)
  refine ⟨a,g (j+x)-a,by omega,by omega,?_,?_⟩
  · rw [show a+(g (j+x)-a)=g (j+x) by omega]; omega
  · rw [show a+2*(g (j+x)-a)=2*g (j+x)-a by omega,
        show a+(g (j+x)-a)=g (j+x) by omega]; omega

/-- For any missing projected width x, every block of 2s+1 consecutive
x-steps forces at least s² copies of the other letter. -/
theorem missing {f : ℕ → ℕ} {N x s : ℕ} (h0 : f 0 = 0)
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (hx : 0 < x) (pos : 0 < s) (room : (2*s+1)*x ≤ f N+1)
    (no : ¬ found f N x) : f N + s*s ≤ N := by
  obtain ⟨g,fin,adv,flat⟩ := columns h0 hs
  have wide : 2*x ≤ f N := by
    have c := Nat.mul_le_mul_right x (show 3 ≤ 2*s+1 by omega)
    omega
  have neq (j : ℕ) (hj : j+2*x ≤ f N+1) :
      g j + g (j+2*x) ≠ 2*g (j+x) := by
    intro e
    apply no
    have diff := adv j (j+x) (by omega) (by omega)
    have last := fin (j+2*x) (by omega)
    by_cases fit : j+2*x ≤ f N
    · have first (v : ℕ) (hv : v ≤ f N) : f (g v) = v := by
        have := adv v (v+1) (by omega) (by omega)
        exact flat _ _ hv le_rfl (by omega)
      refine ⟨g j,g (j+x)-g j,by omega,by omega,?_,?_⟩
      · rw [show g j+(g (j+x)-g j)=g (j+x) by omega,first _ (by omega),first _ (by omega)]
      · rw [show g j+2*(g (j+x)-g j)=g (j+2*x) by omega,
            show g j+(g (j+x)-g j)=g (j+x) by omega,first _ fit,first _ (by omega)]
        omega
    have final (v : ℕ) (hv : 0 < v) (hv' : v ≤ f N+1) : f (g v - 1) = v-1 := by
      have := adv (v-1) v (by omega) hv'
      apply flat _ _ (by omega) (by omega)
      rw [show v-1+1=v by omega]
      omega
    have lower := adv 0 j (by omega) (by omega)
    refine ⟨g j-1,g (j+x)-g j,by omega,by omega,?_,?_⟩
    · rw [show g j-1+(g (j+x)-g j)=g (j+x)-1 by omega,
          final _ (by omega) (by omega),final _ (by omega) (by omega)]
      omega
    · rw [show g j-1+2*(g (j+x)-g j)=g (j+2*x)-1 by omega,
          show g j-1+(g (j+x)-g j)=g (j+x)-1 by omega,
          final _ (by omega) (by omega),final _ (by omega) (by omega)]
      omega
  have propagate (i j : ℕ) (ij : i ≤ j) (hj : j+2*x ≤ f N+1)
      (down : g i + g (i+2*x) ≤ 2*g (i+x)) :
      g j + g (j+2*x) < 2*g (j+x) := by
    induction j, ij using Nat.le_induction with
    | base => exact lt_of_le_of_ne down (neq i hj)
    | succ j ij ih =>
      by_contra! rising
      rw [show j+1+2*x=j+2*x+1 by omega,show j+1+x=j+x+1 by omega] at rising
      exact no (up fin adv flat hx (by omega) (ih (by omega)).le rising)
  have control (j : ℕ) (hj : j ≤ 2*s+1) : j*x ≤ f N+1 :=
    (Nat.mul_le_mul_right x hj).trans room
  have b (i : ℕ) (hi : i ≤ 2*s) : g (i*x)+x ≤ g ((i+1)*x) := by
    have t := control (i+1) (by omega)
    rw [Nat.succ_mul] at t ⊢
    have := adv (i*x) (i*x+x) (by omega) t
    omega
  have mass := cone_mass (fun j => g (j*x)) s x b
  have m : (2*s+1)*x+s*s ≤ g ((2*s+1)*x) := by
    apply mass
    intro i j ij hj l
    have fit := control (j+1+1) (by omega)
    simp only [Nat.succ_mul _ x] at fit l ⊢
    rw [show i*x+x+x=i*x+2*x by omega] at l
    rw [show j*x+x+x=j*x+2*x by omega]
    have := propagate (i*x) (j*x) (Nat.mul_le_mul_right _ ij) (by omega) (by omega)
    omega
  have := fin _ room
  omega

/-- Every sufficiently small count of a chosen letter occurs as a
half-count, without any balance or run restriction. -/
theorem half_count (w : Word) (a : Bool) {x : ℕ} (hx : 0 < x)
    (room : (2*(w.count (!a)).sqrt+3)*x ≤ w.count a + 1) :
    ∃ u ∈ abSq w, u.count a = 2*x := by
  have h : found (wt w a) w.length x := by
    by_contra no
    let s := (w.count (!a)).sqrt+1
    have l : wt w a w.length = w.count a := by simp [wt]
    have small : w.count (!a) < s*s := Nat.lt_succ_sqrt _
    have size : (2*s+1)*x ≤ wt w a w.length+1 := by
      rw [show 2*s+1=2*(w.count (!a)).sqrt+3 by unfold s; omega,l]
      exact room
    have := missing (show wt w a 0 = 0 by simp [wt]) (inc w a)
      hx (s:=s) (by unfold s; omega) size no
    have := total w a
    unfold s at *
    omega
  obtain ⟨i,d,hp,fit,e₁,e₂⟩ := h
  obtain ⟨u,hu,_,e⟩ := tally hp fit e₁ e₂
  exact ⟨u,hu,e⟩

/-- Add the pure types in any constant run of the opposite letter. -/
theorem projected (w : Word) (a : Bool) {r : ℕ} (hr : R (!a) r <:+: w) :
    r/2 + (w.count a + 1)/(2*(w.count (!a)).sqrt+3) ≤ numNonequiv w := by
  let m := (w.count a + 1)/(2*(w.count (!a)).sqrt+3)
  let D := (↑(Finset.Icc 1 (r/2+m)) : Set ℕ)
  let code (t : Multiset Bool) := if t.count a = 0 then t.card/2 else r/2+t.count a/2
  have surj : D ⊆ code '' types w := by
    intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    by_cases small : j ≤ r/2
    · refine ⟨↑(R (!a) (2*j)),replicate_square_mem (!a) hr lo (by omega),?_⟩
      unfold code
      simp [R]
    have size : (2*(w.count (!a)).sqrt+3)*(j-r/2) ≤ w.count a + 1 := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).mp (show j-r/2 ≤ m by omega)
    obtain ⟨u,hu,h⟩ := half_count w a (x:=j-r/2) (by omega) size
    refine ⟨↑u,⟨u,hu,rfl⟩,?_⟩
    unfold code
    rw [Multiset.coe_count,h,if_neg (by omega)]
    omega
  have le := (Set.ncard_le_ncard surj ((types_finite w).image _)).trans
    (Set.ncard_image_le (types_finite w))
  rw [show D.ncard=r/2+m by unfold D; rw [Set.ncard_coe_finset,Nat.card_Icc,Nat.add_sub_cancel]] at le
  exact le

theorem letter_bound (w : Word) (a : Bool) :
    (w.count a + 1)/(2*(w.count (!a)).sqrt+3) ≤ numNonequiv w := by
  simpa using projected w a (r:=0) ⟨[],w,by simp [R]⟩

/-- A distribution-free numerical bound on length in terms of T. -/
theorem length_bound (w : Word) :
    w.length < 8*(numNonequiv w+2)*(numNonequiv w+2) := by
  obtain ⟨a,maj⟩ : ∃ a : Bool, w.count (!a) ≤ w.count a := by
    rcases le_total (w.count true) (w.count false) with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  have len := total w a
  let q := numNonequiv w + 1
  let m := (w.count a).sqrt
  have bd := letter_bound w a
  by_contra! big
  have low : 2*q+2 ≤ m := by
    apply Nat.le_sqrt.mpr
    rw [show 2*q+2=2*(numNonequiv w+2) by unfold q; omega]
    rw [Nat.mul_assoc 2, Nat.mul_left_comm (numNonequiv w+2) 2]
    rw [Nat.mul_assoc 8] at big
    omega
  have down : (w.count (!a)).sqrt ≤ m := Nat.le_sqrt.mpr ((Nat.sqrt_le _).trans maj)
  have fit : q*(2*(w.count (!a)).sqrt+3) ≤ w.count a+1 := by
    have h := Nat.mul_le_mul_right q (show 2*(w.count (!a)).sqrt+3 ≤ 2*m+3 by omega)
    have h' := Nat.mul_le_mul_right m low
    have hm : m*m ≤ w.count a := Nat.sqrt_le _
    rw [Nat.add_mul (2*m) 3 q, Nat.mul_assoc 2 m q, Nat.mul_comm m q] at h
    rw [Nat.add_mul,Nat.mul_assoc] at h'
    rw [Nat.mul_comm]
    omega
  exact (Nat.not_succ_le_self _) ((Nat.le_div_iff_mul_le (by omega)).mpr fit |>.trans bd)

end Extremal.Projection
