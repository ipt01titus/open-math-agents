import A268084Projection

/-!
# A268084. Sharp lower bounds with a narrow length in each pair

Write k = floor(n/4). For a 2-balanced word, assume that for each
d in [1,k], at one of the lengths d and 2k+1-d all factor weights
differ by at most one. Then the two lower bounds in the OEIS
conjecture hold for this word. See Extremal.Threshold.pair_lower.

A threshold at any missing width gives alternating comparisons.
A missing narrow width also supplies a periodic extension. In that
extension one can complete the final comparison by a parity count.
Tracking a switch around its orbit now contradicts the odd weight
of a full period if both members of a pair are missing.
-/

/-!
# A missing half-length in a 2-balanced binary word cuts at a threshold

The counts in consecutive blocks of length d each lie in an interval
[k,k+2]. If the two counts are always unequal, no adjacent pair from
{k,k+1} can coexist with an adjacent pair from {k+1,k+2}. Passing
between those pairs would require incompatible counts in blocks of
length d+1 or d-1. The proof propagates two invariants along the word.
-/

namespace Extremal.Threshold

def balanced (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i j t, i+t ≤ n → j+t ≤ n → f (i+t)+f j ≤ f (j+t)+f i+2

/-- After seeing a low pair, a pair of the extreme counts keeps
track of a low weight at length d+1 or d-1. -/
def low (k p s a b : ℕ) : Prop :=
  a+b ≤ 2*k+1 ∨ (a=k ∧ b=k+2 ∧ p≤k) ∨ (a=k+2 ∧ b=k ∧ s+1≤k)

/-- The analogous invariant after seeing a high pair. -/
def high (k p s a b : ℕ) : Prop :=
  2*k+3 ≤ a+b ∨ (a=k ∧ b=k+2 ∧ k ≤ s) ∨ (a=k+2 ∧ b=k ∧ k < p)

/-- Here a,b are the two adjacent weights, c,d the new ones after
shifting the starting point by one position. The bits x,y,z are the
three letters immediately after the three original cut positions. -/
theorem transition {k p s a b c d x y z : ℕ}
    (ha : k ≤ a ∧ a ≤ k+2) (hb : k ≤ b ∧ b ≤ k+2)
    (hc : k ≤ c ∧ c ≤ k+2) (hd : k ≤ d ∧ d ≤ k+2)
    (cd : c ≠ d)
    (bits : x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1)
    (eq : a+y=c+x ∧ b+z=d+y)
    (plus : p ≤ a+y ∧ a+y ≤ p+2 ∧ p ≤ b+z ∧ b+z ≤ p+2)
    (sub : s+x ≤ a ∧ a ≤ s+x+2 ∧ s+y ≤ b ∧ b ≤ s+y+2) :
    (low k p s a b → low k p s c d) ∧
    (high k p s a b → high k p s c d) := by
  unfold low high
  constructor
  · rintro (h|h|h) <;> omega
  · rintro (h|h|h) <;> omega

theorem band {f : ℕ → ℕ} {n : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (bal : balanced f n) (t : ℕ) (ht : t ≤ n) :
    ∃ k, ∀ i, i+t ≤ n → f i+k ≤ f (i+t) ∧ f (i+t) ≤ f i+k+2 := by
  let S := Finset.range (n-t+1)
  have ne : S.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image (fun i => f (i+t)-f i) ne
  have hjn : j+t ≤ n := by have := Finset.mem_range.mp hj; omega
  refine ⟨f (j+t)-f j,?_⟩
  intro i hi
  have := hmin i (Finset.mem_range.mpr (by omega))
  have := bal i j t hi hjn
  have := slope_bound f inc i t hi
  omega

/-- No low and high pairs can coexist, since the invariant at the
earlier one would still hold at the later one. -/
theorem separate {A : ℕ → ℕ} {k p s d N : ℕ}
    (step : ∀ i, i < N →
      (low k p s (A i) (A (i+d)) → low k p s (A (i+1)) (A (i+1+d))) ∧
      (high k p s (A i) (A (i+d)) → high k p s (A (i+1)) (A (i+1+d)))) :
    (∀ i, i ≤ N → A i+A (i+d) ≤ 2*k+2) ∨
    (∀ i, i ≤ N → 2*k+2 ≤ A i+A (i+d)) := by
  have follow (i j : ℕ) (ij : i ≤ j) (hj : j ≤ N) :
      (low k p s (A i) (A (i+d)) → low k p s (A j) (A (j+d))) ∧
      (high k p s (A i) (A (i+d)) → high k p s (A j) (A (j+d))) := by
    induction j, ij using Nat.le_induction with
    | base => exact ⟨id,id⟩
    | succ j _ ih =>
      have h := step j hj
      have t := ih (by omega)
      exact ⟨fun e => h.1 (t.1 e),fun e => h.2 (t.2 e)⟩
  by_contra! both
  obtain ⟨⟨i,hi,large⟩,j,hj,small⟩ := both
  rcases le_total i j with l|l
  · have := (follow i j l hj).2 (.inl (by omega))
    unfold high at this
    omega
  · have := (follow j i l hi).1 (.inl (by omega))
    unfold low at this
    omega

/-- The half-length d is missing exactly when all relevant adjacent
weights differ. In a 2-balanced walk there is then one threshold which
separates both weights for every starting point. -/
theorem threshold {f : ℕ → ℕ} {n d : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (bal : balanced f n)
    (miss : ∀ i, i+2*d ≤ n → f i + f (i+2*d) ≠ 2*f (i+d)) :
    ∃ k, ∀ i, i+2*d ≤ n →
      (f (i+d) ≤ f i+k ↔ f (i+d)+k < f (i+2*d)) := by
  by_cases fits : 2*d ≤ n
  · have hd : 0 < d := by
      by_contra! zero
      obtain rfl : d = 0 := by omega
      exact miss 0 (by omega) (by simp [two_mul])
    obtain ⟨k,hk⟩ := band inc bal d (by omega)
    obtain ⟨p,hp⟩ := band inc bal (d+1) (by omega)
    obtain ⟨s,hs⟩ := band inc bal (d-1) (by omega)
    let A (i : ℕ) := f (i+d)-f i
    have value (i : ℕ) (h : i+d ≤ n) : f (i+d) = f i+A i := by
      have := hk i h
      unfold A
      omega
    have rangeA (i : ℕ) (h : i+d ≤ n) : k ≤ A i ∧ A i ≤ k+2 := by
      have := value i h
      have := hk i h
      omega
    have pair (i : ℕ) (h : i+2*d ≤ n) : f (i+2*d) = f (i+d)+A (i+d) := by
      rw [←show i+d+d=i+2*d by omega]
      exact value _ (by omega)
    have different (i : ℕ) (h : i+2*d ≤ n) : A i ≠ A (i+d) := by
      have := miss i h
      have := pair i h
      have := value i (by omega)
      omega
    have step (i : ℕ) (hi : i < n-2*d) :
        (low k p s (A i) (A (i+d)) → low k p s (A (i+1)) (A (i+1+d))) ∧
        (high k p s (A i) (A (i+d)) → high k p s (A (i+1)) (A (i+1+d))) := by
      let bit (i : ℕ) := f (i+1)-f i
      have letter (j : ℕ) (hj : j < n) :
          f (j+1) = f j + bit j ∧ bit j ≤ 1 := by
        have := inc j hj
        unfold bit
        omega
      have facts (j : ℕ) (hj : j+d < n) :
          bit j ≤ 1 ∧ bit (j+d) ≤ 1 ∧ A j + bit (j+d) = A (j+1)+bit j ∧
          p ≤ A j + bit (j+d) ∧ A j + bit (j+d) ≤ p+2 ∧
          s+bit j ≤ A j ∧ A j ≤ s+bit j+2 := by
        have := letter j (by omega)
        have := letter (j+d) hj
        have := value j (by omega)
        have a := value (j+1) (by omega)
        have b := hp j (by omega)
        have c := hs (j+1) (by omega)
        rw [show j+1+d=j+d+1 by omega] at a
        rw [show j+(d+1)=j+d+1 by omega] at b
        rw [show j+1+(d-1)=j+d by omega] at c
        omega
      have x := facts i (by omega)
      have y := facts (i+d) (by omega)
      rw [show i+d+1=i+1+d by omega] at y
      exact transition (x:=bit i) (y:=bit (i+d)) (z:=bit (i+d+d))
        (rangeA i (by omega)) (rangeA (i+d) (by omega)) (rangeA (i+1) (by omega))
        (rangeA (i+1+d) (by omega)) (different (i+1) (by omega))
        (by omega) (by omega) (by omega) (by omega)
    rcases separate step with lower|upper
    · refine ⟨k,?_⟩
      intro i hi
      have := rangeA i (by omega)
      have := rangeA (i+d) (by omega)
      have := different i hi
      have := pair i hi
      have := value i (by omega)
      have := lower i (by omega)
      omega
    · refine ⟨k+1,?_⟩
      intro i hi
      have := rangeA i (by omega)
      have := rangeA (i+d) (by omega)
      have := different i hi
      have := pair i hi
      have := value i (by omega)
      have := upper i (by omega)
      omega
  · exact ⟨0,fun i hi => by omega⟩

end Extremal.Threshold

/-!
# Periodic extension for two missing half-lengths

When all weights of d-blocks lie in a pair of consecutive integers,
a missing d forces all 2d-block weights to be the same odd integer.
Extend the original walk to an infinite one with this translation rule.
-/

namespace Extremal.Threshold

theorem extend_walk {f : ℕ → ℕ} {n t w : ℕ} (pos : 0 < t) (fit : t ≤ n)
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (constant : ∀ i, i+t ≤ n → f (i+t) = f i + w) :
    ∃ F : ℕ → ℕ, (∀ i, F i ≤ F (i+1) ∧ F (i+1) ≤ F i+1) ∧
      (∀ i, F (i+t) = F i + w) ∧ (∀ i, i ≤ n → F i = f i) := by
  let F (i : ℕ) := f (i % t) + (i / t) * w
  have period (i : ℕ) : F (i+t) = F i + w := by
    unfold F
    rw [Nat.add_mod_right, Nat.add_div_right _ pos, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have agree (i : ℕ) (hi : i ≤ n) : F i = f i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases lt : i < t
      · simp [F, Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt]
      · have eq : i-t+t = i := by omega
        have h := ih (i-t) (by omega) (by omega)
        rw [←eq, period, h, constant _ (by omega)]
  refine ⟨F,?_,period,agree⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases lt : i < t
    · rw [agree i (by omega), agree (i+1) (by omega)]
      exact inc _ (by omega)
    · have h := ih (i-t) (by omega)
      have a := period (i-t)
      have b := period (i-t+1)
      rw [show i-t+t = i by omega] at a
      rw [show i-t+1+t = i+1 by omega] at b
      omega

theorem period_model {f : ℕ → ℕ} {n d e : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (bal : balanced f n) (pd : 0 < d) (pe : 0 < e) (span : 2*d+2*e ≤ n+2)
    (small : ∀ i j, i+d ≤ n → j+d ≤ n → f (i+d)+f j ≤ f (j+d)+f i+1)
    (md : ∀ i, i+2*d ≤ n → f i + f (i+2*d) ≠ 2*f (i+d))
    (me : ∀ i, i+2*e ≤ n → f i + f (i+2*e) ≠ 2*f (i+e)) :
    ∃ (F : ℕ → ℕ) (p b : ℕ),
      (∀ i, F i ≤ F (i+1) ∧ F (i+1) ≤ F i+1) ∧
      (∀ i, F (i+2*d) = F i + (2*p+1)) ∧
      (∀ i, i+2 ≤ 2*d → (F (i+e) ≤ F i+b ↔ F (i+e)+b < F (i+2*e))) := by
  obtain ⟨p,hp⟩ := threshold inc bal md
  have constant (i : ℕ) (hi : i+2*d ≤ n) : f (i+2*d) = f i + (2*p+1) := by
    have a := small i (i+d) (by omega) (by omega)
    have b := small (i+d) i (by omega) (by omega)
    rw [show i+d+d=i+2*d by omega] at a b
    have := hp i hi
    omega
  obtain ⟨F,step,period,agree⟩ := extend_walk (by omega) (by omega) inc constant
  obtain ⟨b,hb⟩ := threshold inc bal me
  refine ⟨F,p,b,step,period,?_⟩
  intro i hi
  rw [agree (i+e) (by omega), agree i (by omega), agree (i+2*e) (by omega)]
  exact hb _ (by omega)

end Extremal.Threshold

/-!
# A268084. Completing a periodic alternation

In one full period the number of true bits plus the number in its
translate is even. If all but one corresponding pair contribute one,
then that last pair must also contribute one. Iterating this flip d
times determines the parity of e and gives a half-period.
-/

namespace Extremal.Threshold

private def bitSum (v : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => bitSum v x n + v (x+n)

private theorem slide (v : ℕ → ℕ) (x n : ℕ) :
    bitSum v x n + v (x+n) = v x + bitSum v (x+1) n := by
  induction n with
  | zero => simp [bitSum]
  | succ n ih =>
    rw [bitSum, bitSum, show x+(n+1)=x+1+n by omega]
    omega

private theorem extend_flip {t : ℕ → Prop} {d e : ℕ}
    (pd : 0 < d) (per : ∀ i, t (i+2*d) ↔ t i)
    (flip : ∀ i, i+2 ≤ 2*d → (t i ↔ ¬ t (i+e))) :
    ∀ i, t i ↔ ¬ t (i+e) := by
  classical
  let v := fun i => if t i then 1 else 0
  have bit (i : ℕ) : (t i ↔ ¬ t (i+e)) ↔ v i + v (i+e) = 1 := by
    by_cases a : t i <;> by_cases b : t (i+e) <;> simp [v,a,b]
  have back (x : ℕ) : bitSum v x (2*d) = bitSum v 0 (2*d) := by
    induction x with
    | zero => rfl
    | succ x ih =>
      have step := slide v x (2*d)
      have h : v (x+2*d) = v x := by simp [v,per x]
      omega
  have test (n : ℕ) (hn : n < 2*d) : bitSum v 0 n + bitSum v e n = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have := ih (by omega)
      have := (bit n).mp (flip n (by omega))
      rw [bitSum, bitSum, Nat.zero_add, Nat.add_comm e n]
      omega
  have last : t (2*d-1) ↔ ¬ t (2*d-1+e) := by
    apply (bit _).mpr
    have h := back e
    rw [show 2*d=2*d-1+1 by omega, bitSum, bitSum, Nat.zero_add,
      Nat.add_comm e (2*d-1)] at h
    have := test (2*d-1) (by omega)
    have lo : v (2*d-1) ≤ 1 := by unfold v; split <;> decide
    have hi : v (2*d-1+e) ≤ 1 := by unfold v; split <;> decide
    omega
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i+2 ≤ 2*d
    · exact flip i small
    by_cases eq : i=2*d-1
    · exact eq.symm ▸ last
    have a := per (i-2*d)
    have b := per (i-2*d+e)
    rw [show i-2*d+2*d=i by omega] at a
    rw [show i-2*d+e+2*d=i+e by omega] at b
    rw [a,b]
    exact ih (i-2*d) (by omega)

theorem cycle {t : ℕ → Prop} {d e : ℕ} (pd : 0<d) (_pe : 0<e) (odd : (d+e)%2=1)
    (per : ∀ i, t (i+2*d) ↔ t i)
    (flip : ∀ i, i+2≤2*d → (t i ↔ ¬ t (i+e))) :
    (∀ i, t i ↔ ¬ t (i+e)) ∧ (∀ i, t (i+d) ↔ t i) ∧ e%2=1 := by
  -- Positivity of e follows from the first flip as well.
  have full := extend_flip pd per flip
  have rep (i k : ℕ) : t (i+2*d*k) ↔ t i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ←Nat.add_assoc, per]
      exact ih
  have alt (i k : ℕ) : t (i+k*e) ↔ if k%2=0 then t i else ¬ t i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have u : t (i+k*e+e) ↔ ¬ t (i+k*e) := by
        have := full (i+k*e)
        tauto
      rw [Nat.succ_mul, ←Nat.add_assoc, u, ih]
      split <;> split <;> first | omega | tauto
  have prod : d*e = d*(e%2)+2*d*(e/2) := by
    calc
      d*e = d*(e%2 + 2*(e/2)) := congrArg (d*·) (Nat.mod_add_div e 2).symm
      _ = _ := by rw [Nat.mul_add, ←Nat.mul_assoc d 2, Nat.mul_comm d 2]
  have cmp (i : ℕ) : t (i+d*(e%2)) ↔ if d%2=0 then t i else ¬ t i := by
    have h := alt i d
    rwa [prod, ←Nat.add_assoc, rep] at h
  have he : e%2=1 := by
    by_contra bad
    have h := cmp 0
    rw [show e%2=0 by omega, Nat.mul_zero, Nat.add_zero, if_neg (by omega)] at h
    tauto
  refine ⟨full,?_,he⟩
  intro i
  have h := cmp i
  rwa [he, Nat.mul_one, if_pos (by omega)] at h

end Extremal.Threshold

namespace Extremal.Threshold

/-- A change in the threshold bit pins down the exact weight at that position. -/
theorem exact_switch {F : ℕ → ℕ} {b e i : ℕ}
    (inc : ∀ i, F i ≤ F (i+1) ∧ F (i+1) ≤ F i+1)
    (sw : ¬ (F (i+e) ≤ F i+b ↔ F (i+1+e) ≤ F (i+1)+b)) :
    (F (i+e) ≤ F i+b → F (i+e) = F i+b) ∧
    (¬ F (i+e) ≤ F i+b → F (i+e) = F i+b+1) := by
  have := inc i
  have z := inc (i+e)
  rw [show i+e+1=i+1+e by omega] at z
  omega

/-- On the orbit of a switching position under addition by e, the
d-block weight is constant. But that orbit reaches the opposite half
of the period, and the weight of the full period is odd. -/
theorem switch_obstruction {F : ℕ → ℕ} {p b d e : ℕ}
    (inc : ∀ i, F i ≤ F (i+1) ∧ F (i+1) ≤ F i+1)
    (period : ∀ i, F (i+2*d) = F i + (2*p+1))
    (flip : ∀ i, F (i+e) ≤ F i+b ↔ ¬ F (i+e+e) ≤ F (i+e)+b)
    (same : ∀ i, F (i+d+e) ≤ F (i+d)+b ↔ F (i+e) ≤ F i+b)
    (odd : e%2=1) : False := by
  let t := fun i => F (i+e) ≤ F i+b
  have opposite (i : ℕ) : t i ↔ ¬ t (i+e) := flip i
  have agree (i : ℕ) : t (i+d) ↔ t i := same i
  have change : ∃ i, ¬ (t i ↔ t (i+1)) := by
    by_contra! h
    have c (j : ℕ) : t 0 ↔ t j := by
      induction j with
      | zero => exact Iff.rfl
      | succ j ih => exact ih.trans (h j)
    have z : t 0 ↔ ¬ t e := by simpa only [Nat.zero_add] using opposite 0
    exact iff_not_self ((c e).symm.trans z)
  obtain ⟨i,s⟩ := change
  have advance (j : ℕ) (h : ¬ (t j ↔ t (j+1))) :
      ¬ (t (j+e) ↔ t (j+e+1)) := by
    rw [show j+e+1=j+1+e by omega]
    exact fun q => h ((opposite j).trans ((not_congr q).trans (opposite (j+1)).symm))
  have fixed (j : ℕ) (h : ¬ (t j ↔ t (j+1))) :
      F (j+e+d)+F j = F (j+d)+F (j+e) := by
    have other : ¬ (t (j+d) ↔ t (j+d+1)) := by
      rw [show j+d+1=j+1+d by omega,agree,agree]
      exact h
    have a := exact_switch inc h
    have z := exact_switch inc other
    have u := same j
    rw [show j+e+d=j+d+e by omega]
    omega
  have orbit (m : ℕ) : (¬ (t (i+m*e) ↔ t (i+m*e+1))) ∧
      F (i+m*e+d)+F i = F (i+d)+F (i+m*e) := by
    induction m with
    | zero => simpa using s
    | succ m ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      have := fixed _ ih.1
      exact ⟨advance _ ih.1,by omega⟩
  have unroll (x r : ℕ) : F (x+r*(2*d)) = F x+r*(2*p+1) := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.succ_mul r,Nat.succ_mul r,← Nat.add_assoc,period,ih,Nat.add_assoc]
  have mul : d*e = d+(e/2)*(2*d) := by
    calc
      d*e = d*(1+e/2*2) := congrArg (d*·) (by omega)
      _ = d+(e/2)*(2*d) := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d, Nat.mul_assoc]
  have z := (orbit d).2
  rw [mul,← Nat.add_assoc,show i+d+e/2*(2*d)+d=i+2*d+e/2*(2*d) by omega,
    unroll,unroll,period] at z
  omega

end Extremal.Threshold

namespace Extremal.Threshold

/-- Fold each half-length about the midpoint of [1,2k]. A type
with either member of a complementary pair represents that pair. -/
theorem pair_count {f : ℕ → ℕ} {n k : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (h : ∀ d e, 0<d → d ≤ k → d+e = 2*k+1 →
      (∃ z ∈ steps f n, z.1 = d) ∨ (∃ z ∈ steps f n, z.1 = e)) :
    k ≤ (steps f n).ncard := by
  let code := fun z : ℕ × ℕ => min z.1 (2*k+1-z.1)
  have fin : (steps f n).Finite := finite_steps inc _ (fun _ _ => Iff.rfl)
  have sub : (↑(Finset.Icc 1 k) : Set ℕ) ⊆ code '' steps f n := by
    intro d hd
    obtain ⟨pos,le⟩ := Finset.mem_Icc.mp hd
    rcases h d (2*k+1-d) pos le (by omega) with ⟨z,hz,eq⟩|⟨z,hz,eq⟩
    · exact ⟨z,hz,by unfold code; omega⟩
    · exact ⟨z,hz,by unfold code; omega⟩
  have count := (Set.ncard_le_ncard sub (fin.image code)).trans (Set.ncard_image_le fin)
  rw [Set.ncard_coe_finset,Nat.card_Icc] at count
  omega

end Extremal.Threshold

namespace Extremal.Threshold
open OMA.S_oeis_a268084 AbelianSquareObstruction

/-- The weights of all h-blocks differ by at most one. -/
def narrow (f : ℕ → ℕ) (n h : ℕ) : Prop :=
  ∀ i j, i+h ≤ n → j+h ≤ n → f (i+h)+f j ≤ f (j+h)+f i+1

/-- If d has weight range at most one, it cannot be missing together
with a complementary e, regardless of which length is larger. -/
theorem incompatible {f : ℕ → ℕ} {n d e : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (bal : balanced f n) (pd : 0 < d) (pe : 0 < e) (span : 2*d+2*e ≤ n+2)
    (odd : (d+e)%2=1) (small : narrow f n d)
    (md : ∀ i, i+2*d ≤ n → f i + f (i+2*d) ≠ 2*f (i+d))
    (me : ∀ i, i+2*e ≤ n → f i + f (i+2*e) ≠ 2*f (i+e)) : False := by
  obtain ⟨F,p,b,h,per,fl⟩ := period_model inc bal pd pe span small md me
  let t := fun i => F (i+e) ≤ F i+b
  have rep (i : ℕ) : t (i+2*d) ↔ t i := by
    unfold t
    rw [show i+2*d+e=i+e+2*d by omega,per,per]
    omega
  have bit (i : ℕ) (hi : i+2 ≤ 2*d) : t i ↔ ¬ t (i+e) := by
    unfold t
    rw [show i+e+e=i+2*e by omega,fl i hi]
    omega
  obtain ⟨all,same,eo⟩ := cycle pd pe odd rep bit
  exact switch_obstruction h per all same eo

theorem missing_of_omitted {f : ℕ → ℕ} {n d : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1) (pd : 0 < d)
    (h : ¬ ∃ z ∈ steps f n, z.1 = d) :
    ∀ i, i+2*d ≤ n → f i + f (i+2*d) ≠ 2*f (i+d) := by
  intro i hi eq
  have := slope_bound f inc i d (by omega)
  apply h
  exact ⟨(d,f (i+d)-f i),⟨pd,i,hi,by dsimp only; omega,by dsimp only; omega⟩,rfl⟩

/-- Sharp lower bound for a 2-balanced word with a narrow member in
each complementary pair of lengths. This allows either member to be
the narrow one independently in every pair. -/
theorem pair_lower (w : Word) (a : Bool)
    (bal : balanced (wt w a) w.length)
    (pairs : ∀ d e, 0 < d → d ≤ w.length/4 → d+e = 2*(w.length/4)+1 →
      narrow (wt w a) w.length d ∨ narrow (wt w a) w.length e) :
    w.length/4 ≤ numNonequiv w ∧ w.length/4 ≤ numDistinct w := by
  suffices low : w.length/4 ≤ numNonequiv w from
    ⟨low,low.trans (Set.ncard_image_le (squareSet_finite w))⟩
  refine le_trans (pair_count (inc w a) ?_) (steps_le w a)
  intro d e pd bd eq
  by_contra fail
  have md := missing_of_omitted (inc w a) pd (fun h => fail (.inl h))
  have me := missing_of_omitted (inc w a) (show 0 < e by omega) (fun h => fail (.inr h))
  rcases pairs d e pd bd eq with s|s
  · exact incompatible (inc w a) bal pd (by omega) (by omega) (by omega) s md me
  · exact incompatible (inc w a) bal (by omega) pd (by omega) (by omega) s me md

end Extremal.Threshold
