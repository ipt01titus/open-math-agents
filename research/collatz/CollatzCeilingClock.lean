import CollatzCountCrossing

namespace CollatzGuardedSwitch.CountCrossing
set_option maxHeartbeats 3000000

/-- Each odd operation in a prefix below B improves the multiplicative
    correction by at least B/(B-1). This form uses only integer powers. -/
theorem ceiling_product (n B : Int) (bp : 1<B) (t : Nat)
    (cap : ∀ i≤t, F i n≤B) :
    B^(P t n)*(3:Int)^(P t n)*n ≤ (B-1)^(P t n)*2^(E t n)*F t n := by
  induction t with
  | zero => simp [P,E,F]
  | succ t ih =>
    have prev := ih (fun i hi => cap i (by omega))
    let y := F t n
    have fst : F (t+1) n=step y := by rw [time_add]; rfl
    have o := odds_add t 1 n
    change P (t+1) n=P t n+P 1 y at o
    have h := halving_count t n
    have h' := halving_count (t+1) n
    change _ ≤ (B-1)^(P t n)*2^(E t n)*y at prev
    by_cases par : y%2=0
    · have pp : P (t+1) n=P t n := by simpa [P,par] using o
      have ee : E (t+1) n=E t n+1 := by omega
      have hy : 2*step y=y := by simp [step,par]; omega
      rw [fst,pp,ee,Int.pow_succ]
      simpa only [Int.mul_assoc,hy] using prev
    · have pp : P (t+1) n=P t n+1 := by simpa [P,par] using o
      have ee : E (t+1) n=E t n := by omega
      have hy : step y=3*y+1 := by simp [step,par]
      have ymax := cap (t+1) (by omega)
      rw [fst,hy] at ymax
      have localStep : 3*B*y≤(B-1)*(3*y+1) := by grind only
      have m := Int.mul_le_mul_of_nonneg_left prev (by omega : 0≤3*B)
      have hpow : 0≤(B-1)^(P t n)*2^(E t n) :=
        Int.mul_nonneg (Int.pow_nonneg (by omega)) (Int.pow_nonneg (by decide))
      have inc := Int.mul_le_mul_of_nonneg_left localStep hpow
      rw [fst,hy,pp,ee,Int.pow_succ,Int.pow_succ,Int.pow_succ]
      grind only

private theorem powers_order (n : Int) (t : Nat) (no : ¬crossing n t) :
    2^(E t n) ≤ 3^(P t n) := by
  have row (y : Int) : (weights y).1≤(weights y).2 := by
    unfold weights; dsimp only; repeat' split
    all_goals decide
  apply Nat.le_of_not_gt; intro lt
  exact no (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (row _))
    (Nat.mul_lt_mul_of_pos_left lt (weights_positive _).2))

theorem absent_implies_budget (n B : Int) (bp : 1<B) (t : Nat)
    (cap : ∀ i≤t, F i n≤B) (no : ¬crossing n t) :
    B^(P t n)*n ≤ (B-1)^(P t n)*B := by
  have pr := ceiling_product n B bp t cap
  have decline : (2:Int)^(E t n)≤(3:Int)^(P t n) := by exact_mod_cast powers_order n t no
  have prm := Int.mul_le_mul_of_nonneg_right decline
    (Int.mul_nonneg (Int.pow_nonneg (by omega) : 0≤(B-1)^(P t n)) (by omega : 0≤B))
  have top := Int.mul_le_mul_of_nonneg_left (cap t (by omega))
    (Int.mul_nonneg (Int.pow_nonneg (by omega) : 0≤(B-1)^(P t n))
      (Int.pow_nonneg (by decide) : 0≤(2:Int)^(E t n)))
  have cmp : (3:Int)^(P t n)*(B^(P t n)*n)≤3^(P t n)*((B-1)^(P t n)*B) := by grind only
  exact Int.le_of_mul_le_mul_left cmp (Int.pow_pos (by decide))

private theorem extrapolate {n B : Int} (bp : 1<B) {q p : Nat} (le : q≤p)
    (strict : (B-1)^q*B<B^q*n) : (B-1)^p*B<B^p*n := by
  induction p with
  | zero =>
    have eq : q=0 := by omega
    subst q
    exact strict
  | succ p ih =>
    by_cases last : q=p+1
    · rwa [last] at strict
    have prev := ih (by omega)
    have m := Int.mul_lt_mul_of_pos_left prev (by omega : 0<B)
    have pos := Int.pow_nonneg (by omega : 0≤B-1) (m:=p)
    have low := Int.mul_nonneg pos (show 0≤B by omega)
    rw [Int.pow_succ,Int.pow_succ]
    grind only

/-- With the proposed ceiling B, choose any q>0 with n*B^q>B*(B-1)^q.
    Every time after (q-1)+floor(log2(3^(q-1))) crosses or exceeds the ceiling. -/
theorem deadline_from_ceiling (n B : Int) (bp : 1<B) (q t : Nat) (qp : 0<q)
    (size : (B-1)^q*B<B^q*n)
    (late : q-1+(3^(q-1)).log2<t) :
    crossing n t ∨ ∃ i≤t, B<F i n := by
  apply Classical.byContradiction
  intro neg
  have cap (i : Nat) (hi : i≤t) : F i n≤B := by
    apply Int.le_of_not_gt; intro h; exact neg (Or.inr ⟨i,hi,h⟩)
  have no : ¬crossing n t := fun h => neg (Or.inl h)
  have pow := powers_order n t no
  have ht := halving_count t n
  have enough : q≤P t n := by
    apply Nat.le_of_not_gt; intro short
    have p : P t n≤q-1 := by omega
    have pow' := Nat.le_trans pow (Nat.pow_le_pow_right (by decide : 0<3) p)
    have lg := (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<3)))).2 pow'
    omega
  have upper := absent_implies_budget n B bp t cap no
  have lower := extrapolate bp enough size
  omega

#print axioms deadline_from_ceiling
end CollatzGuardedSwitch.CountCrossing
