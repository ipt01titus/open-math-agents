import CollatzCountCrossing

namespace CollatzGuardedSwitch.CountCrossing
set_option maxHeartbeats 3000000

/-- Under a prefix ceiling B the additive terms accumulate at a definite rate. -/
theorem ceiling_budget (n B : Int) (t : Nat)
    (cap : ∀ i<t, F i n≤B) :
    (3*B+(P t n:Int))*((3:Int)^(P t n)*n) ≤ 3*B*((2:Int)^(E t n)*F t n) := by
  induction t with
  | zero => simp [P,E,F]
  | succ t ih =>
    have prev := ih (fun i hi => cap i (by omega))
    let y := F t n
    have low : y≤B := cap t (by omega)
    have hF : F (t+1) n=step y := by rw [time_add]; rfl
    have hP := odds_add t 1 n
    have counts := halving_count t n
    have next := halving_count (t+1) n
    by_cases par : y%2=0
    · have hp : P (t+1) n=P t n := by
        change P (t+1) n=P t n+P 1 y at hP
        simpa [P,par] using hP
      have he : E (t+1) n=E t n+1 := by omega
      have hY : 2*step y=y := by simp [step,par]; omega
      rw [hp,he,hF,Int.pow_succ]
      change _ ≤ 3*B*((2:Int)^(E t n)*y) at prev
      simpa only [Int.mul_assoc,hY] using prev
    · have hp : P (t+1) n=P t n+1 := by
        change P (t+1) n=P t n+P 1 y at hP
        simpa [P,par] using hP
      have he : E (t+1) n=E t n := by omega
      have high := Int.mul_le_mul_of_nonneg_left low
        (Int.pow_nonneg (by decide):0≤(2:Int)^(E t n))
      have sb := slope_bound t n
      change _≤(2:Int)^(E t n)*y at sb
      change _ ≤ 3*B*((2:Int)^(E t n)*y) at prev
      rw [hp,he,hF,Int.pow_succ,show step y=3*y+1 by simp [step,par]]
      simp only [Int.natCast_add,Int.cast_ofNat_Int]
      grind only

private theorem weights_le (y : Int) : (weights y).1≤(weights y).2 := by
  unfold weights; dsimp only; repeat' split
  all_goals decide

theorem no_crossing_growth (n B : Int) (np : 0<n) (bn : n≤B) (t : Nat)
    (cap : ∀ i<t, F i n≤B) (no : ¬crossing n t) :
    (t:Int)*n ≤ 9*B*(F t n-n) := by
  have pow : 2^(E t n) ≤ 3^(P t n) := by
    apply Nat.le_of_not_gt; intro lt
    apply no
    unfold crossing
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (weights_le _))
      (Nat.mul_lt_mul_of_pos_left lt (weights_positive _).2)
  have ep : E t n≤2*P t n := by
    have eq : 4^(P t n)=2^(2*P t n) := by rw [Nat.pow_mul]
    have h := Nat.le_trans pow (Nat.pow_le_pow_left (by decide : 3≤4) (P t n))
    rw [eq] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  have len := halving_count t n
  have ct : (t:Int)≤3*(P t n:Int) := by omega
  have ce := ceiling_budget n B t cap
  have pi : (2:Int)^(E t n) ≤ (3:Int)^(P t n) := by exact_mod_cast pow
  have pos : 0≤(3*B+(P t n:Int))*n := Int.mul_nonneg (by omega) (by omega)
  have m := Int.mul_le_mul_of_nonneg_right pi pos
  have q : (2:Int)^(E t n)*((3*B+(P t n:Int))*n) ≤
      (2:Int)^(E t n)*(3*B*F t n) := by grind only
  have red := Int.le_of_mul_le_mul_left q (Int.pow_pos (by decide))
  have c := Int.mul_le_mul_of_nonneg_right ct (Int.le_of_lt np)
  grind only

/-- By any time exceeding this bound there is a crossing at that very time
    or some state in the closed prefix exceeds B. Ordinary Collatz time. -/
theorem crossing_or_exceeds (n B : Int) (np : 0<n) (bn : n≤B) (t : Nat)
    (deadline : 9*B*(B-n)<(t:Int)*n) : crossing n t ∨ ∃ i≤t, B<F i n := by
  apply Classical.byContradiction
  intro none
  have cap (i : Nat) (hi : i≤t) : F i n≤B := by
    apply Int.le_of_not_gt; intro h; exact none (Or.inr ⟨i,hi,h⟩)
  have grow := no_crossing_growth n B np bn t (fun i hi => cap i (by omega))
    (fun h => none (Or.inl h))
  have lim := Int.mul_le_mul_of_nonneg_left (show F t n-n≤B-n by have := cap t (by omega); omega)
    (show 0≤9*B by omega)
  omega

#print axioms crossing_or_exceeds
end CollatzGuardedSwitch.CountCrossing
