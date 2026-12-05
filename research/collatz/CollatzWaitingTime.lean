import CollatzFirst150

namespace CollatzGuardedSwitch.CountCrossing
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- The first strict weighted crossing occurs at ordinary time t. -/
def firstAt (n : Int) (t : Nat) : Prop :=
  crossing n t ∧ ∀ i<t, ¬crossing n i

private theorem weights_shift (y k : Int) : weights (y+18*k)=weights y := by
  unfold weights
  have p : (y+18*k)%2=y%2 := by omega
  have h : (y+18*k)/2=y/2+9*k := by omega
  simp only [p,h,show (y/2+9*k)%9=y/2%9 by omega,show (y/2+9*k)%3=y/2%3 by omega]

private theorem even_mono (n : Int) {i t : Nat} (le : i≤t) : E i n≤E t n := by
  have tsum := halving_count t n
  have isum := halving_count i n
  have rest := halving_count (t-i) (F i n)
  have odd := odds_add i (t-i) n
  rw [show i+(t-i)=t by omega] at odd
  omega

/-- The next membership test is constant along this whole residue class. -/
theorem crossing_lift (n q : Int) (i t : Nat) (le : i≤t) :
    crossing (n+18*(2:Int)^(E t n)*q) i ↔ crossing n i := by
  let k := (2:Int)^(E t n-E i n)*q
  have sum : E i n+(E t n-E i n)=E t n := by have := even_mono n le; omega
  have den := Int.pow_add (2:Int) (E i n) (E t n-E i n)
  rw [sum] at den
  have same : n+18*(2:Int)^(E t n)*q = n+2*2^(E i n)*(9*k) := by
    rw [den]; dsimp [k]; grind only
  obtain ⟨ft,pt⟩ := shift i n (9*k)
  have et : E i (n+2*2^(E i n)*(9*k))=E i n := by
    have := halving_count i (n+2*2^(E i n)*(9*k))
    have := halving_count i n
    omega
  rw [same]
  unfold crossing
  rw [ft,pt,et,show 2*(3:Int)^(P i n)*(9*k)=18*(3^(P i n)*k) by grind only,weights_shift]

theorem first_lift (n q : Int) (t : Nat) (first : firstAt n t) :
    firstAt (n+18*(2:Int)^(E t n)*q) t :=
  ⟨(crossing_lift n q t t (by omega)).2 first.1,
   fun i lt h => first.2 i lt ((crossing_lift n q i t (by omega)).1 h)⟩

private theorem positive_orbit (i : Nat) (x : Int) (pos : 0<x) : 0<F i x := by
  induction i generalizing x with
  | zero => exact pos
  | succ i ih => exact ih _ (pos_step _ pos)

theorem witness_lift (n q : Int) (t : Nat) (np : 0<n) (qp : 0≤q)
    (witness : smaller n (F t n)) :
    let N := n+18*(2:Int)^(E t n)*q
    smaller N (F t N) := by
  dsimp only
  let a : Int := (weights (F t n)).1
  let b : Int := (weights (F t n)).2
  have base := (smaller_iff n (F t n) (positive_orbit _ _ np)).mp witness
  have slope := witness_implies_count n np t witness
  change a*F t n<b*n at base
  change a*(3:Int)^(P t n)<b*(2:Int)^(E t n) at slope
  have Npos : 0<n+18*(2:Int)^(E t n)*q := by
    have nonneg := Int.mul_nonneg (Int.pow_nonneg (by decide) : 0≤(2:Int)^(E t n)) qp
    grind only
  apply (smaller_iff _ _ (positive_orbit t _ Npos)).2
  have arg : n+18*(2:Int)^(E t n)*q=n+2*2^(E t n)*(9*q) := by grind only
  have ft := (shift t n (9*q)).1
  rw [←arg] at ft
  rw [ft,show 2*(3:Int)^(P t n)*(9*q)=18*(3^(P t n)*q) by grind only,weights_shift]
  change a*(F t n+18*((3:Int)^(P t n)*q))<b*(n+18*(2:Int)^(E t n)*q)
  have mul := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt slope) qp
  grind only

/-- In a replay, the final step must be the first crossing of the prefix. -/
private def finalOnly : Nat → Int → Nat → Nat → Bool
  | 0,y,u,v => decide ((weights y).1*u < (weights y).2*v)
  | j+1,y,u,v => decide ((weights y).2*v ≤ (weights y).1*u) &&
      (if y%2=0 then finalOnly j (step y) u (2*v) else finalOnly j (step y) (3*u) v)

private theorem replay_first (n : Int) (i k : Nat)
    (ok : finalOnly k (F i n) (3^(P i n)) (2^(E i n))=true) :
    crossing n (i+k) ∧ ∀ j, i≤j → j<i+k → ¬crossing n j := by
  induction k generalizing i with
  | zero =>
    unfold crossing
    exact ⟨of_decide_eq_true ok,by omega⟩
  | succ k ih =>
    simp only [finalOnly,Bool.and_eq_true,decide_eq_true_eq] at ok
    have early : ¬crossing n i := by unfold crossing; omega
    let y := F i n
    have f : F (i+1) n=step y := by rw [time_add]; rfl
    have p := odds_add i 1 n
    change P (i+1) n=P i n+P 1 y at p
    have h := halving_count i n
    have h' := halving_count (i+1) n
    have o : finalOnly k (F (i+1) n) (3^(P (i+1) n)) (2^(E (i+1) n))=true := by
      by_cases even : y%2=0
      · have pp : P (i+1) n=P i n := by simpa [P,even] using p
        have ee : E (i+1) n=E i n+1 := by omega
        rw [f,pp,ee,Nat.pow_succ,Nat.mul_comm _ 2]
        simpa only [←show F i n=y by rfl,if_pos (show F i n%2=0 from even)] using ok.2
      · have pp : P (i+1) n=P i n+1 := by simpa [P,even] using p
        have ee : E (i+1) n=E i n := by omega
        rw [f,pp,ee,Nat.pow_succ,Nat.mul_comm _ 3]
        simpa only [←show F i n=y by rfl,if_neg (show F i n%2≠0 from even)] using ok.2
    have suffix :=  ih (i+1) o
    rw [show i+(k+1)=i+1+k by omega]
    refine ⟨suffix.1,?_⟩
    intro j lo hi
    by_cases atStart : j=i
    · rwa [atStart]
    · exact suffix.2 j (by omega) hi

theorem first_667375 : firstAt 667375 284 := by
  have ok : finalOnly 284 667375 1 1=true := by decide +kernel
  obtain ⟨yes,ear⟩ := replay_first 667375 0 284 ok
  exact ⟨yes,fun i hi => ear i (by omega) hi⟩

/-- Every nonnegative lift has its first crossing and a genuine witness at 284. -/
theorem progression_284 (q : Int) (qp : 0≤q) :
    let N := 667375+18*(2:Int)^174*q
    firstAt N 284 ∧ smaller N (F 284 N) := by
  have e : E 284 667375=174 := by decide +kernel
  have p : P 284 667375≤150 := by decide +kernel
  have w := first_150 667375 284 (by decide) p first_667375.1 first_667375.2
  simpa only [e] using And.intro (first_lift 667375 q 284 first_667375)
    (witness_lift 667375 q 284 (by decide) qp w)

theorem first_63728127 : firstAt 63728127 612 := by
  have ok : finalOnly 612 63728127 1 1=true := by decide +kernel
  obtain ⟨yes,ear⟩ := replay_first 63728127 0 612 ok
  exact ⟨yes,fun i hi => ear i (by omega) hi⟩

theorem progression_612 (q : Int) (qp : 0≤q) :
    let N := 63728127+18*(2:Int)^375*q
    firstAt N 612 ∧ smaller N (F 612 N) := by
  have e : E 612 63728127=375 := by decide +kernel
  have y : F 612 63728127=99042178 := by decide +kernel
  have w : smaller 63728127 (F 612 63728127) := by
    rw [y,smaller_iff _ _ (by decide)]
    decide +kernel
  simpa only [e] using And.intro (first_lift 63728127 q 612 first_63728127)
    (witness_lift 63728127 q 612 (by decide) qp w)

theorem first_2788008987 : firstAt 2788008987 720 := by
  have ok : finalOnly 720 2788008987 1 1=true := by decide +kernel
  obtain ⟨yes,ear⟩ := replay_first 2788008987 0 720 ok
  exact ⟨yes,fun i hi => ear i (by omega) hi⟩

theorem progression_720 (q : Int) (qp : 0≤q) :
    let N := 2788008987+18*(2:Int)^441*q
    firstAt N 720 ∧ smaller N (F 720 N) := by
  have e : E 720 2788008987=441 := by decide +kernel
  have y : F 720 2788008987=6425340526 := by decide +kernel
  have w : smaller 2788008987 (F 720 2788008987) := by
    rw [y,smaller_iff _ _ (by decide)]
    decide +kernel
  simpa only [e] using And.intro (first_lift 2788008987 q 720 first_2788008987)
    (witness_lift 2788008987 q 720 (by decide) qp w)

#print axioms progression_720
#print axioms progression_612
#print axioms first_lift
#print axioms witness_lift
#print axioms progression_284
end CollatzGuardedSwitch.CountCrossing
