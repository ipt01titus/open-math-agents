import CollatzSwitchCertificate
namespace CollatzGuardedSwitch
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem cycle (t : Nat) (z : Int) (h : z=1 ∨ z=2 ∨ z=4) : F t z ≠ 44282 := by
  induction t generalizing z with
  | zero => change z ≠ 44282; omega
  | succ t ih =>
    apply ih (step z)
    rcases h with rfl | rfl | rfl <;> decide

theorem below_base (n : Nat) (hn : 0 < n) (hi : n < 24571) (t : Nat) :
    F t (n:Int) ≠ 44282 := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    by_cases small : n<3
    · exact cycle t n (by omega)
    · apply escape_sound 44282 n _ 172 n (by omega) (base_checked n (by omega) hi) t
      intro z pos lt j
      have cv : (z.toNat:Int)=z := by omega
      rw [← cv]
      exact ih z.toNat (by omega) (by omega) (by omega) j

theorem base_guard (z : Int) (t : Nat) (pos : 0 < z) (guard : z < 24574)
    (hit : F t z = 44282) : z=24571 ∧ t=25 := by
  have below : ∀ y : Int, 0<y → y<24571 → ∀ j, F j y ≠ 44282 := by
    intro y hp hl j
    have cv : (y.toNat:Int)=y := by omega
    rw [← cv]
    exact below_base _ (by omega) (by omega) j
  by_cases lt : z<24571
  · exact False.elim (below z pos lt t hit)
  by_cases gt : z>24571
  · have casesZ : z=24572 ∨ z=24573 := by omega
    have safe : escapes 44282 24571 20 z = true := by rcases casesZ with rfl | rfl <;> decide
    exact False.elim (escape_sound _ _ below 20 z pos safe t hit)
  have hz : z=24571 := by omega
  subst z
  refine ⟨rfl,?_⟩
  by_cases early : t<26
  · have tab : ∀ j : Fin 26, F j.val 24571 = 44282 → j.val=25 := by decide
    exact tab ⟨t,early⟩ hit
  · have split : 26+(t-26)=t := by omega
    rw [← split,time_add] at hit
    have endVal : F 26 24571 = 22141 := by decide
    rw [endVal] at hit
    exact False.elim (below 22141 (by decide) (by decide) _ hit)

theorem base_no_early_source (x : Int) (hx : 0<x) (lt : x<24571)
    (t i : Nat) (hi : i<26) : F t x ≠ F i 24571 := by
  intro hit
  have eq := congrArg (F (25-i)) hit
  have clock : i+(25-i)=25 := by omega
  rw [←time_add,←time_add,clock] at eq
  have root : F 25 24571=44282 := by decide
  rw [root] at eq
  have bad := (base_guard x _ hx (by omega) eq).1
  omega

/-- The exponent comparison allows arbitrary source time and every positive
    smaller start. Ordinary intermediate odd outputs are included. -/
theorem anchor_barrier (K : Nat) (m x : Int) (hm : 0 ≤ m) (_hx : 0<x)
    (lt : x < 24571+65536*(3:Int)^K*m) (t : Nat)
    (hit : F t x = 44282+2*(3:Int)^(K+10)*m) :
    K+10 < P t x := by
  apply Classical.byContradiction
  intro opposite
  have cap : P t x ≤ K+10 := by omega
  let a := (3:Int)^(P t x)
  let b := (2:Int)^(E t x)
  let v := 2*((3:Int)^(K+10-P t x))*m
  let g := 2*((3:Int)^K)*m
  let z := x-b*v
  have expEq : P t x+(K+10-P t x)=K+10 := by omega
  have prod : a*(3:Int)^(K+10-P t x)=(3:Int)^(K+10) := by
    unfold a; rw [←Int.pow_add,expEq]
  have pow10 : (3:Int)^10=59049 := by decide
  have av : a*v=59049*g := by
    unfold v g
    calc
      _ = 2*(a*(3:Int)^(K+10-P t x))*m := by grind only
      _ = _ := by rw [prod,Int.pow_add,pow10]; grind only
  have hv : 0≤v := by
    unfold v
    exact Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.pow_nonneg (by decide))) hm
  have apos : 0<a := Int.pow_pos (by decide)
  have bpos : 0<b := Int.pow_pos (by decide)
  have shiftH := shift t x (-((3:Int)^(K+10-P t x))*m)
  have arg : x+2*(2:Int)^(E t x)*(-((3:Int)^(K+10-P t x))*m) = z := by
    unfold z b v; grind only
  rw [arg] at shiftH
  have newhit : F t z=44282 := by
    rw [shiftH.1,hit]
    change 44282+2*(3:Int)^(K+10)*m+2*a*(-((3:Int)^(K+10-P t x))*m)=44282
    grind only
  have zpos : 0<z := by
    apply Classical.byContradiction
    intro h
    have neg := nonpos_iter _ (by omega : z≤0) t
    omega
  have slope := slope_bound t z
  have sameE : E t z = E t x := by
    have h₁ := halving_count t z
    have h₂ := halving_count t x
    omega
  rw [shiftH.2,sameE,newhit] at slope
  change a*z ≤ b*44282 at slope
  have zguard : z < 24574 := by
    apply Classical.byContradiction
    intro h
    have small := Int.mul_le_mul_of_nonneg_left (by omega : 24574≤z) (Int.le_of_lt apos)
    have ratio : 32768*a ≤ 59049*b := by omega
    have mul := Int.mul_le_mul_of_nonneg_right ratio hv
    have leftEq : 32768*a*v = 32768*(59049*g) := by rw [Int.mul_assoc,av]
    have rightEq : 59049*b*v = 59049*(b*v) := Int.mul_assoc _ _ _
    rw [leftEq,rightEq] at mul
    change x<24571+65536*(3:Int)^K*m at lt
    have inEq : x < 24571+32768*g := by unfold g; grind only
    have zz : 24574 ≤ x-b*v := by change 24574≤z; omega
    omega
  obtain ⟨base,clock⟩ := base_guard z t zpos zguard newhit
  have counts : P t x = 10 := by rw [←shiftH.2,base,clock]; decide
  have ec : E t x=15 := by have ee := halving_count t x; omega
  have diff : K+10-P t x=K := by omega
  have bb : b=32768 := by unfold b; rw [ec]; decide
  have vv : v=g := by unfold v g; rw [diff]
  change x-b*v=24571 at base
  rw [bb,vv] at base
  unfold g at base
  grind only

theorem lifted_prefix (q : Int) (hq : 0 ≤ q) :
    (∀ i : Fin 26, 24571+65536*q ≤ F i.val (24571+65536*q) ∧
        P i.val (24571+65536*q) = P i.val 24571) ∧
    F 25 (24571+65536*q) = 44282+118098*q ∧
    F 26 (24571+65536*q) = 22141+59049*q ∧
    22141+59049*q < 24571+65536*q := by
  have table : ∀ i : Fin 26, E i.val 24571 ≤ 15 ∧
      24571 ≤ F i.val 24571 ∧ 65536 ≤ 2*((3:Int)^(P i.val 24571))*2^(15-E i.val 24571) := by decide
  have liftAt (i : Fin 26) :
      F i.val (24571+65536*q) = F i.val 24571 +
        (2*((3:Int)^(P i.val 24571))*2^(15-E i.val 24571))*q ∧
      P i.val (24571+65536*q) = P i.val 24571 := by
    have le := (table i).1
    have add : E i.val 24571 + (15-E i.val 24571)=15 := by omega
    have den := Int.pow_add (2:Int) (E i.val 24571) (15-E i.val 24571)
    rw [add] at den
    have pow15 : (2:Int)^15=32768 := by decide
    rw [pow15] at den
    have sh := shift i.val 24571 ((2:Int)^(15-E i.val 24571)*q)
    have a : 2*(2:Int)^(E i.val 24571)*((2:Int)^(15-E i.val 24571)*q)=65536*q := by
      calc
        _ = 2*((2:Int)^(E i.val 24571)*(2:Int)^(15-E i.val 24571))*q := by grind only
        _ = _ := by rw [←den]; grind only
    rw [a] at sh
    exact ⟨by rw [sh.1]; grind only,sh.2⟩
  have last := (liftAt ⟨25,by decide⟩).1
  have l : F 25 24571=44282 := by decide
  have v : 2*(3:Int)^(P 25 24571)*2^(15-E 25 24571)=118098 := by decide
  change F 25 (24571+65536*q) = F 25 24571 + (2*(3:Int)^(P 25 24571)*2^(15-E 25 24571))*q at last
  rw [l,v] at last
  refine ⟨?_,last,?_,by omega⟩
  · intro i
    have lb := (table i).2
    have slope := Int.mul_le_mul_of_nonneg_right lb.2 hq
    have h := liftAt i
    exact ⟨by omega,h.2⟩
  · rw [show 26=25+1 by decide,time_add,last]
    change step (44282+118098*q)=22141+59049*q
    simp [step]; omega

theorem pre_descent_barrier (K : Nat) (m x : Int) (hm : 0 ≤ m) (hx : 0<x)
    (lt : x < 24571+65536*(3:Int)^K*m) (i t : Nat) (hi : i<26)
    (hit : F t x=F i (24571+65536*(3:Int)^K*m)) :
    K+P i (24571+65536*(3:Int)^K*m) < P t x := by
  let n := 24571+65536*(3:Int)^K*m
  let q := (3:Int)^K*m
  have qpos : 0≤q := Int.mul_nonneg (Int.pow_nonneg (by decide)) hm
  have factor : n=24571+65536*q := by unfold n q; grind only
  have pref := lifted_prefix q qpos
  have pc : P 25 n=10 := by
    rw [factor,(pref.1 ⟨25,by decide⟩).2]; decide
  have f25 : F 25 n=44282+2*(3:Int)^(K+10)*m := by
    rw [factor,pref.2.1,Int.pow_add]
    have h : (3:Int)^10=59049 := by decide
    rw [h]; unfold q; grind only
  change F t x=F i n at hit
  have endEq := congrArg (F (25-i)) hit
  have sum : i+(25-i)=25 := by omega
  rw [←time_add,←time_add,sum,f25] at endEq
  have result := anchor_barrier K m x hm hx lt (t+(25-i)) endEq
  have po := odds_add i (25-i) n
  rw [sum,pc] at po
  rw [odds_add,hit] at result
  change K+P i n<P t x
  omega

#print axioms base_no_early_source
#print axioms pre_descent_barrier
#print axioms lifted_prefix
end CollatzGuardedSwitch
