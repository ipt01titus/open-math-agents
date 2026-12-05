import CollatzCountCrossing

namespace CollatzGuardedSwitch.CountCrossing
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Multiplier with the additive one omitted, in ordinary time. -/
def scale : Nat → Int → Rat
  | 0, _ => 1
  | t+1, x => (if x%2=0 then (1/2:Rat) else 3)*scale t (step x)

theorem scale_pos (t : Nat) (x : Int) : 0<scale t x := by
  induction t generalizing x with
  | zero => change (0:Rat)<1; decide
  | succ t ih =>
    unfold scale; apply Rat.mul_pos _ (ih _)
    split <;> decide +kernel

theorem scale_add (i j : Nat) (x : Int) : scale (i+j) x=scale i x*scale j (F i x) := by
  induction i generalizing x with
  | zero => simp [scale,F]
  | succ i ih => simp only [Nat.succ_add,scale,F,ih,Rat.mul_assoc]

theorem scale_counts (t : Nat) (x : Int) :
    scale t x*(2:Rat)^(E t x)=(3:Rat)^(P t x) := by
  induction t generalizing x with
  | zero => simp [scale,P,E]
  | succ t ih =>
    have h := ih (step x)
    by_cases par : x%2=0
    · simp [scale,E,P,par,Rat.pow_succ]
      grind only
    · simp [scale,E,P,par,Rat.pow_succ]
      grind only

/-- A strictly smaller multiplicative coordinate at a common future state. -/
def precedes (x n : Int) : Prop :=
  ∃ i j : Nat, F i n=F j x ∧ scale i n<scale j x

theorem precedes_trans {x n z : Int} (a : precedes x n) (b : precedes z x) :
    precedes z n := by
  obtain ⟨i,j,h,lt⟩ := a
  obtain ⟨k,l,g,gt⟩ := b
  refine ⟨i+k,l+j,?_,?_⟩
  · calc
      _ = F (j+k) x := by rw [time_add,time_add,h]
      _ = F (k+j) x := by rw [Nat.add_comm j k]
      _ = _ := by rw [time_add,time_add,g]
  · calc
      _ < scale (j+k) x := by
        rw [scale_add,scale_add,h]
        exact Rat.mul_lt_mul_of_pos_right lt (scale_pos _ _)
      _ = scale (k+j) x := by rw [Nat.add_comm j k]
      _ < _ := by
        rw [scale_add,scale_add,g]
        exact Rat.mul_lt_mul_of_pos_right gt (scale_pos _ _)

private theorem row_source (y : Int) (hp : 0<y) :
    ∃ x : Int, 0<x ∧ ∃ j : Nat, F j x=y ∧ 2^(E j x)=(weights y).1 ∧
        3^(P j x)=(weights y).2 := by
  by_cases even : y%2=0
  · let d := y/2
    have eq : y=2*d := by dsimp [d]; omega
    unfold weights; rw [if_pos even]
    change ∃ x : Int, 0<x ∧ ∃ j : Nat, F j x=y ∧ 2^(E j x)=
        (if d%9=8 then (2,9) else if d%9=4 then (4,9) else if d%3=2 then (1,3)
          else if d%3=1 then (2,3) else (1,1)).1 ∧ _
    by_cases r8 : d%9=8
    · refine ⟨(4*d-5)/9,by omega,3,?_⟩
      simp only [F,P,E,step]; dsimp [d] at *; grind
    by_cases r4 : d%9=4
    · refine ⟨(8*d-5)/9,by omega,4,?_⟩
      simp only [F,P,E,step]; dsimp [d] at *; grind
    by_cases r2 : d%3=2
    · refine ⟨(2*d-1)/3,by omega,1,?_⟩
      simp only [F,P,E,step]; dsimp [d] at *; grind
    by_cases r1 : d%3=1
    · refine ⟨(4*d-1)/3,by omega,2,?_⟩
      simp only [F,P,E,step]; dsimp [d] at *; grind
    · refine ⟨y,hp,0,?_⟩
      simp only [F,P,E]; dsimp [d] at *; grind
  · refine ⟨y,hp,0,?_⟩
    simp [F,P,E,weights,even]

theorem crossing_produces_predecessor (n : Int) (np : 0<n) (t : Nat)
    (test : crossing n t) : ∃ x : Int, 0<x ∧ precedes x n := by
  have pos (j : Nat) (x : Int) (h : 0<x) : 0<F j x := by
    induction j generalizing x with
    | zero => exact h
    | succ j ih => exact ih _ (pos_step _ h)
  obtain ⟨x,xp,j,h,he,ho⟩ := row_source (F t n) (pos t n np)
  refine ⟨x,xp,t,j,h.symm,?_⟩
  unfold crossing at test
  rw [←he,←ho] at test
  have cast := Rat.natCast_lt_natCast.mpr test
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at cast
  have one := scale_counts t n
  have two := scale_counts j x
  rw [←one,←two] at cast
  have pe : 0<(2:Rat)^(E t n) := Rat.pow_pos (by decide)
  have pj : 0<(2:Rat)^(E j x) := Rat.pow_pos (by decide)
  have positive := Rat.mul_pos pe pj
  apply (Rat.mul_lt_mul_right positive).mp
  grind only

/-- Every virtually smaller source is below a common integer bound when the
    reference orbit has bounded additive correction. -/
theorem smaller_bounded {x n : Int} (xp : 0<x) (M : Nat)
    (cap : ∀ i, (F i n : Rat) ≤ scale i n*(M:Rat)) (h : precedes x n) : x<M := by
  obtain ⟨i,j,h,lt⟩ := h
  have c := cap i
  rw [h] at c
  have sb := slope_bound j x
  have r := Rat.intCast_le_intCast.mpr sb
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat] at r
  have eq := scale_counts j x
  rw [←eq] at r
  have p : 0<(2:Rat)^(E j x) := Rat.pow_pos (by decide)
  have low : scale j x*(x:Rat)≤(F j x:Rat) := by
    apply Rat.le_of_mul_le_mul_left _ p
    grind only
  have xx : 0<(x:Rat) := Rat.intCast_lt_intCast.mpr xp
  have strict := Rat.mul_lt_mul_of_pos_right lt xx
  have bound : scale i n*(x:Rat)<scale i n*(M:Rat) := by grind only
  have fin := (Rat.mul_lt_mul_left (scale_pos i n)).mp bound
  exact Rat.intCast_lt_intCast.mp fin

/-- A finite strict transitive relation has a minimal element. -/
private theorem minimal_in_box (S : Nat → Prop) (R : Nat → Nat → Prop)
    (trans : ∀ {i j k}, R i j → R j k → R i k)
    (irr : ∀ i, S i → ¬R i i) (B : Nat) (some : ∃ i, i≤B ∧ S i) :
    ∃ m, m≤B ∧ S m ∧ ∀ x, x≤B → S x → ¬R x m := by
  induction B with
  | zero =>
    obtain ⟨i,hi,ok⟩ := some
    have eq : i=0 := by omega
    subst i
    refine ⟨0,by omega,ok,?_⟩
    intro x le _
    have h : x=0 := by omega
    subst x
    exact irr 0 ok
  | succ b ih =>
    by_cases old : ∃ i, i≤b ∧ S i
    · obtain ⟨m,le,ok,minimal⟩ := ih old
      by_cases good : S (b+1) ∧ R (b+1) m
      · refine ⟨b+1,by omega,good.1,?_⟩
        intro x xl xs below
        by_cases last : x=b+1
        · subst x; exact irr _ xs below
        · exact minimal x (by omega) xs (trans below good.2)
      · refine ⟨m,by omega,ok,?_⟩
        intro x xl xs below
        by_cases last : x=b+1
        · subst x; exact good ⟨xs,below⟩
        · exact minimal x (by omega) xs below
    · obtain ⟨i,le,ok⟩ := some
      have last : i=b+1 := by
        apply Classical.byContradiction; intro h; exact old ⟨i,by omega,ok⟩
      subst i
      refine ⟨b+1,by omega,ok,?_⟩
      intro x xl xs below
      by_cases last : x=b+1
      · subst x; exact irr _ xs below
      · exact old ⟨x,by omega,xs⟩

theorem component_obstruction (n M : Nat) (np : 0<n)
    (injective : ∀ i j, F i n=F j n → i=j)
    (cap : ∀ i, (F i n : Rat)≤scale i n*(M:Rat)) :
    ∃ m : Nat, 0<m ∧ (m=n ∨ precedes (m:Int) n) ∧ ∀ t, ¬crossing m t := by
  let S (x : Nat) := 0<x ∧ (x=n ∨ precedes (x:Int) n)
  have irr (x : Nat) (xs : S x) : ¬precedes (x:Int) x := by
    rintro ⟨a,b,eq,lt⟩
    obtain ⟨i,j,joint⟩ : ∃ i j, F i n=F j x := by
      rcases xs.2 with same|⟨i,j,h,_⟩
      · exact ⟨0,0,by rw [same]⟩
      · exact ⟨i,j,h⟩
    have ex : F (i+a) n=F (i+b) n := by
      calc
        _ = F (j+a) x := by rw [time_add,time_add,joint]
        _ = F (j+b) x := by rw [Nat.add_comm j a,Nat.add_comm j b,time_add,time_add,eq]
        _ = _ := by rw [time_add,time_add,joint]
    have := injective _ _ ex
    have ab : a=b := by omega
    rw [ab] at lt; exact (Rat.lt_irrefl lt)
  have ns : S n := ⟨np,Or.inl rfl⟩
  obtain ⟨m,_,ms,minimal⟩ := minimal_in_box S (fun x y => precedes (x:Int) y)
    (fun h g => precedes_trans g h) irr (max M n) ⟨n,by omega,ns⟩
  refine ⟨m,ms.1,ms.2,?_⟩
  intro t hit
  obtain ⟨x,xp,pre⟩ := crossing_produces_predecessor m (by have := ms.1; omega) t hit
  have cv : (x.toNat:Int)=x := by omega
  have preN : precedes x n := by
    rcases ms.2 with eq|lt
    · rwa [eq] at pre
    · exact precedes_trans lt pre
  have small := smaller_bounded xp M cap preN
  exact minimal x.toNat (by omega) ⟨by omega,Or.inr (by rwa [cv])⟩ (by rwa [cv])

/-- On an orbit with correction bounded by M, a weighted crossing can occur
    only while the current state is below 9M/2. -/
theorem crossing_height_cap (n : Int) (M : Nat) (mp : 0<M) (t : Nat)
    (cap : (F t n : Rat) ≤ scale t n*(M:Rat)) (hit : crossing n t) :
    2*F t n < 9*(M:Int) := by
  let a := (weights (F t n)).1
  let b := (weights (F t n)).2
  have row (y : Int) : 2*(weights y).2≤9*(weights y).1 := by
    unfold weights; dsimp only; repeat' split
    all_goals decide
  have rowBound : 2*b≤9*a := row _
  have ap : 0<a := (weights_positive _).1
  change a*3^(P t n)<b*2^(E t n) at hit
  have lo := Nat.mul_lt_mul_of_pos_left hit (by decide : 0<2)
  have hi := Nat.mul_le_mul_right (2^(E t n)) rowBound
  have both : a*(2*3^(P t n))<a*(9*2^(E t n)) := by grind only
  have reduced := Nat.lt_of_mul_lt_mul_left both
  have r := Rat.natCast_lt_natCast.mpr reduced
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at r
  have eq := scale_counts t n
  rw [←eq] at r
  have den : 0<(2:Rat)^(E t n) := Rat.pow_pos (by decide)
  have strict : (2:Rat)*scale t n<9 := by
    apply (Rat.mul_lt_mul_right den).mp
    grind only
  have mpos : (0:Rat)<(M:Rat) := Rat.natCast_lt_natCast.mpr mp
  have hiRat := Rat.mul_lt_mul_of_pos_right strict mpos
  have lowRat := Rat.mul_le_mul_of_nonneg_left cap (by decide : (0:Rat)≤2)
  have fin : (2:Rat)*(F t n:Rat)<9*(M:Rat) := by grind only
  exact Rat.intCast_lt_intCast.mp (by simpa only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast] using fin)

#print axioms crossing_height_cap
#print axioms component_obstruction
end CollatzGuardedSwitch.CountCrossing
