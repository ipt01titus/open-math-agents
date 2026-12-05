import CollatzFirstImage

/-! Deadlines for ordinary target and source clocks. -/
namespace CollatzGuardedSwitch.LaterClock

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private abbrev cycle (z : Int) : Prop := z=1 ∨ z=2 ∨ z=4

private theorem stays (t : Nat) (z : Int) (h : cycle z) : cycle (F t z) := by
  induction t generalizing z with
  | zero => exact h
  | succ t ih =>
    apply ih
    rcases h with rfl|rfl|rfl <;> decide

/-- Turn any certified target-only budget into a time-to-one budget.
    No source clock or orbit-height bound occurs in the assumption. -/
def budgetSum (B : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => budgetSum B n + if n=0 then 0 else B (n+1)

theorem time_to_one (B : Nat → Nat)
    (cert : ∀ n : Nat, 1<n → ∃ i≤B n, ∃ x : Nat, 0<x ∧ x<n ∧ ∃ u, F i n=F u x)
    (n : Nat) (pos : 0<n) : ∃ t≤budgetSum B n+2, F t n=1 := by
  have mono (i j : Nat) (hj : i≤j) : budgetSum B i≤budgetSum B j := by
    induction hj with
    | refl => exact Nat.le_refl _
    | step _ ih => simp only [budgetSum]; omega
  have entry (m : Nat) (hm : 0<m) : ∃ t≤budgetSum B m, cycle (F t m) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases base : m=1
      · subst m; exact ⟨0,Nat.zero_le _,Or.inl rfl⟩
      obtain ⟨i,hi,x,hx,xm,u,meet⟩ := cert m (by omega)
      obtain ⟨v,hv,arr⟩ := ih x xm hx
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
      have prev := mono x d (by omega)
      change i≤B (d+1) at hi
      change ∃ t≤budgetSum B (d+1), cycle (F t (d+1:Nat))
      have room : i+v≤budgetSum B (d+1) := by
        simp only [budgetSum,if_neg (show d≠0 by omega)]
        omega
      by_cases earlier : u≤v
      · refine ⟨i+(v-u),by omega,?_⟩
        rw [time_add,meet,←time_add,show u+(v-u)=v by omega]
        exact arr
      · refine ⟨i,by omega,?_⟩
        rw [meet,show u=v+(u-v) by omega,time_add]
        exact stays _ _ arr
  obtain ⟨s,hs,h⟩ := entry n pos
  rcases h with h|h|h
  · exact ⟨s,by omega,h⟩
  · exact ⟨s+1,by omega,by rw [time_add,h]; decide⟩
  · exact ⟨s+2,by omega,by rw [time_add,h]; decide⟩

/-- Lift an actual two-clock meeting to all larger members of a residue class. -/
theorem lift_meeting (n x b c q : Int) (i s : Nat) (xp : 0<x) (lt : x<n)
    (cq : 0≤c) (hq : 0≤q) (meet : F s x=F i n)
    (align : (3:Int)^(P i n)*b=3^(P s x)*c)
    (smaller : (2:Int)^(E s x)*c≤2^(E i n)*b) :
    let N := n+2*2^(E i n)*(b*q)
    let X := x+2*2^(E s x)*(c*q)
    0<X ∧ X<N ∧ F s X=F i N := by
  dsimp only
  have pos := Int.mul_nonneg (show 0≤2*(2:Int)^(E s x) from Int.mul_nonneg
    (by decide) (Int.pow_nonneg (by decide))) (Int.mul_nonneg cq hq)
  have size := Int.mul_le_mul_of_nonneg_right smaller (Int.mul_nonneg (by decide : (0:Int)≤2) hq)
  refine ⟨by omega,by grind only,?_⟩
  rw [(shift s x (c*q)).1,(shift i n (b*q)).1,meet]
  grind only

/-- Project any source path whose odd count fits into the terminal displacement.
    The number of halvings and the length of the path are unrestricted. -/
theorem project_source (s : Nat) (x y k : Int)
    (hit : F s x=y+2*(3:Int)^(P s x)*k) :
    let z := x-2*(2:Int)^(E s x)*k
    F s z=y ∧ P s z=P s x ∧ E s z=E s x ∧ (0<y → 0<z) := by
  dsimp only
  have tr := shift s x (-k)
  rw [hit] at tr
  have back : x+2*(2:Int)^(E s x)*(-k)=x-2*(2:Int)^(E s x)*k := by grind only
  rw [back] at tr
  have v : F s (x-2*(2:Int)^(E s x)*k)=y := by rw [tr.1]; grind only
  have c := halving_count s (x-2*(2:Int)^(E s x)*k)
  have old := halving_count s x
  refine ⟨v,tr.2,by omega,?_⟩
  intro yp
  apply Classical.byContradiction
  intro neg
  have no := nonpos_iter _ (by omega : x-2*(2:Int)^(E s x)*k≤0) s
  omega

private theorem only_source (z : Int) (s : Nat) (zp : 0<z) (zl : z<30)
    (hit : F s z=92) : z=27 ∧ s=94 := by
  by_cases small : z<27
  · have guard := (Excursion.first_witness_27.1 ⟨94,by decide⟩).2 z.toNat
      (by omega) (by omega) s
    rw [show (z.toNat:Int)=z by omega,show F 94 27=92 by decide] at guard
    contradiction
  have row : z=27 ∨ z=28 ∨ z=29 := by omega
  by_cases sh : s<112
  · have tab : ∀ i : Fin 112,
        (F i.val 27=92 → i.val=94) ∧ F i.val 28≠92 ∧ F i.val 29≠92 := by decide
    have result := tab ⟨s,sh⟩
    rcases row with rfl|rfl|rfl <;> simp_all
  · have atEnd : cycle (F 112 z) := by rcases row with rfl|rfl|rfl <;> decide
    have h := stays (s-112) _ atEnd
    rw [←time_add,show 112+(s-112)=s by omega,hit] at h
    rcases h with h|h|h <;> omega

/-- A one-step smaller source on the whole binary progression. -/
theorem contact95 (q : Int) (hq : 0≤q) :
    let n := 27+(2:Int)^59*q
    let x := 15+2*(3:Int)^36*q
    0<x ∧ x<n ∧ F 1 x=F 95 n := by
  have tr := (shift 95 27 q).1
  rw [show E 95 27=58 by decide,show P 95 27=37 by decide,
    show F 95 27=46 by decide] at tr
  dsimp only
  rw [show (2:Int)^59=2*2^58 by decide,tr]
  simp [F,step]
  split <;> omega

private theorem terminal_barrier (a : Nat) (q x : Int) (hq : 0≤q) (s : Nat)
    (small : x<27+2^59*(3:Int)^a*q)
    (hit : F s x=92+4*(3:Int)^(37+a)*q) : 37+a<P s x := by
  apply Nat.lt_of_not_ge
  intro fits
  let d := (3:Int)^(37+a-P s x)
  have fact : (3:Int)^(P s x)*d=3^(37+a) := by
    dsimp [d]; rw [←Int.pow_add,show P s x+(37+a-P s x)=37+a by omega]
  let z := x-2*(2:Int)^(E s x)*(2*d*q)
  have lifted : F s x=92+2*(3:Int)^(P s x)*(2*d*q) := by rw [hit,←fact]; grind only
  obtain ⟨endp,od,ev,pos⟩ := project_source s x 92 _ lifted
  change F s z=92 at endp
  change P s z=P s x at od
  change E s z=E s x at ev
  have lb := slope_bound s z
  rw [endp,od,ev] at lb
  have zp : 0<z := pos (by decide)
  by_cases high : 30≤z
  · have h30 := Int.mul_le_mul_of_nonneg_left high (show 0≤(3:Int)^(P s x) from Int.pow_nonneg (by decide))
    have pp : 0<(3:Int)^(P s x) := Int.pow_pos (by decide)
    have step1 : (2:Int)^59*(3:Int)^(P s x)≤4*(3:Int)^37*(2:Int)^(E s x) := by
      change 576460752303423488*(3:Int)^(P s x)≤1801135623563989452*(2:Int)^(E s x)
      omega
    have factor := Int.mul_le_mul_of_nonneg_right step1 (show 0≤(3:Int)^a from Int.pow_nonneg (by decide))
    have identity : (3:Int)^(P s x)*d=3^37*3^a := by rw [fact,Int.pow_add]
    have lc : (2:Int)^59*(3:Int)^a≤4*(2:Int)^(E s x)*d := by
      apply Int.le_of_mul_le_mul_left (a := (3:Int)^(P s x)) _ (Int.pow_pos (by decide))
      calc
        _ = ((2:Int)^59*3^(P s x))*3^a := by grind only
        _ ≤ _ := factor
        _ = _ := by grind only
    have qcomp := Int.mul_le_mul_of_nonneg_right lc hq
    dsimp [z] at high
    grind only
  · obtain ⟨base,clock⟩ := only_source z s zp (by omega) endp
    subst s
    rw [base,show P 94 27=37 by decide] at od
    rw [base,show E 94 27=57 by decide] at ev
    have dd : d=3^a := by dsimp [d]; rw [←od]; simp
    dsimp [z] at base
    rw [←ev,dd] at base
    have sm : 2*(2:Int)^57*(2*3^a*q) = 2^59*3^a*q := by grind only
    rw [sm] at base
    omega

/-- An earlier target contact costs more than a extra source odd moves,
    even when the ordinary source clock is unlimited. -/
theorem early_cost (a : Nat) (q x : Int) (hq : 0≤q)
    (i s : Nat) (hi : i<95) :
    let n := 27+2^59*(3:Int)^a*q
    x<n → F s x=F i n → a+P i n<P s x := by
  let n := 27+2^59*(3:Int)^a*q
  dsimp only
  intro small hit
  change F s x=F i n at hit
  have tr := shift 94 27 (2*(3:Int)^a*q)
  rw [show E 94 27=57 by decide,show P 94 27=37 by decide,
      show F 94 27=92 by decide] at tr
  have tgt : 27+2*(2:Int)^57*(2*3^a*q)=n := by dsimp [n]; grind only
  rw [tgt] at tr
  let j := 94-i
  have add : i+j=94 := by dsimp [j]; omega
  have path : F (s+j) x=F 94 n := by rw [time_add,hit,←time_add,add]
  have big := terminal_barrier a q x hq (s+j) small (by rw [path,tr.1,Int.pow_add]; grind only)
  rw [odds_add,hit] at big
  have both := odds_add i j n
  rw [add,tr.2] at both
  change a+P i n<P s x
  omega

private theorem odd_limit (s : Nat) (z : Int) : 2*P s z≤s+1 := by
  induction s using Nat.strongRecOn generalizing z with
  | ind s ih =>
    cases s with
    | zero => simp [P]
    | succ t =>
      by_cases ev : z%2=0
      · have := ih t (by omega) (step z)
        simp only [P,ev,if_pos]; omega
      · cases t with
        | zero => simp [P,ev]
        | succ w =>
          have he : step z%2=0 := by simp [step,ev]; omega
          have := ih w (by omega) (step (step z))
          simp [P,ev,he]; omega

/-- 95 is the exact least common budget for the two ordinary clocks. -/
theorem sharp95 (a : Nat) (q : Int) (ha : 47≤a) (hq : 0≤q) :
    let n := 27+2^59*(3:Int)^a*q
    (∃ x : Int, 0<x ∧ x<n ∧ F 1 x=F 95 n) ∧
    ∀ x : Int, 0<x → x<n → ∀ i<95, ∀ s<95, F s x≠F i n := by
  let d := (3:Int)^a*q
  have hd : 0≤d := Int.mul_nonneg (Int.pow_nonneg (by decide)) hq
  have regroup : 27+2^59*(3:Int)^a*q=27+2^59*d := by dsimp [d]; grind only
  dsimp only
  constructor
  · rw [regroup]; exact ⟨_,contact95 d hd⟩
  · intro x _ lt i hi s hs eq
    have := early_cost a q x hq i s hi lt eq
    have := odd_limit s x
    omega

/-- The two-clock obstruction coexists with an actual contact at target time 1. -/
theorem first_contact_subrow (a : Nat) :
    ∃ (q0 : Int) (p t : Nat), 0≤q0 ∧ t≤10*3^a+3 ∧ ∀ l : Int, 0≤l →
      let q := q0+3^p*l
      let n := 27+2^59*(3:Int)^a*q
      ∃ x : Int, 0<x ∧ x<n ∧ F t x=F 1 n ∧ a+1<P t x := by
  obtain ⟨q0,p,t,hq,ht,all⟩ := FirstImage.progression_contact 27 (2^59) a
    (by decide) (by decide) (by decide)
  refine ⟨q0,p,t,hq,ht,?_⟩
  intro l hl
  let q := q0+3^p*l
  have pos : 0≤q := Int.add_nonneg hq (Int.mul_nonneg (Int.pow_nonneg (by decide)) hl)
  let n := 27+2^59*(3:Int)^a*q
  have eq : 27+(3:Int)^a*2^59*(q0+3^p*l)=n := by dsimp [n,q]; grind only
  have w := all l hl
  dsimp only at w ⊢
  rw [eq] at w
  obtain ⟨x,xp,lt,hit⟩ := w
  have odd : n%2≠0 := by
    have form : n=27+2*(2^58*(3:Int)^a*q) := by dsimp [n]; grind only
    omega
  have step1 : F 1 n=3*n+1 := by simp [F,step,odd]
  have count1 : P 1 n=1 := by simp [P,odd]
  have meet := hit.trans step1.symm
  have cost := early_cost a q x pos 1 t (by decide) lt meet
  change a+P 1 n<P t x at cost
  exact ⟨x,xp,lt,meet,by omega⟩

private theorem dyadic46 (k : Nat) :
    F (k+16) ((2:Int)^k*46)=1 ∧ ∀ t<k+16, F t ((2:Int)^k*46)≠1 := by
  induction k with
  | zero =>
    simp only [Int.pow_zero,Int.one_mul,Nat.zero_add]
    have tab : ∀ i : Fin 16, F i.val 46≠1 := by decide
    exact ⟨by decide,fun t ht => tab ⟨t,ht⟩⟩
  | succ k ih =>
    have v : (2:Int)^(k+1)*46=2*(2^k*46) := by rw [Int.pow_succ]; grind only
    have half : step ((2:Int)^(k+1)*46)=2^k*46 := by rw [v]; simp [step]
    constructor
    · change F (k+16) (step ((2:Int)^(k+1)*46))=1
      rw [half]; exact ih.1
    · intro t ht
      cases t with
      | zero => change (2:Int)^(k+1)*46≠1; omega
      | succ t =>
        change F t (step ((2:Int)^(k+1)*46))≠1
        rw [half]; exact ih.2 t (by omega)

private theorem bit_window (q r : Int) (hq : 0≤q)
    (eq : 23*r=(3:Int)^37*q+23) :
    16*r≤27+(2:Int)^59*q ∧ 27+(2:Int)^59*q<32*r := by
  constructor
  · have h : 23*(16*r)≤23*(27+2^59*q) := by
      rw [show 23*(16*r)=16*(23*r) by grind only,eq]
      clear eq
      omega
    exact Int.le_of_mul_le_mul_left h (by decide)
  · have h : 23*(27+2^59*q)<23*(32*r) := by
      rw [show 23*(32*r)=32*(23*r) by grind only,eq]
      clear eq
      omega
    clear eq hq
    omega

private theorem to_log (n : Int) (k : Nat) (nn : 0<n)
    (lo : (2:Int)^k≤n) (hi : n<(2:Int)^(k+1)) : n.toNat.log2=k := by
  apply (Nat.log2_eq_iff (by omega : n.toNat≠0)).2
  exact ⟨by exact_mod_cast (show (2:Int)^k≤(n.toNat:Int) by omega),
    by exact_mod_cast (show (n.toNat:Int)<(2:Int)^(k+1) by omega)⟩

private theorem off_cycle (r : Int) : ¬cycle (r*46) := by
  rintro (h|h|h) <;> omega

private theorem prepend_first (n y : Int) (i t : Nat) (hit : F i n=y)
    (outside : ¬cycle y) (first : F t y=1 ∧ ∀ s<t, F s y≠1) :
    F (i+t) n=1 ∧ ∀ s<i+t, F s n≠1 := by
  constructor
  · rw [time_add,hit]; exact first.1
  · intro s hs found
    by_cases early : s<i
    · have h := stays (i-s) (F s n) (show cycle (F s n) by rw [found]; exact Or.inl rfl)
      rw [←time_add,show s+(i-s)=i by omega,hit] at h
      exact outside h
    · have path := time_add i (s-i) n
      rw [show i+(s-i)=s by omega,hit,found] at path
      exact first.2 (s-i) (by omega) path.symm

/-- On this decidable subfamily the *first visit to 1* is exactly log2(n)+107. -/
theorem exact_one (k : Nat) (q : Int) (hq : 0≤q)
    (param : (3:Int)^37*q=23*((2:Int)^k-1)) :
    let n := 27+(2:Int)^59*q
    n.toNat.log2=k+4 ∧ F (k+111) n=1 ∧ ∀ t<k+111, F t n≠1 := by
  let n := 27+(2:Int)^59*q
  have tr := (shift 95 27 q).1
  rw [show E 95 27=58 by decide,show P 95 27=37 by decide,show F 95 27=46 by decide] at tr
  have balance : 23*(2:Int)^k=3^37*q+23 := by rw [param]; grind only
  have target_eq : 27+2*(2:Int)^58*q=n := by rfl
  rw [target_eq] at tr
  have post : F 95 n=(2:Int)^k*46 := by
    apply tr.trans
    calc
      _ = 2*(3^37*q+23) := by grind only
      _ = _ := by rw [←balance]; grind only
  have bounds := bit_window q (2^k) hq balance
  have lg : n.toNat.log2=k+4 := by
    apply to_log
    · exact Int.add_pos_of_pos_of_nonneg (by decide : (0:Int)<27)
        (Int.mul_nonneg (by decide : (0:Int)≤2^59) hq)
    · rw [Int.pow_add]; exact Int.mul_comm (2^k) 16 ▸ bounds.1
    · rw [show k+4+1=k+5 by omega,Int.pow_add]
      exact Int.mul_comm (2^k) 32 ▸ bounds.2
  have done := prepend_first n _ 95 (k+16) post (off_cycle _) (dyadic46 k)
  rw [show 95+(k+16)=k+111 by omega] at done
  exact ⟨lg,done⟩

/-- Each depth supplies an explicit exponent and hence a positive parameter
    divisible by 3^a for the exact time-to-one formula. -/
theorem exact_examples (a : Nat) :
    let k := 2*3^(36+a)
    ∃ q : Int, 0<q ∧ (3:Int)^37*(3^a*q)=23*((2:Int)^k-1) := by
  obtain ⟨u,up,_,hu⟩ := Excursion.ternary_unit (36+a)
  dsimp only
  rw [Int.pow_mul,show (2:Int)^2=4 by decide,hu,Int.pow_add]
  exact ⟨23*u,by omega,by grind only⟩

#print axioms time_to_one
#print axioms lift_meeting
#print axioms project_source
#print axioms contact95
#print axioms early_cost
#print axioms sharp95
#print axioms first_contact_subrow
#print axioms exact_one
#print axioms exact_examples

end CollatzGuardedSwitch.LaterClock
