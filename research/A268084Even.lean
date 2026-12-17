import A268084Central

/-!
# OEIS A268084. Missing half-lengths with an even window

Let T be the number of anagram types of abelian-square factors. An exceptional
word of length 4k+3 is nonalternating, contains a mixed square and has T ≤ k.
If any exist, the preceding reduction supplies a critical one. For every
critical word, let R count half-lengths of squares and E count half-lengths d
where there is no square but some length-2d window has an even number of ones.

Theorem many_even proves 2E ≥ k−2 + 2(k−R). Theorem even_miss_witness gives
a window with a discrepancy of at least two at each of those E lengths.
The only alternative for a missing d is that every length-2d window has odd
weight. Then 2d is a period. Two such periods either force a shorter period
or give a common border with a small period. Stability under trimming the
two ends bounds the constant part of the border via edge_bound.

This file builds on A268084Central and leaves criterion_even's hypothesis open.
-/

namespace Extremal.Parity
open OMA.S_oeis_a268084 AbelianSquareObstruction


/-- A middle run of length h with j copies of its letter on each side
forces at least ceil(j/2) mixed types whenever j < h. -/
theorem both_sides {a : Bool} {x y : Word} {j h : ℕ}
    (sx : ∃ u, x = (!a)::u) (sy : ∃ u, y = (!a)::u)
    (lx : j ≤ x.count a) (ly : j ≤ y.count a) (sm : j < h) :
    (j+1)/2 ≤ mcount (x.reverse ++ R a h ++ y) := by
  have pick (z : Word) (sz : ∃ u, z = (!a)::u) (lz : j ≤ z.count a) :
      ∃ v : Word, v <+: z ∧ v.count a = j ∧ (∃ u, v = (!a)::u) := by
    obtain ⟨u,rfl⟩ := sz
    obtain ⟨t,ht⟩ := prefix_select a u
    obtain ⟨⟨w,e⟩,c⟩ := ht j (by simpa using lz)
    exact ⟨(!a)::t j,⟨w,by simp [e]⟩,by simp [c],u.take 0 ++ t j,by simp⟩
  obtain ⟨v,⟨l,lv⟩,cv,hv⟩ := pick x sx lx
  obtain ⟨u,⟨r,ru⟩,cu,hu⟩ := pick y sy ly
  let z := v.reverse ++ R a h ++ u
  have subw : z <:+: x.reverse ++ R a h ++ y :=
    ⟨l.reverse,r,by rw [←lv,←ru]; simp [z]⟩
  have gain : (j+1)/2 ≤ mcount z := by
    rcases le_total (v.count (!a)) (u.count (!a)) with q|q
    · have b := crossing_gain hv (r:=h) (by omega) (by omega) q
      unfold z; omega
    have b := crossing_gain hu (r:=h) (by omega) (by omega) q
    have c := rev_m z
    rw [show z.reverse = u.reverse ++ R a h ++ v by simp [z,R]] at c
    omega
  exact gain.trans (Set.ncard_le_ncard (fun _ hz => ⟨sub subw hz.1,hz.2⟩) (mf _))

theorem flank {a : Bool} {w v x y : Word} {M H k : ℕ}
    (pref : R a (k+2) <+: w)
    (eq : w = R a 2 ++ v ++ R a 2) (e : v = x ++ R a H ++ y)
    (cap : ∀ t, R a t <:+: w → t ≤ M)
    (cap' : ∀ t, R a t <:+: v → t ≤ H) (high : M ≤ H+1) (pos : 0<k) :
    k ≤ x.reverse.count a ∧ ∃ t, x.reverse = (!a)::t := by
  have pre : R a 2 ++ x <+: w := ⟨R a H ++ y ++ R a 2,by simp [eq,e]⟩
  have len : k ≤ x.length := by
    by_contra! small
    have q := List.prefix_of_prefix_length_le pre pref (by simp [R]; omega)
    have pure : R a 2 ++ x = R a (2+x.length) := by
      have h := List.prefix_iff_eq_take.mp q
      simp only [List.length_append,R,List.length_replicate,List.take_replicate] at h
      rwa [Nat.min_eq_left (by omega)] at h
    have : R a (2+x.length+H) <:+: w := by
      refine ⟨[],y ++ R a 2,?_⟩
      rw [show R a (2+x.length+H) = R a (2+x.length) ++ R a H from List.replicate_add _ _ _,←pure]
      simp [eq,e]
    have := cap _ this
    omega
  have q := List.prefix_of_prefix_length_le pref pre (by simp [R]; omega)
  have lc := q.count_le a
  simp [R] at lc
  refine ⟨by rw [List.count_reverse]; omega,?_⟩
  cases g : x.reverse with
  | nil => simp at g; simp [g] at len; omega
  | cons b t =>
    by_cases h : b = a
    · have hx : x = t.reverse ++ [a] := by simpa [h] using congrArg List.reverse g
      have : R a (H+1) <:+: v := ⟨t.reverse,y,by simp [e,hx,R,List.replicate_succ]⟩
      have := cap' _ this
      omega
    exact ⟨t,by cases b <;> cases a <;> simp_all⟩

def endRuns (w : Word) (l : ℕ) : Prop :=
  ∃ a : Bool, R a l <+: w ∧ R a l <:+ w

theorem edge_bound {k l : ℕ} {w : Word} (bad : critical k w) (hl : endRuns w l) :
    l ≤ k+1 := by
  obtain ⟨hk,len,count,_,_,_,st,_,_⟩ := bad
  obtain ⟨a,pre,suf⟩ := hl
  by_contra! long
  have pr : R a 2 <+: w := by
    have q : R a 2 <+: R a l := ⟨R a (l-2),by unfold R; rw [←List.replicate_add,show 2+(l-2)=l by omega]⟩
    exact q.trans pre
  have su : R a 2 <:+ w := by
    have q : R a 2 <:+ R a l := ⟨R a (l-2),by unfold R; rw [←List.replicate_add,show l-2+2=l by omega]⟩
    exact q.trans suf
  obtain ⟨z,hz⟩ := pr
  have lz := congrArg List.length hz
  simp only [R,List.length_append,List.length_replicate] at lz
  have sz : R a 2 <:+ z := List.suffix_of_suffix_length_le su
    (show z <:+ w from ⟨R a 2,hz⟩) (by simp [R]; omega)
  obtain ⟨v,ev⟩ := sz
  have eq : w = R a 2 ++ v ++ R a 2 := by rw [←hz,←ev,List.append_assoc]
  have lv := congrArg List.length eq
  simp only [R,List.length_append,List.length_replicate] at lv
  have same := st v ⟨R a 2,R a 2,eq.symm⟩ (by omega)
  obtain ⟨M,mw,cap⟩ := maximum_run w a
  obtain ⟨H,hv,cap'⟩ := maximum_run v a
  have lm := cap _ pre.isInfix
  have high : M ≤ H+1 := by
    have e := replicate_square_mem a mw (i:=M/2) (by omega) (by omega)
    rw [←same] at e
    obtain ⟨t,⟨ht,_⟩,he⟩ := e
    have p : t.Perm (R a (2*(M/2))) := Multiset.coe_eq_coe.mp he
    rw [List.perm_replicate.mp p] at ht
    have := cap' _ ht
    omega
  obtain ⟨x,y,ex⟩ := hv
  obtain ⟨cx,sx⟩ := flank (k:=l-2) (by simpa [show l-2+2=l by omega] using pre) eq ex.symm cap cap' high (by omega)
  have revpre : R a l <+: w.reverse := by simpa [R] using suf.reverse
  have bound (b : Word) (j : ℕ) (q : ∀ i, R a i <:+: b → i ≤ j) :
      ∀ i, R a i <:+: b.reverse → i ≤ j := by
    intro i h
    exact q i (by simpa [R] using h.reverse)
  have eqr : w.reverse = R a 2 ++ v.reverse ++ R a 2 := by rw [eq]; simp [R]
  have er : v.reverse = y.reverse ++ R a H ++ x.reverse := by rw [←ex]; simp [R]
  obtain ⟨cy,sy⟩ := flank (k:=l-2) (by simpa [show l-2+2=l by omega] using revpre) eqr er (bound w M cap) (bound v H cap') high (by omega)
  rw [List.reverse_reverse] at cy sy
  have b := both_sides (h:=H) sx sy cx cy (by omega)
  rw [List.reverse_reverse,ex] at b
  have c := budget a (w:=w) mw (s:=0) ⟨[],w,by simp [R]⟩
  have mv : mcount v ≤ mcount w := by
    have subw : v <:+: w := ⟨R a 2,R a 2,eq.symm⟩
    exact Set.ncard_le_ncard (fun _ h => ⟨sub subw h.1,h.2⟩) (mf _)
  omega

/-- Every window of length 2d contains an odd number of ones. -/
def blocked (w : Word) (d : ℕ) : Prop :=
  ∀ i, i+2*d ≤ w.length → wt w true (i+2*d) % 2 ≠ wt w true i % 2

noncomputable def blockers (w : Word) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (2*k+1)).filter (blocked w)

/-- The half-lengths at which a square occurs, ignoring multiplicities. -/
noncomputable def realized (w : Word) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (w.length/2)).filter (fun d => ∃ v ∈ abSq w, v.length = 2*d)

/-- Missing half-lengths with a window having even total weight. -/
noncomputable def evenMiss (w : Word) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (2*k+1)).filter (fun d => d ∉ realized w ∧ ¬blocked w d)

theorem realized_le (w : Word) : (realized w).card ≤ numNonequiv w := by
  classical
  let f := fun m : Multiset Bool => m.card/2
  have sub : (↑(realized w) : Set ℕ) ⊆ f '' types w := by
    intro d hd
    obtain ⟨_,v,hv,ev⟩ := Finset.mem_filter.mp (show d ∈ realized w from hd)
    exact ⟨↑v,⟨v,hv,rfl⟩,by simp only [f,Multiset.coe_card,ev]; omega⟩
  rw [←Set.ncard_coe_finset]
  exact le_trans (Set.ncard_le_ncard sub ((types_finite w).image f))
    (Set.ncard_image_le (types_finite w))

theorem cover_bound (w : Word) (k : ℕ) :
    2*k+1 ≤ (realized w).card + (blockers w k).card + (evenMiss w k).card := by
  classical
  have sub : Finset.Icc 1 (2*k+1) ⊆ realized w ∪ blockers w k ∪ evenMiss w k := by
    intro d hd
    by_cases r : d ∈ realized w
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl r)))
    by_cases b : blocked w d
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
        (.inr (Finset.mem_filter.mpr ⟨hd,b⟩))))
    exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hd,r,b⟩))
  have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have u := Finset.card_union_le (realized w) (blockers w k)
  rw [Nat.card_Icc] at c
  omega

/-- Each extra type at a repeated half-length costs one more even miss. -/
theorem even_miss_bound {k : ℕ} {w : Word} (bad : critical k w)
    (hb : 2*(blockers w k).card ≤ k+4) :
    k-2 + 2*(k-(realized w).card) ≤ 2*(evenMiss w k).card := by
  have := cover_bound w k
  have := realized_le w
  have := bad.2.2.1
  have := bad.1
  omega

/-- Exhibit a window with an even number of ones and at least two units of
discrepancy between adjacent d-blocks at every even miss in the range. -/
theorem even_miss_witness {w : Word} {k d : ℕ} (h : d ∈ evenMiss w k) :
    ∃ i x y : ℕ, i+2*d ≤ w.length ∧
      wt w true (i+d) = wt w true i + x ∧
      wt w true (i+2*d) = wt w true (i+d) + y ∧
      (x+y)%2 = 0 ∧ (x+2 ≤ y ∨ y+2 ≤ x) := by
  classical
  obtain ⟨hd,miss,nb⟩ := Finset.mem_filter.mp h
  have dp := (Finset.mem_Icc.mp hd).1
  unfold blocked at nb
  push Not at nb
  obtain ⟨i,fit,par⟩ := nb
  let x := ((w.drop i).take d).count true
  let y := ((w.drop (i+d)).take d).count true
  have left : wt w true (i+d) = wt w true i + x := by
    unfold wt
    rw [List.take_add,List.count_append]
  have right : wt w true (i+2*d) = wt w true (i+d) + y := by
    unfold wt
    rw [show i+2*d=i+d+d by omega,List.take_add,List.count_append]
  have ne : x ≠ y := by
    intro eq
    obtain ⟨v,hv,ev,_⟩ := tally (d:=d) dp fit left (by rw [eq]; exact right)
    exact miss (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),v,hv,ev⟩)
  exact ⟨i,x,y,fit,left,right,by omega,by omega⟩

theorem weights (w : Word) {i : ℕ} (hi : i ≤ w.length) :
    wt w true i + wt w false i = i := by
  have h := total (w.take i) true
  rw [List.length_take,Nat.min_eq_left hi] at h
  exact h

theorem odd_period {d : ℕ} {w : Word} (b : blocked w d) : cyclic w (2*d) := by
  have h (i : ℕ) (hi : i + 2*d ≤ w.length) :
      wt w true (i+2*d) = wt w true i + wt w true (2*d) := by
    induction i with
    | zero => simp [wt]
    | succ i ih =>
      specialize ih (by omega)
      have p := b i (by omega)
      have q := b (i+1) hi
      have e := inc w true (i+2*d) (by omega)
      have f := inc w true i (by omega)
      rw [show i+1+2*d=i+2*d+1 by omega] at q ⊢
      omega
  intro a i hi
  cases a with
  | true => exact h _ hi
  | false =>
    have := h i hi
    have := weights w hi
    have := weights (i:=i) w (by omega)
    have := weights (i:=2*d) w (by omega)
    omega

theorem subtract_periods {p q : ℕ} {w : Word} (hp : cyclic w p) (hq : cyclic w q)
    (le : p ≤ q) (len : p+q ≤ w.length+1) : cyclic w (q-p) := by
  intro a i hi
  have h := hp a (q-p) (by omega)
  rw [Nat.sub_add_cancel le] at h
  by_cases lo : i < p
  · have e := hp a (i+(q-p)) (by omega)
    have f := hq a i (by omega)
    rw [show i+(q-p)+p=i+q by omega] at e
    omega
  have e := hp a (i-p) (by omega)
  have f := hq a (i-p) (by omega)
  rw [show i-p+p=i by omega] at e
  rw [show i-p+q=i+(q-p) by omega] at f
  omega

theorem one_small {k : ℕ} {w : Word} (bad : critical k w)
    (x : ℕ) (bx : x ∈ blockers w k) (y : ℕ) (by' : y ∈ blockers w k)
    (lt : x < y) : k+1 < y := by
  classical
  obtain ⟨hx,ox⟩ := Finset.mem_filter.mp bx
  obtain ⟨_,oy⟩ := Finset.mem_filter.mp by'
  have lx := (Finset.mem_Icc.mp hx).1
  obtain ⟨_,len,_,_,_,_,_,forbid,_⟩ := bad
  have noper (p : ℕ) (hp : 2 ≤ p) (per : cyclic w p) : w.length < 3*p := by
    by_contra! long
    exact forbid w p ⟨[],[],by simp⟩ hp long (.inl (by omega)) per
  have far := noper (2*x) (by omega) (odd_period ox)
  by_contra! low
  have per := subtract_periods (odd_period ox) (odd_period oy) (by omega) (by omega)
  have := noper _ (by omega) per
  omega

def corners (w : Word) (l : ℕ) : Prop :=
  ∃ a : Bool, wt w a l = 0 ∧ wt w a w.length = wt w a (w.length-l)

theorem from_corners {w : Word} {l : ℕ} (hl : l ≤ w.length) (c : corners w l) : endRuns w l := by
  obtain ⟨a,pre,suf⟩ := c
  have e : w.take l = R (!a) l := by
    simpa [List.length_take,Nat.min_eq_left hl] using outside_constant (w.take l) pre
  have d : (w.drop (w.length-l)).count a = 0 := by
    have t := List.count_append (a:=a) (l₁:=w.take (w.length-l)) (l₂:=w.drop (w.length-l))
    rw [List.take_append_drop] at t
    unfold wt at suf
    rw [List.take_length] at suf
    omega
  have f : w.drop (w.length-l) = R (!a) l := by
    simpa [List.length_drop,show w.length-(w.length-l)=l by omega] using
      outside_constant (w.drop (w.length-l)) d
  exact ⟨!a,e ▸ List.take_prefix l w,f ▸ List.drop_suffix (w.length-l) w⟩

theorem weight_le (w : Word) (a : Bool) {i j : ℕ} (h : i ≤ j) :
    wt w a i ≤ wt w a j := by
  exact (List.prefix_of_prefix_length_le (List.take_prefix i w) (List.take_prefix j w)
    (by simp only [List.length_take]; omega)).count_le a

/-- Two odd-window lengths have a common border. The difference
of the lengths is a period of that border. -/
theorem border_shift {w : Word} {x y : ℕ} (bx : blocked w x) (by' : blocked w y)
    (lt : x < y) (a : Bool) (i : ℕ) (fit : i + 2*(y-x) + 2*x ≤ w.length) :
    wt w a (i+2*(y-x)) = wt w a i + wt w a (2*(y-x)) := by
  have h := odd_period bx a (2*(y-x)) (by omega)
  have e := odd_period bx a (i+2*(y-x)) fit
  have f := odd_period by' a i (by omega)
  rw [show 2*(y-x)+2*x=2*y by omega] at h
  rw [show i+2*(y-x)+2*x=i+2*y by omega] at e
  omega

theorem wide_corners {w : Word} {l x y : ℕ} (bx : blocked w x) (by' : blocked w y)
    (lt : x < y) (fit : 2*y ≤ w.length) (c : corners w l)
    (near : y-x=1 ∨ 2*(y-x) ≤ l) : corners w (w.length-2*x) := by
  obtain ⟨a,zero⟩ : ∃ a, wt w a (2*(y-x)) = 0 := by
    rcases near with step | sub
    · have h := bx 2 (by omega)
      have e := by' 0 (by omega)
      rw [show 2+2*x=0+2*y by omega] at h
      have t := weights w (i:=2) (by omega)
      have z : wt w true 0 = 0 := by simp [wt]
      by_cases u : wt w true 2 = 0
      · exact ⟨true,by rw [step]; exact u⟩
      · exact ⟨false,by rw [step]; change wt w false 2 = 0; omega⟩
    obtain ⟨a,p,_⟩ := c
    exact ⟨a,le_antisymm ((weight_le w a sub).trans p.le) (Nat.zero_le _)⟩
  have all (i : ℕ) (hi : i+2*x ≤ w.length) : wt w a i = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases si : i ≤ 2*(y-x)
      · exact le_antisymm ((weight_le w a si).trans zero.le) (Nat.zero_le _)
      have b := border_shift bx by' lt a (i-2*(y-x)) (by omega)
      rw [Nat.sub_add_cancel (by omega),zero,ih (i-2*(y-x)) (by omega) (by omega)] at b
      exact b
  refine ⟨a,all _ (by omega),?_⟩
  have h := odd_period bx a (w.length-2*x) (by omega)
  rw [Nat.sub_add_cancel (by omega),all (w.length-2*x) (by omega)] at h
  rw [show w.length-(w.length-2*x)=2*x by omega]
  omega

theorem longest (w : Word) : ∃ l ≤ w.length, corners w l ∧
    ∀ r ≤ w.length, corners w r → r ≤ l := by
  classical
  let D := (Finset.range (w.length+1)).filter (corners w)
  have ne : D.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),false,by simp [wt],by simp⟩⟩
  obtain ⟨h,c⟩ := Finset.mem_filter.mp (Finset.max'_mem D ne)
  have := Finset.mem_range.mp h
  exact ⟨D.max' ne,by omega,c,fun r hr cr =>
    Finset.le_max' D r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),cr⟩)⟩

/-- At most one index lies in the first k+1 positions. Above k+1 the pre-tail
indices have spacing at least two. The gap from the last pre-tail index to
any tail index is at least the number of available tail positions. -/
theorem card_bound {B : Finset ℕ} {k l : ℕ} (inside : B ⊆ Finset.Icc 1 (2*k+1))
    (few : ∀ x ∈ B, ∀ y ∈ B, x < y → k+1 < y) (hl : l ≤ k+1)
    (gap : ∀ x ∈ B, ∀ y ∈ B, x < y →
      l < 4*k+3-2*x → 2 ≤ y-x ∧ l < 2*(y-x)) : 2*B.card ≤ k+4 := by
  let F := B.filter (fun x => x ≤ k+1)
  let D := B.filter (fun x => ¬ x ≤ k+1)
  let P := D.filter (fun x => l < 4*k+3-2*x)
  let Q := D.filter (fun x => ¬ l < 4*k+3-2*x)
  have split₁ : F.card + D.card = B.card :=
    Finset.card_filter_add_card_filter_not (fun x => x ≤ k+1)
  have split₂ : P.card + Q.card = D.card :=
    Finset.card_filter_add_card_filter_not (fun x => l < 4*k+3-2*x)
  have small : F.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨bx,lx⟩ := Finset.mem_filter.mp hx
    obtain ⟨by',ly⟩ := Finset.mem_filter.mp hy
    have := few x bx y by'
    have := few y by' x bx
    omega
  have pre {x : ℕ} (h : x ∈ P) : x ∈ B ∧ k+1 < x ∧ l < 4*k+3-2*x := by
    obtain ⟨hd,lt⟩ := Finset.mem_filter.mp h
    obtain ⟨b,d⟩ := Finset.mem_filter.mp hd
    exact ⟨b,by omega,lt⟩
  have tail {x : ℕ} (h : x ∈ Q) : x ∈ B ∧ 4*k+3-2*x ≤ l ∧ x ≤ 2*k+1 := by
    obtain ⟨hd,ge⟩ := Finset.mem_filter.mp h
    have b := (Finset.mem_filter.mp hd).1
    exact ⟨b,by omega,(Finset.mem_Icc.mp (inside b)).2⟩
  have last : Q.card ≤ (l+1)/2 := by
    have incl : Q ⊆ Finset.Icc (2*k+2-(l+1)/2) (2*k+1) := by
      intro x hx
      have := tail hx
      exact Finset.mem_Icc.mpr (by omega)
    have := Finset.card_le_card incl
    rw [Nat.card_Icc] at this
    omega
  by_cases ne : P.Nonempty
  · let m := P.max' ne
    have pm : m ∈ P := Finset.max'_mem _ _
    obtain ⟨bm,km,lm⟩ := pre pm
    have ub := (Finset.mem_Icc.mp (inside bm)).2
    have left : 2*P.card ≤ m-k := by
      have size : P.card ≤ (Finset.range ((m-(k+2))/2+1)).card := by
        apply Finset.card_le_card_of_injOn (fun x => (x-(k+2))/2)
        · intro x hx
          have le : x ≤ m := Finset.le_max' _ _ hx
          apply Finset.mem_range.mpr
          change (x-(k+2))/2 < (m-(k+2))/2+1
          omega
        · intro x hx y hy eq
          obtain ⟨bx,kx,lx⟩ := pre hx
          obtain ⟨by',ky,ly⟩ := pre hy
          have := gap x bx y by'
          have := gap y by' x bx
          change (x-(k+2))/2 = (y-(k+2))/2 at eq
          omega
      rw [Finset.card_range] at size
      omega
    have right : 2*Q.card ≤ 2*k+2-m := by
      have incl : Q ⊆ Finset.Icc (m+(l+1)/2) (2*k+1) := by
        intro x hx
        obtain ⟨b,t,u⟩ := tail hx
        have := gap m bm x b (by omega) lm
        exact Finset.mem_Icc.mpr (by omega)
      have := Finset.card_le_card incl
      rw [Nat.card_Icc] at this
      by_cases e : Q.card = 0 <;> omega
    omega
  · have := Finset.not_nonempty_iff_eq_empty.mp ne
    rw [this, Finset.card_empty] at split₂
    omega

theorem blocked_card {k : ℕ} {w : Word} (bad : critical k w) :
    2*(blockers w k).card ≤ k+4 := by
  classical
  obtain ⟨l,hl,c,maximal⟩ := longest w
  have len := bad.2.1
  have cap := edge_bound bad (from_corners hl c)
  apply card_bound (fun _ h => (Finset.mem_filter.mp h).1) (one_small bad) cap
  intro x bx y by' lt short
  obtain ⟨_,ox⟩ := Finset.mem_filter.mp bx
  obtain ⟨hy,oy⟩ := Finset.mem_filter.mp by'
  have fit := (Finset.mem_Icc.mp hy).2
  by_contra! no
  have near : y-x = 1 ∨ 2*(y-x) ≤ l := by omega
  have big := wide_corners ox oy lt (by omega) c near
  have := maximal _ (Nat.sub_le _ _) big
  omega

/-- At least ceil((k-2)/2) even misses are needed, in addition to
one for each repeated type beyond the first at a realized half-length. -/
theorem many_even {k : ℕ} {w : Word} (bad : critical k w) :
    k-2 + 2*(k-(realized w).card) ≤ 2*(evenMiss w k).card :=
  even_miss_bound bad (blocked_card bad)

/-- One remaining sufficient exclusion for the two original minima. -/
theorem criterion_even
    (h : ∀ k w, critical k w →
      k-2 + 2*(k-(realized w).card) ≤ 2*(evenMiss w k).card → False) :
    ∀ n : ℕ, 1 ≤ n → minDistinct n = n / 4 ∧ minNonequiv n = n / 4 := by
  apply criterion
  exact fun k w bad => h k w bad (many_even bad)

end Extremal.Parity
