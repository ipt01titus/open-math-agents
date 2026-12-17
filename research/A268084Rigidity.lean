import Mathlib

/-!
# Restrictions on a smallest exception for OEIS A268084

The counts concern abelian square types, where two factors are identified
if they are anagrams. All words here are binary. The results below are
incomplete. The remaining problem is to exclude the predicate `critical`.

* `Extremal.periodic_gain` is an unconditional strict increment for a
  nonalternating word with period p and length at least 3p, p ≥ 2.
* `Extremal.obstruction` gives local lower bounds, equality of type sets
  after trimming at most four letters, and exclusion of short periods
  even after trimming letters from either end.
* `Extremal.six_lower` gives the conjectured lower bounds unconditionally
  for words with at most six runs. `Extremal.six_bound` is strict at 4k+3
  when the word contains a mixed square.
* `Extremal.classification` and `Extremal.criterion` prove, respectively,
  the open mixed classification step and the two minimum formulas under
  the single remaining hypothesis that no critical word exists.

Sources are marked at the adapted lemmas. The catalogue definitions below
are from statements/oeis-a268084.lean in lefttosolve2/open-math-agents.
-/

namespace OMA.S_oeis_a268084

/-- `u` is an abelian square: an even-length nonempty word whose halves are anagrams. -/
def IsAbSq (u : List Bool) : Prop :=
  ∃ l : ℕ, 0 < l ∧ u.length = 2 * l ∧ (u.take l).Perm (u.drop l)

/-- The set of abelian squares occurring as factors of `w`. -/
def abSq (w : List Bool) : Set (List Bool) := {u | u <:+: w ∧ IsAbSq u}

/-- Number of distinct abelian squares in `w`. -/
noncomputable def numDistinct (w : List Bool) : ℕ := (abSq w).ncard

/-- Number of nonequivalent (pairwise non-anagram) abelian squares in `w`. -/
noncomputable def numNonequiv (w : List Bool) : ℕ :=
  (((↑) : List Bool → Multiset Bool) '' abSq w).ncard

/-- Minimum number of distinct abelian squares in a binary word of length `n`. -/
noncomputable def minDistinct (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ w : List Bool, w.length = n ∧ numDistinct w = k}

/-- Minimum number of nonequivalent abelian squares in a binary word of length `n`. -/
noncomputable def minNonequiv (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ w : List Bool, w.length = n ∧ numNonequiv w = k}

end OMA.S_oeis_a268084

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a268084.R1.H2.R1.H1.lean (via LTS Wiki)
-- Adapted by weakening equality to an upper bound in the last two results.
namespace AbelianSquareObstruction

open OMA.S_oeis_a268084

def types (w : List Bool) : Set (Multiset Bool) :=
  ((↑) : List Bool → Multiset Bool) '' abSq w

theorem squareSet_finite (w : List Bool) : (abSq w).Finite := by
  apply (w.sublists.toFinset.finite_toSet).subset
  intro u hu
  simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists] using hu.1.sublist

theorem types_finite (w : List Bool) : (types w).Finite :=
  (squareSet_finite w).image _

theorem replicate_square_mem {w : List Bool} (a : Bool) {r i : ℕ}
    (hw : List.replicate r a <:+: w) (hpos : 0 < i) (hi : 2 * i ≤ r) :
    Multiset.replicate (2*i) a ∈ types w := by
  let s := List.replicate (2*i) a
  have hsub : s <:+: List.replicate r a := by
    refine ⟨[],List.replicate (r-2*i) a,?_⟩
    simp [s, Nat.add_sub_of_le hi]
  refine ⟨s,⟨hsub.trans hw, i, hpos, by simp [s], ?_⟩,rfl⟩
  have hr : 2*i-i=i := by omega
  simp [s,List.take_replicate,List.drop_replicate,hr,show min i (2*i) = i by omega]

/-- Opposite constant runs force disjoint families of abelian-square types. -/
theorem two_pure_runs {w : List Bool} (a : Bool) {r s : ℕ}
    (hr : List.replicate r a <:+: w) (hs : List.replicate s (!a) <:+: w) :
    r/2 + s/2 ≤ numNonequiv w := by
  classical
  let t (i : ℕ) := if i < r/2 then Multiset.replicate (2*(i+1)) a
    else Multiset.replicate (2*(i-r/2+1)) (!a)
  let I := Finset.range (r/2+s/2)
  have ing (i : ℕ) (hi : i∈I) : t i ∈ types w := by
    have hu : i < r/2+s/2 := Finset.mem_range.mp hi
    by_cases hh : i < r/2
    · simp only [t, if_pos hh]
      exact replicate_square_mem (i:=i+1) a hr (by omega) (by omega)
    · simp only [t, if_neg hh]
      exact replicate_square_mem (i:=i-r/2+1) (!a) hs (by omega) (by omega)
  have hinj : Set.InjOn t (I : Set ℕ) := by
    intro i _ j _ he
    have hv := congrArg (Multiset.count a) he
    have hc := congrArg Multiset.card he
    have hna : (!a) ≠ a := by cases a <;> decide
    by_cases hi : i < r/2 <;> by_cases hj : j < r/2 <;>
      simp only [t,hi,hj,if_true,if_false,Multiset.count_replicate,
        if_neg hna,Multiset.card_replicate] at hv hc <;> omega
  have hind : ((I.image t : Finset _) : Set _) ⊆ types w := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ing i hi
  have bound := Set.ncard_le_ncard hind (types_finite w)
  rwa [Set.ncard_coe_finset, Finset.card_image_iff.mpr hinj, Finset.card_range] at bound

end AbelianSquareObstruction

namespace AbelianUnaryCenter
open OMA.S_oeis_a268084 AbelianSquareObstruction

private abbrev R (a : Bool) (n : ℕ) := List.replicate n a
private def four (a : Bool) (x y z t : ℕ) :=
  R a x ++ R (!a) y ++ R a z ++ R (!a) t

private theorem trim {a : Bool} {x y z t p q : ℕ} (hx : p≤x) (ht : q≤t) :
    four a p y z q <:+: four a x y z t := by
  refine ⟨R a (x-p), R (!a) (t-q), ?_⟩
  have ha : R a (x-p) ++ R a p = R a x := by rw [← List.replicate_add]; congr 1; omega
  have hb : R (!a) q ++ R (!a) (t-q) = R (!a) t := by rw [← List.replicate_add]; congr 1; omega
  simpa only [four,List.append_assoc] using
    congrArg₂ (fun left right => left ++ R (!a) y ++ R a z ++ right) ha hb

private theorem joined {s v : List Bool} (hp : 0<s.length) (hperm : s.Perm v) :
    IsAbSq (s++v) := by
  refine ⟨s.length,hp,?_,?_⟩
  · simp only [List.length_append]; have := hperm.length_eq; omega
  · simpa using hperm

private theorem at_right (a : Bool) {y z : ℕ} (hy : 0<y) (_hz : 0<z) :
    IsAbSq (four a (z%2) y z y) := by
  let e := z%2
  let h := z/2
  let b := !a
  let s := R a e ++ R b y ++ R a h
  let v := R a (e+h) ++ R b y
  have sz : z = h+(e+h) := by dsimp [e,h]; omega
  have rep : R a z = R a h ++ R a (e+h) := by
    change List.replicate z a = List.replicate h a ++ List.replicate (e+h) a
    rw [←List.replicate_add,sz]
  have split : four a e y z y = s ++ v := by
    rw [four,rep]
    simp only [s,v,b,List.append_assoc]
  rw [show z%2=e by rfl,split]
  apply joined
  · simp [s]; omega
  · apply List.perm_iff_count.mpr
    intro c
    simp only [s,v,R,List.count_append,List.count_replicate]
    split_ifs <;> omega

private theorem at_left (a : Bool) {y z : ℕ} (_hy : 0<y) (hz : 0<z) :
    IsAbSq (four a z y z (y%2)) := by
  let e := y%2
  let h := y/2
  let b := !a
  let s := R a z ++ R b (h+e)
  let v := R b h ++ R a z ++ R b e
  have sy : y = (h+e)+h := by dsimp [e,h]; omega
  have rep : R (!a) y = R (!a) (h+e) ++ R (!a) h := by
    change List.replicate y (!a) = List.replicate (h+e) (!a) ++ List.replicate h (!a)
    rw [←List.replicate_add,sy]
  have split : four a z y z e = s ++ v := by
    rw [four,rep]
    simp only [s,v,b,List.append_assoc]
  rw [show y%2=e by rfl,split]
  apply joined
  · simp [s]; omega
  · apply List.perm_iff_count.mpr
    intro c
    simp only [s,v,R,List.count_append,List.count_replicate]
    split_ifs <;> omega

private theorem both (a : Bool) {x y z t : ℕ} (hy : 0<y) (hz : 0<z) :
    false ∈ four a x y z t ∧ true ∈ four a x y z t := by
  have a_mem : a ∈ R a z := List.mem_replicate.mpr ⟨by omega,rfl⟩
  have b_mem : (!a) ∈ R (!a) y := List.mem_replicate.mpr ⟨by omega,rfl⟩
  cases a <;> simp_all [four,List.mem_append, Bool.not_true, Bool.not_false]

private theorem inequalities {w : List Bool}
    (hu : ¬ ∃ u ∈ abSq w, false ∈ u ∧ true ∈ u)
    {a : Bool} {x y z t : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z) (ht : 0<t)
    (hf : four a x y z t <:+: w) : x<z ∧ t<y := by
  constructor
  · by_contra! bad
    exact hu ⟨_,⟨(trim bad (by omega : y%2≤t)).trans hf,at_left a hy hz⟩,both a hy hz⟩
  · by_contra! bad
    exact hu ⟨_,⟨(trim (by omega : z%2≤x) bad).trans hf,at_right a hy hz⟩,both a hy hz⟩

private theorem split_run (a : Bool) (u : List Bool) :
    ∃ x v, 0<x ∧ a::u = R a x ++ v ∧ (v=[] ∨ ∃ s, v=(!a)::s) := by
  induction u with
  | nil => exact ⟨1,[],by decide,by simp [R],Or.inl rfl⟩
  | cons b u ih =>
    by_cases h : b=a
    · subst b
      obtain ⟨x,v,hx,hv,ht⟩ := ih
      exact ⟨x+1,v,by omega,by simpa [R,List.replicate_succ] using congrArg (List.cons a) hv,ht⟩
    · have hb : b = !a := by cases a <;> cases b <;> simp_all
      exact ⟨1,b::u,by decide,by simp [R],Or.inr ⟨u,by rw [hb]⟩⟩

private theorem from_three {w : List Bool} {k : ℕ} (hlen : w.length = 4*k+3)
    (hc : numNonequiv w ≤ k) (a : Bool) (x y z : ℕ)
    (eqw : w=R a x ++ R (!a) y ++ R a z) :
    ∃ a : Bool, w=R a (2*k+1) ++ [!a] ++ R a (2*k+1) := by
  have ha : R a x <:+: w := ⟨[],R (!a) y++R a z,by simp [eqw,List.append_assoc]⟩
  have hb : R (!a) y <:+: w := ⟨R a x,R a z,by simp [eqw]⟩
  have hd : R a z <:+: w := ⟨R a x++R (!a) y,[],by simp [eqw]⟩
  have h1 := two_pure_runs a ha hb
  have h2 := two_pure_runs a hd hb
  have len : w.length=x+y+z := by simp [eqw,R,Nat.add_assoc]
  have yh : y=1 := by omega
  have xh : x=2*k+1 := by omega
  have zh : z=2*k+1 := by omega
  exact ⟨a,by simpa [xh,yh,zh,R] using eqw⟩

theorem centered_of_all_unary {k : ℕ} {w : List Bool} (hlen : w.length=4*k+3)
    (hc : numNonequiv w≤k) (hu : ¬∃ u ∈ abSq w, false ∈ u ∧ true ∈ u) :
    ∃ a : Bool, w=List.replicate (2*k+1) a ++ [!a] ++ List.replicate (2*k+1) a := by
  obtain ⟨a,u,hw⟩ : ∃ a u,w=a::u := by cases w with
    | nil => simp at hlen
    | cons a u => exact ⟨a,u,rfl⟩
  obtain ⟨x,v,hx,e1,t1⟩ := split_run a u
  rcases t1 with nil1|⟨u2,e2⟩
  · apply from_three hlen hc a x 0 0
    simp [hw,e1,nil1,R]
  obtain ⟨y,v2,hy,e3,t2⟩ := split_run (!a) u2
  rcases t2 with nil2|⟨u3,e4⟩
  · apply from_three hlen hc a x y 0
    simp [hw,e1,e2,e3,nil2,R]
  simp only [Bool.not_not] at e4
  obtain ⟨z,v3,hz,e5,t3⟩ := split_run a u3
  rcases t3 with nil3|⟨u4,e6⟩
  · apply from_three hlen hc a x y z
    simp [hw,e1,e2,e3,e4,e5,nil3,List.append_assoc]
  obtain ⟨t,v4,ht,e7,t4⟩ := split_run (!a) u4
  have ew : w=four a x y z t ++ v4 := by
    simp [hw,e1,e2,e3,e4,e5,e6,e7,four,List.append_assoc]
  have hf : four a x y z t <:+: w := ⟨[],v4,by simp [ew]⟩
  obtain ⟨hxz,hty⟩ := inequalities hu hx hy hz ht hf
  rcases t4 with nil4|⟨u5,e8⟩
  · have es : w=four a x y z t := by simpa [nil4] using ew
    have hr : R a z <:+: w := ⟨R a x++R (!a) y,R (!a) t,by simp [es,four]⟩
    have hs : R (!a) y <:+: w := ⟨R a x,R a z++R (!a) t,by simp [es,four,List.append_assoc]⟩
    have hh := two_pure_runs a hr hs
    have len : w.length=x+y+z+t := by simp [es,four,R,Nat.add_assoc]
    omega
  simp only [Bool.not_not] at e8
  obtain ⟨p,v5,hp,e9,_⟩ := split_run a u5
  have hs : four (!a) y z t p <:+: w := by
    refine ⟨R a x,v5,?_⟩
    simp [ew,four,e8,e9,List.append_assoc]
  have hb := (inequalities hu hy hz ht hp hs).1
  omega

end AbelianUnaryCenter

namespace Extremal
open OMA.S_oeis_a268084 AbelianSquareObstruction

abbrev Word := List Bool
def mixed (w : Word) := ∃ u ∈ abSq w, false ∈ u ∧ true ∈ u
def alt (w : Word) := w.IsChain (· ≠ ·)
def pair (a : Bool) (r : ℕ) := (List.replicate r [a,!a]).flatten
def zig (a : Bool) (r : ℕ) := pair a r ++ [a]
def center (a : Bool) (r : ℕ) := List.replicate r a ++ [!a] ++ List.replicate r a

theorem joined {s v : Word} (hp : 0<s.length) (hperm : s.Perm v) :
    IsAbSq (s++v) := by
  refine ⟨s.length,hp,?_,?_⟩
  · simp only [List.length_append]; have := hperm.length_eq; omega
  · simpa using hperm

theorem reverse_square {u : Word} (h : IsAbSq u) : IsAbSq u.reverse := by
  obtain ⟨d,hd,hl,hp⟩ := h
  rw [← List.take_append_drop d u, List.reverse_append]
  apply joined
  · rw [List.length_reverse,List.length_drop]; omega
  · exact ((List.reverse_perm _).trans hp.symm).trans (List.reverse_perm _).symm

theorem rev_bound (w : Word) : numNonequiv w.reverse ≤ numNonequiv w := by
  apply Set.ncard_le_ncard _ (types_finite w)
  rintro _ ⟨v,⟨hi,hs⟩,rfl⟩
  have := hi.reverse
  rw [List.reverse_reverse] at this
  exact ⟨v.reverse,⟨this,reverse_square hs⟩,Multiset.coe_eq_coe.mpr (List.reverse_perm _)⟩

theorem sub {u v : Word} (h : u <:+: v) : types u ⊆ types v := by
  rintro _ ⟨x,⟨hx,hs⟩,rfl⟩
  exact ⟨x,⟨hx.trans h,hs⟩,rfl⟩

theorem mono {u v : Word} (h : u <:+: v) : numNonequiv u ≤ numNonequiv v :=
  Set.ncard_le_ncard (sub h) (types_finite v)

theorem pair_add (a : Bool) (i j : ℕ) : pair a (i+j) = pair a i ++ pair a j := by
  simp only [pair,List.replicate_add,List.flatten_append]

theorem plen (a : Bool) (r : ℕ) : (pair a r).length = 2*r := by
  simp [pair,List.length_flatten,Nat.mul_comm]

theorem shift (a : Bool) (r : ℕ) : zig a r = a :: pair (!a) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold zig at *
    rw [show r+1=1+r by omega,pair_add,pair_add,List.append_assoc,ih]
    cases a <;> rfl

theorem zrev (a : Bool) (r : ℕ) : (zig a r).reverse = zig a r := by
  conv => rhs; rw [shift]
  simp [zig,pair,List.reverse_flatten]

theorem zig_alt (a : Bool) (r : ℕ) : alt (zig a r) := by
  induction r with
  | zero => exact .singleton _
  | succ r ih =>
    rw [show zig a (r+1)=a :: (!a) :: zig a r by
      unfold zig; rw [show r+1=1+r by omega,pair_add]; rfl]
    rw [shift] at ih ⊢
    unfold alt at *
    rw [List.isChain_cons_cons,List.isChain_cons_cons]
    exact ⟨by cases a <;> decide,by cases a <;> decide,ih⟩

theorem split_alt (a : Bool) (r : ℕ) (t : Word)
    (h : ¬ alt (zig a r ++ t)) :
    ∃ b : Bool, (zig b r ++ [b]) <:+: (zig a r ++ t) := by
  induction t generalizing a with
  | nil => exact (h (by simpa using zig_alt a r)).elim
  | cons x t ih =>
    by_cases e : x = a
    · subst x
      exact ⟨a,[],t,by simp⟩
    have other : x = !a := by cases x <;> cases a <;> simp_all
    subst x
    have eq : zig a r ++ (!a) :: t = a :: (zig (!a) r ++ t) := by
      rw [shift a]; simp [zig]
    rw [eq] at h ⊢
    have bad : ¬ alt (zig (!a) r ++ t) := by
      intro hc
      apply h
      rw [shift] at hc ⊢
      simp only [alt,List.cons_append,List.isChain_cons_cons] at hc ⊢
      exact ⟨by cases a <;> decide,hc⟩
    obtain ⟨b,hi⟩ := ih (!a) bad
    exact ⟨b,hi.trans ⟨[a],[],by simp⟩⟩

theorem all_lengths {w : Word} {k : ℕ}
    (realize : ∀ d : ℕ, 1 ≤ d → d ≤ k → ∃ v ∈ abSq w, v.length = 2*d) :
    k ≤ numNonequiv w := by
  let D := (↑(Finset.Icc 1 k) : Set ℕ)
  have cd : D.ncard = k := by unfold D; rw [Set.ncard_coe_finset,Nat.card_Icc]; omega
  let f := fun m : Multiset Bool => m.card/2
  have inc : D ⊆ f '' types w := by
    intro d hd
    obtain ⟨x,y⟩ := Finset.mem_Icc.mp hd
    obtain ⟨v,hv,ev⟩ := realize d x y
    exact ⟨↑v, ⟨v,hv,rfl⟩,by simp only [f,Multiset.coe_card,ev]; omega⟩
  rw [← cd]
  exact le_trans (Set.ncard_le_ncard inc ((types_finite w).image f))
    (Set.ncard_image_le (types_finite w))

theorem repeated_first (a : Bool) (r : ℕ) (he : r%2=0) : r+1 ≤ numNonequiv (a :: zig a r) := by
  apply all_lengths
  intro d hd hu
  rcases Nat.even_or_odd d with ⟨q,e⟩|⟨q,e⟩
  · have len : (pair a q).length = d := by rw [plen]; omega
    refine ⟨pair a q ++ pair a q,⟨?_,joined (by omega) (.refl _)⟩,?_⟩
    · have sum : pair a r = (pair a q ++ pair a q) ++ pair a (r-(q+q)) := by
        rw [←pair_add,←pair_add,show q+q+(r-(q+q))=r by omega]
      exact ⟨[a],pair a (r-(q+q)) ++ [a],by simp [zig,sum]⟩
    · rw [List.length_append,len]; omega
  · have len : (a::pair a q).length = d := by rw [List.length_cons,plen]; omega
    refine ⟨(a :: pair a q) ++ (pair a q ++ [a]),⟨?_,joined (by omega) ?_⟩,?_⟩
    · have sum : zig a r = pair a q ++ pair a q ++ [a] ++ pair (!a) (r-(q+q)) := by
        rw [←pair_add,show pair a (q+q) ++ [a] = zig a (q+q) by rfl,shift,shift]
        simp only [List.cons_append,←pair_add,show q+q+(r-(q+q))=r by omega]
      exact ⟨[],pair (!a) (r-(q+q)),by simp [sum]⟩
    · exact List.perm_append_comm (l₁:=[a]) (l₂:=pair a q)
    · simp only [List.length_cons,List.length_append,List.length_nil,plen]; omega

theorem right {w : Word} {a : Bool} {r : ℕ} {t : Word}
    (he : r%2=0) (hw : zig a r ++ t <:+: w) (small : numNonequiv w ≤ r) : alt (zig a r ++ t) := by
  by_contra bad
  obtain ⟨b,h⟩ := split_alt a r t bad
  have l := (h.trans hw).reverse
  rw [List.reverse_append,zrev,List.reverse_singleton,List.singleton_append] at l
  have q := (repeated_first b r he).trans ((mono l).trans (rev_bound w))
  omega

theorem long_alt {w : Word} {a : Bool} {r : ℕ}
    (he : r%2=0) (hin : zig a r <:+: w) (ha : ¬alt w) : r+1 ≤ numNonequiv w := by
  by_contra! small
  obtain ⟨u,t,rfl⟩ := hin
  have R := right (w:=u ++ zig a r ++ t) (a:=a) (r:=r) (t:=t)
    he ⟨u,[],by simp⟩ (by omega)
  have L : alt (u ++ zig a r) := by
    have h := right (w:=(u ++ zig a r ++ t).reverse) (a:=a) (r:=r) (t:=u.reverse)
      he ⟨t.reverse,[],by simp [zrev]⟩ ((rev_bound _).trans (by omega))
    rw [show zig a r ++ u.reverse = (u ++ zig a r).reverse by rw [List.reverse_append,zrev]] at h
    exact (List.isChain_reverse.mp h).imp (fun _ _ g => Ne.symm g)
  apply ha
  obtain ⟨_,h,g⟩ := List.isChain_append.mp R
  exact L.append h (by simpa [zig,List.getLast?_append] using g)

abbrev R (a : Bool) (n : ℕ) := List.replicate n a

theorem gap_square (a : Bool) (x h : ℕ) :
    IsAbSq (R a x ++ [!a] ++ R a (h+(x+h)) ++ [!a]) := by
  let s := R a x ++ [!a] ++ R a h
  let t := R a (x+h) ++ [!a]
  have p : s.Perm t := by
    apply List.perm_iff_count.mpr
    intro b
    simp only [s,t,R,List.count_append,List.count_replicate]
    split <;> omega
  have eq : R a x ++ [!a] ++ R a (h+(x+h)) ++ [!a] = s ++ t := by
    simp only [s,t,R,List.replicate_add,List.append_assoc]
  rw [eq]
  exact joined (by simp [s,R]) p

theorem two_marks {w : Word} (a : Bool) {j c : ℕ} (hc : 2*j+1 ≤ c)
    (hi : R a (2*j+1) ++ [!a] ++ R a c ++ [!a] <:+: w) :
    2*j+1 ≤ numNonequiv w := by
  let b := (c+1)/2+1
  have realize (i : ℕ) (ib : i ≤ j) : ∃ v ∈ abSq w, v.length = 2*(b+i) := by
    let x := c%2+2*i
    let h := c/2-i
    have ex : c = h+(x+h) := by unfold h x; omega
    have le : x ≤ 2*j+1 := by unfold x; omega
    have subword : R a x ++ [!a] ++ R a c ++ [!a] <:+: w := by
      apply List.IsInfix.trans _ hi
      refine ⟨R a (2*j+1-x),[],?_⟩
      have e : R a (2*j+1-x) ++ R a x = R a (2*j+1) := by
        unfold R
        rw [← List.replicate_add, Nat.sub_add_cancel le]
      simp only [List.append_nil,← List.append_assoc,e]
    refine ⟨_,⟨subword,?_⟩,?_⟩
    · rw [ex]
      exact gap_square a x h
    · simp only [R,List.length_append,List.length_replicate,List.length_singleton]
      unfold x b
      omega
  let f := fun m : Multiset Bool => m.card/2
  let D := (↑(Finset.Icc 1 (2*j+1)) : Set ℕ)
  let g := fun d : ℕ => if d ≤ j then d else b + (d-(j+1))
  have cd : D.ncard = 2*j+1 := by unfold D; rw [Set.ncard_coe_finset,Nat.card_Icc]; omega
  have hb : j < b := by unfold b; omega
  have inj : Set.InjOn g D := by
    intro d _ e _ h
    unfold g at h
    split_ifs at h <;> omega
  have cover : ∀ d ∈ D, g d ∈ f '' types w := by
    intro d hd
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hd
    unfold g
    split
    · have subword : R a (2*j+1) <:+: w :=
        List.IsInfix.trans ⟨[],[!a] ++ R a c ++ [!a],by simp⟩ hi
      exact ⟨_,replicate_square_mem a subword l (by omega),
        by simp only [f,Multiset.card_replicate]; omega⟩
    · obtain ⟨v,hv,lv⟩ := realize (d-(j+1)) (by omega)
      exact ⟨↑v,⟨v,hv,rfl⟩,by simp only [f,Multiset.coe_card,lv]; omega⟩
  rw [←cd]
  exact le_trans (Set.ncard_le_ncard_of_injOn g cover inj ((types_finite w).image f))
    (Set.ncard_image_le (types_finite w))

theorem first_mark (a : Bool) (v : Word) (h : (!a) ∈ v) :
    ∃ m t, v = R a m ++ [!a] ++ t := by
  induction v with
  | nil => simp at h
  | cons b v ih =>
    by_cases e : b = !a
    · exact ⟨0,v,by simp [R,e]⟩
    have q : b = a := by cases a <;> cases b <;> simp_all
    have mem : (!a) ∈ v := (List.mem_cons.mp h).resolve_left (Ne.symm e)
    obtain ⟨m,t,hv⟩ := ih mem
    exact ⟨m+1,t,by simp [q,hv,R,List.replicate_succ]⟩

theorem right_mark {w t : Word} {a : Bool} {j : ℕ}
    (h : center a (2*j+1) ++ t <:+: w) (mem : (!a) ∈ t) :
    2*j+1 ≤ numNonequiv w := by
  obtain ⟨m,v,rfl⟩ := first_mark a t mem
  apply two_marks a (c:=2*j+1+m) (by omega)
  exact List.IsInfix.trans ⟨[],v,by simp [center,R,List.replicate_add,List.append_assoc]⟩ h

theorem long_center {w : Word} {a : Bool} {j : ℕ}
    (hi : center a (2*j+1) <:+: w) (hm : mixed w) : 2*j+1 ≤ numNonequiv w := by
  obtain ⟨u,t,rfl⟩ := hi
  by_cases h : (!a) ∈ t
  · exact right_mark (a:=a) ⟨u,[],by simp⟩ h
  by_cases h' : (!a) ∈ u
  · refine le_trans (right_mark (a:=a) (t:=u.reverse) ?_ (List.mem_reverse.mpr h')) (rev_bound _)
    exact ⟨t.reverse,[],by simp [center,List.append_assoc]⟩
  obtain ⟨s,⟨hs,d,_,_,p⟩,hf,ht⟩ := hm
  have mem : (!a) ∈ s := by cases a <;> assumption
  have pos := List.count_pos_iff.mpr mem
  have cnt := hs.count_le (!a)
  have small : (u ++ center a (2*j+1) ++ t).count (!a) = 1 := by
    simp [center,List.count_replicate,List.count_eq_zero_of_not_mem h,
      List.count_eq_zero_of_not_mem h']
  have even : s.count (!a) = 2*(s.take d).count (!a) := by
    calc
      _ = (s.take d).count (!a)+(s.drop d).count (!a) := by rw [←List.count_append,List.take_append_drop]
      _ = _ := by rw [p.count_eq]; omega
  omega

theorem double_of_break {w : Word} (h : ¬ alt w) :
    ∃ a : Bool, [a,a] <:+: w := by
  induction w with
  | nil => exact (h .nil).elim
  | cons a v ih =>
    cases v with
    | nil => exact (h (.singleton _)).elim
    | cons b t =>
      by_cases e : a = b
      · subst b; exact ⟨a,[],t,rfl⟩
      have bad : ¬ alt (b :: t) := fun q => h (List.isChain_cons_cons.mpr ⟨e,q⟩)
      obtain ⟨c,hc⟩ := ih bad
      exact ⟨c,hc.trans ⟨[a],[],by simp⟩⟩

theorem at_least_two {w : Word} (h : ¬ alt w) (hm : mixed w) : 2 ≤ numNonequiv w := by
  obtain ⟨a,ha⟩ := double_of_break h
  obtain ⟨s,hs,x,y⟩ := hm
  have neq : (↑s : Multiset Bool) ≠ ↑([a,a] : Word) := by
    intro e
    have p : s.Perm (List.replicate 2 a) := Multiset.coe_eq_coe.mp e
    rw [List.perm_replicate.mp p] at x y
    simp only [List.mem_replicate] at x y
    cases a <;> simp_all
  have hu : (↑([a,a] : Word) : Multiset Bool) ∈ types w :=
    ⟨[a,a],⟨ha,joined (s:=[a]) (by simp) (.refl _)⟩,rfl⟩
  have hv : (↑s : Multiset Bool) ∈ types w := ⟨s,hs,rfl⟩
  rw [← Set.ncard_pair neq]
  exact Set.ncard_le_ncard (Set.pair_subset hv hu) (types_finite w)

theorem zig_of_chain (r : ℕ) (a : Bool) (v : Word) (e : v.length = 2*r)
    (h : alt (a :: v)) : a :: v = zig a r := by
  induction r generalizing v with
  | zero =>
    have : v = [] := by simpa using e
    subst v; rfl
  | succ r ih =>
    obtain ⟨b,c,t,rfl⟩ : ∃ b c t, v = b :: c :: t := by
      cases v with
      | nil => simp at e
      | cons b v =>
        cases v with
        | nil => simp at e; omega
        | cons c t => exact ⟨b,c,t,rfl⟩
    rw [alt,List.isChain_cons_cons,List.isChain_cons_cons] at h
    obtain ⟨ab,bc,hc⟩ := h
    have eq : b = !a ∧ c = a := by cases a <;> cases b <;> cases c <;> simp_all
    obtain ⟨rfl',rfl''⟩ := eq
    subst b c
    have ht := ih t (by simp only [List.length_cons] at e; omega) hc
    rw [ht]
    unfold zig
    rw [show r+1=1+r by omega,pair_add]; rfl

theorem zig_prefix {r : ℕ} {v : Word} (e : v.length = 2*r+1) (h : alt v) :
    ∃ a, v = zig a r := by
  cases v with
  | nil => simp at e
  | cons a u =>
    simp only [List.length_cons] at e
    exact ⟨a,zig_of_chain r a u (by omega) h⟩

def candidate (k : ℕ) (w : Word) : Prop :=
  w.length = 4*k+3 ∧ numNonequiv w ≤ k ∧ mixed w ∧ ¬ alt w

def dense (k : ℕ) (w : Word) : Prop :=
  ∀ (j : ℕ) (v : Word), j < k → k ≤ 2*j → v <:+: w → 4*j+3 ≤ v.length →
    j+1 ≤ numNonequiv v

theorem local_bound {k : ℕ} {w : Word} (h : candidate k w)
    (minimal : ∀ j, j < k → ∀ v, ¬ candidate j v) : dense k w := by
  obtain ⟨_,upper,mix,na⟩ := h
  intro j v hj hbig hv hl
  by_contra! bad
  let x := v.take (4*j+3)
  have hx : x <:+: v := (List.take_prefix _ _).isInfix
  have len : x.length = 4*j+3 := by simp only [x,List.length_take,Nat.min_eq_left hl]
  have low : numNonequiv x ≤ j := (mono hx).trans (by omega)
  by_cases hm : mixed x
  · have ha : alt x := by
      by_contra nf
      exact minimal j hj x ⟨len,low,hm,nf⟩
    have hy : x.take (4*j+1) <:+: x := (List.take_prefix _ _).isInfix
    have ly : (x.take (4*j+1)).length = 2*(2*j)+1 := by
      rw [List.length_take]; omega
    obtain ⟨a,eq⟩ := zig_prefix ly (List.IsChain.infix ha hy)
    rw [eq] at hy
    have := long_alt (by omega) (hy.trans (hx.trans hv)) na
    omega
  · obtain ⟨a,e⟩ := AbelianUnaryCenter.centered_of_all_unary len low hm
    have hi : center a (2*j+1) <:+: w := by unfold center; rw [←e]; exact hx.trans hv
    have := long_center hi mix
    omega

theorem stable {k : ℕ} {w : Word} (h : candidate k w) (q : dense k w) :
    numNonequiv w = k ∧ ∀ v : Word, v <:+: w → w.length ≤ v.length + 4 → types v = types w := by
  obtain ⟨hl,hc,hm,ha⟩ := h
  have h2 := at_least_two ha hm
  have large (v : Word) (hv : v <:+: w) (le : w.length ≤ v.length+4) : k ≤ numNonequiv v := by
    have := q (k-1) v (by omega) (by omega) hv (by omega)
    omega
  have := large w ⟨[],[],by simp⟩ (by omega)
  exact ⟨by omega,fun v hv le => Set.eq_of_subset_of_ncard_le (sub hv)
    (hc.trans (large v hv le)) (types_finite w)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/302952 (ipt01titus)
-- The cyclic crossing and period band adapt the earlier transfer argument
-- using the observations of ilpoli, LRC07, jaykobdetar and mariebks.
/-- An integer walk with steps zero or one takes every value between its endpoints. -/
theorem inverse_walk {f : ℕ → ℕ} {N : ℕ} (h0 : f 0 = 0)
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1) :
    ∃ g : ℕ → ℕ, ∀ j, j ≤ f N →
      g j ≤ N ∧ f (g j) = j ∧ ∀ i, i < g j → f i < j := by
  have aux (j : ℕ) : ∃ t, j ≤ f N → t ≤ N ∧ f t = j ∧ ∀ i, i < t → f i < j := by
    by_cases h : j ≤ f N
    · have ex : ∃ t, j ≤ f t := ⟨N,h⟩
      have le := Nat.find_min' ex h
      have ge := Nat.find_spec ex
      have lt (i : ℕ) (hi : i < Nat.find ex) : f i < j := Nat.lt_of_not_ge (Nat.find_min ex hi)
      refine ⟨Nat.find ex, fun _ => ⟨le, ?_, lt⟩⟩
      by_cases hz : Nat.find ex = 0
      · rw [hz, h0] at ge ⊢
        omega
      · have := lt (Nat.find ex - 1) (by omega)
        have step := hs (Nat.find ex - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at step
        omega
    · exact ⟨0, fun z => False.elim (h z)⟩
  choose g hg using aux
  exact ⟨g,hg⟩

/-- A cyclic list of chord lengths crosses upwards under a fixed shift. -/
theorem crossing (g : ℕ → ℕ) (A p x : ℕ) (hx : 0 < x) (hA : x < A)
    (per : ∀ j, 1 ≤ j → j ≤ 2*A → g (j+A) = g j + p) :
    ∃ j, 1 ≤ j ∧ j ≤ A ∧
      g j + g (j+2*x) ≤ 2*g (j+x) ∧ 2*g (j+x+1) ≤ g (j+1) + g (j+2*x+1) := by
  let D (j : ℕ) : ℤ := (g (j+x) : ℤ) - g j
  have shift (j : ℕ) (hj : j ∈ Finset.Icc 1 A) :
      ∃ t ∈ Finset.Icc 1 A, D t = D (j+x) := by
    rw [Finset.mem_Icc] at hj
    by_cases h : j+x ≤ A
    · exact ⟨j+x,Finset.mem_Icc.mpr (by omega),rfl⟩
    · let t := j+x-A
      have ht : 1 ≤ t ∧ t ≤ A := by unfold t; omega
      refine ⟨t, Finset.mem_Icc.mpr ht, ?_⟩
      have h₁ := per t ht.1 (by omega)
      have h₂ := per (t+x) (by omega) (by omega)
      rw [show t+A=j+x by unfold t; omega] at h₁
      rw [show t+x+A=j+x+x by unfold t; omega] at h₂
      unfold D
      omega
  have ne : (Finset.Icc 1 A).Nonempty := ⟨1,Finset.mem_Icc.mpr (by omega)⟩
  obtain ⟨lo,hlo,l⟩ := Finset.exists_min_image _ D ne
  obtain ⟨hi,hhi,h⟩ := Finset.exists_max_image _ D ne
  obtain ⟨u,hu,eu⟩ := shift lo hlo
  obtain ⟨v,hv,ev⟩ := shift hi hhi
  have low := l u hu
  have high := h v hv
  rw [eu] at low
  rw [ev] at high
  rw [Finset.mem_Icc] at hlo hhi
  let Q (j : ℕ) := g j + g (j+2*x) ≤ 2*g (j+x)
  have down : Q hi := by
    unfold D at high
    unfold Q
    rw [show hi+2*x=hi+x+x by omega]
    omega
  have up : 2*g (lo+x) ≤ g lo + g (lo+2*x) := by
    unfold D at low
    rw [show lo+2*x=lo+x+x by omega]
    omega
  by_contra! bad
  have propagate (a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ A+1) (hab : a < b) (qa : Q a) :
      g b + g (b+2*x) < 2*g (b+x) := by
    induction b, hab using Nat.le_induction with
    | base =>
      have z := bad a ha (by omega) qa
      rwa [show a+1+2*x=a+2*x+1 by omega, show a+1+x=a+x+1 by omega]
    | succ b hab ih =>
      have z := bad b (by omega) (by omega) (le_of_lt (ih (by omega)))
      rwa [show b+1+2*x=b+2*x+1 by omega, show b+1+x=b+x+1 by omega]
  have loop := propagate hi (A+1) (by omega) (by omega) (by omega) down
  rw [show A+1=1+A by omega, show 1+A+2*x=1+2*x+A by omega, show 1+A+x=1+x+A by omega,
    per 1 (by omega) (by omega), per (1+2*x) (by omega) (by omega),
    per (1+x) (by omega) (by omega)] at loop
  by_cases h1 : lo = 1
  · subst lo; omega
  · have := propagate 1 lo (by omega) (by omega) (by omega) (by unfold Q; omega)
    omega

/- A period containing A marked letters supplies every positive half-count
through A, with half-length at most the period. -/
set_option maxHeartbeats 1600000 in
theorem period_band {f : ℕ → ℕ} {N p A : ℕ} (h0 : f 0 = 0)
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (hp : 0 < p) (hn : 3*p ≤ N)
    (per : ∀ i, i+p ≤ N → f (i+p) = f i + A)
    (x : ℕ) (hx : 0 < x) (hxA : x ≤ A) :
    ∃ i d, 0 < d ∧ d ≤ p ∧ i+2*d ≤ N ∧
      f (i+d) = f i + x ∧ f (i+2*d) = f (i+d) + x := by
  by_cases he : x = A
  · refine ⟨0,p,hp,le_rfl,by omega,?_,?_⟩
    · rw [per 0 (by omega), he]
    · rw [show 0+2*p=0+p+p by omega, per (0+p) (by omega), he]
  have mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) : f a ≤ f b := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact le_trans (ih (by omega)) (hs b (by omega)).1
  have f1 := per 0 (by omega)
  rw [Nat.zero_add, h0, Nat.zero_add] at f1
  have f2 := per p (by omega)
  have f3 := per (p+p) (by omega)
  have fn := mono (p+p+p) N (by omega) le_rfl
  obtain ⟨g,hg⟩ := inverse_walk h0 hs
  have bound (j : ℕ) (hj : j ≤ 3*A) := hg j (by omega)
  have low (j t : ℕ) (hj : j ≤ 3*A) (ht : j ≤ f t) : g j ≤ t := by
    by_contra! h
    exact (Nat.not_lt_of_ge ht) ((bound j hj).2.2 t h)
  have gp (j : ℕ) (hj : 1 ≤ j) (h : j ≤ 2*A) : g (j+A) = g j+p := by
    have hj' := bound j (by omega)
    have hja := bound (j+A) (by omega)
    have gj := low j (p+p) (by omega) (by omega)
    have eq := per (g j) (by omega)
    have hle := low (j+A) (g j+p) (by omega) (by omega)
    have hpj : p ≤ g (j+A) := by
      by_contra! ht
      have := mono _ _ (le_of_lt ht) (show p ≤ N by omega)
      omega
    have eq' := per (g (j+A)-p) (by omega)
    rw [Nat.sub_add_cancel hpj] at eq'
    have := low j (g (j+A)-p) (by omega) (by omega)
    omega
  have flat (j t : ℕ) (hj : j+1 ≤ 3*A) (h : g j ≤ t) (h' : t < g (j+1)) : f t = j := by
    have H := bound j (by omega)
    have H' := bound (j+1) hj
    have := H'.2.2 t h'
    have := mono _ _ h (by omega)
    omega
  have strict (j k : ℕ) (h : j < k) (hk : k ≤ 3*A) : g j < g k := by
    have u := bound j (by omega)
    have v := bound k hk
    by_contra! h'
    have := mono _ _ h' u.1
    omega
  obtain ⟨j,hj,hja,down,up⟩ := crossing g A p x hx (by omega) gp
  have s := strict j (j+1) (by omega) (by omega)
  have t := strict (j+2*x) (j+2*x+1) (by omega) (by omega)
  have u := strict (j+x) (j+x+1) (by omega) (by omega)
  have v := strict j (j+x) (by omega) (by omega)
  have z := strict (j+x) (j+A) (by omega) (by omega)
  have q := gp j hj (by omega)
  have r := bound (j+2*x+1) (by omega)
  have y := bound (j+x) (by omega)
  let a := max (g j) (2*g (j+x)+1-g (j+2*x+1))
  have ha : g j ≤ a ∧ a < g (j+1) := by unfold a; omega
  have hb : g (j+2*x) ≤ 2*g (j+x)-a ∧ 2*g (j+x)-a < g (j+2*x+1) := by unfold a; omega
  have lt : a < g (j+x) := lt_of_lt_of_le ha.2 (low (j+1) (g (j+x)) (by omega) (by omega))
  have fa := flat j a (by omega) ha.1 ha.2
  have fb := flat (j+2*x) (2*g (j+x)-a) (by omega) hb.1 hb.2
  refine ⟨a,g (j+x)-a,by omega,by omega,by omega,?_,?_⟩
  · rw [show a+(g (j+x)-a)=g (j+x) by omega]; omega
  · rw [show a+2*(g (j+x)-a)=2*g (j+x)-a by omega,
        show a+(g (j+x)-a)=g (j+x) by omega]; omega
theorem slope_bound {N : ℕ} (f : ℕ → ℕ)
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (i d : ℕ) (hi : i+d ≤ N) : f i ≤ f (i+d) ∧ f (i+d) ≤ f i+d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := ih (by omega)
    have := hs (i+d) (by omega)
    change f i ≤ f (i+d+1) ∧ f (i+d+1) ≤ f i+d+1; omega

theorem finite_steps {N : ℕ} {f : ℕ → ℕ}
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (S : Set (ℕ × ℕ))
    (mem : ∀ d x, (d,x) ∈ S ↔ 0 < d ∧ ∃ i, i+2*d ≤ N ∧
      f (i+d) = f i + x ∧ f (i+2*d) = f (i+d) + x) :
    S.Finite := by
  apply ((Set.finite_Iic N).prod (Set.finite_Iic N)).subset
  rintro ⟨d,x⟩ h
  obtain ⟨_,i,hi,eq,_⟩ := (mem d x).mp h
  have := slope_bound f hs i d (by omega)
  exact ⟨show d ≤ N by omega,show x ≤ N by omega⟩

def steps (f : ℕ → ℕ) (n : ℕ) : Set (ℕ × ℕ) :=
  {z | 0 < z.1 ∧ ∃ i, i+2*z.1 ≤ n ∧ f (i+z.1) = f i+z.2 ∧ f (i+2*z.1) = f (i+z.1)+z.2}

theorem stronger_band {N p A : ℕ} {f : ℕ → ℕ} (h0 : f 0 = 0)
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (hp : 2 ≤ p) (hn : 3*p ≤ N) (major : p ≤ 2*A)
    (per : ∀ i, i+p ≤ N → f (i+p) = f i + A)
    (defect : ∃ i, i+2 ≤ N ∧ f (i+2) ≠ f i+1) :
    (p+1)/2+1 ≤ {z ∈ steps f N | z.1 ≤ p}.ncard := by
  let B := {z ∈ steps f N | z.1 ≤ p}
  have fb : B.Finite := (finite_steps hs (steps f N) (fun _ _ => Iff.rfl)).subset (fun _ h => h.1)
  let D := (↑(Finset.Icc 1 A) : Set ℕ)
  have cd : D.ncard = A := by unfold D; rw [Set.ncard_coe_finset,Nat.card_Icc]; omega
  have surj : D ⊆ Prod.snd '' B := by
    intro x hx
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hx
    obtain ⟨i,d,hd,dp,hi,e₁,e₂⟩ := period_band h0 hs (by omega) hn per x l r
    exact ⟨(d,x),⟨⟨hd,i,hi,e₁,e₂⟩,dp⟩,rfl⟩
  change _ ≤ B.ncard
  by_contra! bad
  have card := Set.ncard_le_ncard surj (fb.image _)
  have le := Set.ncard_image_le (f:=Prod.snd) fb
  have eq : D = Prod.snd '' B :=
    Set.eq_of_subset_of_ncard_le surj (by omega) (fb.image _)
  have one : Set.InjOn Prod.snd B := Set.injOn_of_ncard_image_eq (by omega) fb
  have local_pair (i : ℕ) (hi : i+2 ≤ N) (h : f (i+2) ≠ f i+1) : (1,1) ∈ B := by
    have a := hs i (by omega)
    have b := hs (i+1) (by omega)
    rw [show i+1+1=i+2 by omega] at b
    by_cases e : f (i+2) = f i
    · have hz : (1,0) ∈ B := ⟨⟨by decide,i,hi,by dsimp; omega,by dsimp; omega⟩,by exact le_trans (by decide : 1 ≤ 2) hp⟩
      have z : 0 ∈ D := eq.symm ▸ (show 0 ∈ Prod.snd '' B from ⟨_,hz,rfl⟩)
      simp [D] at z
    exact ⟨⟨by decide,i,hi,by dsimp; omega,by dsimp; omega⟩,by exact le_trans (by decide : 1 ≤ 2) hp⟩
  obtain ⟨j,hj,neq⟩ := defect
  have pair1 := local_pair j hj neq
  have pair_count (i : ℕ) (hi : i+2 ≤ N) : f i+1 ≤ f (i+2) := by
    by_contra! no
    have m := hs i (by omega)
    have r := hs (i+1) (by omega)
    rw [show i+1+1=i+2 by omega] at r
    have hz : (1,0) ∈ B := ⟨⟨by decide,i,hi,by dsimp; omega,by dsimp; omega⟩,le_trans (by decide : 1 ≤ 2) hp⟩
    have z : 0 ∈ D := by rw [eq]; exact ⟨_,hz,rfl⟩
    simp [D] at z
  have heavy (i : ℕ) (hi : i+4 ≤ N) : f i+3 ≤ f (i+4) := by
    by_contra! no
    have a := pair_count i (by omega)
    have b := pair_count (i+2) hi
    rw [show i+2+2=i+4 by omega] at b
    have hz : (2,1) ∈ B := ⟨⟨by decide,i,hi,by dsimp; omega,by dsimp; omega⟩,hp⟩
    have h := one hz pair1 rfl
    simp at h
  have roll (t : ℕ) (ht : t ≤ p) :
      f 0 + f 1 + f 2 + f 3 + 3*t ≤ f t + f (t+1) + f (t+2) + f (t+3) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have := ih (by omega)
      have := heavy t (by omega)
      rw [show t+1+1=t+2 by omega,show t+1+2=t+3 by omega,show t+1+3=t+4 by omega]
      omega
  have h := roll p le_rfl
  have h1 := per 1 (by omega)
  have h2 := per 2 (by omega)
  have h3 := per 3 (by omega)
  have h4 := per 0 (by omega)
  rw [Nat.add_comm 1] at h1
  rw [Nat.add_comm 2] at h2
  rw [Nat.add_comm 3] at h3
  rw [Nat.zero_add] at h4
  omega

theorem strict_transfer {N p A : ℕ} {f : ℕ → ℕ} (h0 : f 0 = 0)
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (hp : 2 ≤ p) (hn : 3*p ≤ N) (major : p ≤ 2*A)
    (per : ∀ i, i+p ≤ N → f (i+p) = f i + A)
    (defect : ∃ i, i+2 ≤ N ∧ f (i+2) ≠ f i+1) :
    (p+1)/2+1 + (steps f (N-2*p)).ncard ≤ (steps f N).ncard := by
  let S := steps f
  have mem (n d x : ℕ) : (d,x) ∈ S n ↔ 0 < d ∧ ∃ i, i+2*d ≤ n ∧
      f (i+d) = f i + x ∧ f (i+2*d) = f (i+d) + x := Iff.rfl
  have fin (n : ℕ) (hh : n ≤ N) : (S n).Finite :=
    finite_steps (fun i hi => hs i (by omega)) (S n) (mem n)
  let B := {z ∈ S N | z.1 ≤ p}
  have fb : B.Finite := (fin N le_rfl).subset (fun _ h => h.1)
  have card : (p+1)/2+1 ≤ B.ncard := stronger_band h0 hs hp hn major per defect
  let T := S (N-2*p)
  let lift := fun z : ℕ × ℕ => (z.1+p,z.2+A)
  have inj : Function.Injective lift := by
    rintro ⟨d,x⟩ ⟨e,y⟩ h
    simpa [lift] using h
  have sub : B ∪ lift '' T ⊆ S N := by
    rintro _ (h | ⟨⟨d,x⟩,h,rfl⟩)
    · exact h.1
    obtain ⟨hd,i,hi,e₁,e₂⟩ := (mem _ d x).mp h
    have u := per (i+d) (by omega)
    have v := per (i+2*d) (by omega)
    have z := per (i+2*d+p) (by omega)
    refine (mem N (d+p) (x+A)).mpr ⟨by omega,i,by omega,?_,?_⟩
    · rw [← Nat.add_assoc]; omega
    · rw [show i+2*(d+p)=i+2*d+p+p by omega, ← Nat.add_assoc i d p]; omega
  have dj : Disjoint B (lift '' T) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨⟨d,x⟩,hd,rfl⟩
    have hh : d+p ≤ p := h.2
    have := ((mem _ d x).mp hd).1
    omega
  have le := Set.ncard_le_ncard sub (fin N le_rfl)
  rw [Set.ncard_union_eq dj fb ((fin _ (Nat.sub_le _ _)).image _),
      Set.ncard_image_of_injective _ inj] at le
  exact le_trans (Nat.add_le_add_right card _) le

def wt (w : Word) (a : Bool) (i : ℕ) : ℕ := (w.take i).count a

theorem inc (w : Word) (a : Bool) (i : ℕ) (_ : i < w.length) :
    wt w a i ≤ wt w a (i+1) ∧ wt w a (i+1) ≤ wt w a i+1 := by
  unfold wt
  rw [List.take_add_one,List.count_append]
  cases w[i]? with
  | none => simp
  | some b => cases a <;> cases b <;> simp

theorem total (w : Word) (a : Bool) : w.count a + w.count (!a) = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.count_cons,List.count_cons,List.length_cons]
    cases a <;> cases b <;> simp only [Bool.not_true,Bool.not_false] at * <;> simp <;> omega

theorem tally {w : Word} {a : Bool} {i d x : ℕ} (hd : 0<d) (fit : i+2*d ≤ w.length)
    (u : wt w a (i+d) = wt w a i+x)
    (v : wt w a (i+2*d) = wt w a (i+d)+x) :
    ∃ z ∈ abSq w, z.length = 2*d ∧ z.count a = 2*x := by
  let s := (w.drop i).take d
  let t := (w.drop (i+d)).take d
  have eq : s++t = (w.drop i).take (2*d) := by
    unfold s t
    rw [show 2*d=d+d by omega,List.take_add,List.drop_drop]
  have sl : s.length = d := by unfold s; rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  have tl : t.length = d := by unfold t; rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  have sc : s.count a = x := by
    unfold wt at u
    rw [List.take_add,List.count_append] at u
    exact Nat.add_left_cancel u
  have tc : t.count a = x := by
    unfold wt at v
    rw [show i+2*d=i+d+d by omega,List.take_add (i:=i+d),List.count_append] at v
    exact Nat.add_left_cancel v
  have per : s.Perm t := by
    apply List.perm_iff_count.mpr
    intro b
    have := total s a
    have := total t a
    rcases (show b = a ∨ b = !a by cases a <;> cases b <;> decide) with rfl|rfl <;> omega
  refine ⟨s++t,⟨?_,joined (by omega) per⟩,?_,?_⟩
  · rw [eq]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  · rw [List.length_append,sl,tl]; omega
  · rw [List.count_append,sc,tc]; omega

theorem steps_le (w : Word) (a : Bool) : (steps (wt w a) w.length).ncard ≤ numNonequiv w := by
  let code := fun s : Multiset Bool => (s.card/2,s.count a/2)
  have sub : steps (wt w a) w.length ⊆ code '' types w := by
    rintro ⟨d,x⟩ ⟨hd,i,hi,u,v⟩
    obtain ⟨z,hz,l,c⟩ := tally (d:=d) (x:=x) hd hi u v
    exact ⟨↑z,⟨z,hz,rfl⟩,Prod.ext (by simp [code,l]) (by simp [code,c])⟩
  exact (Set.ncard_le_ncard sub ((types_finite w).image _)).trans
    (Set.ncard_image_le (types_finite w))

theorem embed {w : Word} (a : Bool) {n : ℕ} (hn : n ≤ w.length)
    {s : Word} (hs : s ∈ abSq (w.take n)) :
    ∃ d x, (d,x) ∈ steps (wt w a) n ∧ s.length=2*d ∧ s.count a=2*x := by
  obtain ⟨⟨u,t,h⟩,d,hd,sl,perm⟩ := hs
  have ll := congrArg List.length h
  simp only [List.length_append,List.length_take,Nat.min_eq_left hn] at ll
  have hw : w = u ++ s ++ (t ++ w.drop n) := by
    rw [←List.append_assoc, h, List.take_append_drop]
  have b : wt w a u.length = u.count a := by
    unfold wt
    conv => lhs; rw [hw,List.append_assoc,List.take_left]
  have c : wt w a (u.length+d) = u.count a+(s.take d).count a := by
    unfold wt
    rw [hw,List.append_assoc,List.take_add,List.take_left,List.drop_left,
      List.take_append_of_le_length (by omega), List.count_append]
  have e : wt w a (u.length+2*d) = u.count a+s.count a := by
    unfold wt
    rw [hw,←sl,← List.length_append,List.take_left,List.count_append]
  have sc : s.count a = 2*(s.take d).count a := by
    have := perm.count_eq a
    have eq := List.count_append (l₁:=s.take d) (l₂:=s.drop d) (a:=a)
    rw [List.take_append_drop] at eq
    omega
  refine ⟨d,(s.take d).count a,⟨hd,u.length,?_,?_,?_⟩,sl,sc⟩ <;> dsimp <;> omega

theorem prefix_le (w : Word) (a : Bool) (n : ℕ) (hn : n ≤ w.length) :
    numNonequiv (w.take n) ≤ (steps (wt w a) n).ncard := by
  let code := fun s : Multiset Bool => (s.card/2,s.count a/2)
  have fin := finite_steps (N:=n) (f:=wt w a) (fun i h => inc w a i (by omega))
    (steps (wt w a) n) (fun _ _ => Iff.rfl)
  apply Set.ncard_le_ncard_of_injOn code _ _ fin
  · rintro _ ⟨s,hs,rfl⟩
    obtain ⟨d,x,h,l,c⟩ := embed a hn hs
    simpa [code,l,c] using h
  · rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ eq
    obtain ⟨d,x,_,l,c⟩ := embed a hn hs
    obtain ⟨e,y,_,r,b⟩ := embed a hn ht
    simp [code,l,c,r,b] at eq
    apply Multiset.coe_eq_coe.mpr
    apply List.perm_iff_count.mpr
    intro z
    have := total s a
    have := total t a
    rcases (show z = a ∨ z = !a by cases a <;> cases z <;> decide) with rfl|rfl <;> omega

/-- All p-letter windows have the same counts. Subtract consecutive windows
to recover the usual definition that letters p places apart agree. -/
def cyclic (w : Word) (p : ℕ) : Prop :=
  ∀ a : Bool, ∀ i : ℕ, i+p ≤ w.length → wt w a (i+p) = wt w a i + wt w a p

theorem periodic_gain {w : Word} {p : ℕ} (hp : 2 ≤ p) (hn : 3*p ≤ w.length)
    (per : cyclic w p) (na : ¬ alt w) :
    (p+1)/2+1 + numNonequiv (w.take (w.length-2*p)) ≤ numNonequiv w := by
  obtain ⟨a,maj⟩ : ∃ a, p ≤ 2*wt w a p := by
    have t := total (w.take p) false
    rw [List.length_take,Nat.min_eq_left (by omega)] at t
    change wt w false p + wt w true p = p at t
    by_cases h : p ≤ 2*wt w false p
    · exact ⟨false,h⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,u,t,hw⟩ := double_of_break na
  have defect : ∃ i, i+2 ≤ w.length ∧ wt w a (i+2) ≠ wt w a i+1 := by
    refine ⟨u.length,?_,?_⟩
    · have := congrArg List.length hw
      simp only [List.length_append,List.length_cons,List.length_nil] at this
      omega
    · unfold wt
      rw [←hw,List.append_assoc,List.take_add,List.take_left,List.drop_left,List.count_append]
      cases a <;> cases b <;> simp
  have gain := strict_transfer (f:=wt w a) (A:=wt w a p) rfl (inc w a) hp hn maj (per a) defect
  have le := prefix_le w a (w.length-2*p) (Nat.sub_le _ _)
  exact le_trans (Nat.add_le_add_left le _) (gain.trans (steps_le w a))

theorem alternating_pairs (a : Bool) (k : ℕ) : k ≤ numNonequiv (pair a (2*k)) := by
  let D := (↑(Finset.Icc 1 k) : Set ℕ)
  have cd : D.ncard = k := by unfold D; rw [Set.ncard_coe_finset,Nat.card_Icc]; omega
  let f := fun m : Multiset Bool => m.card/4
  have cover : D ⊆ f '' types (pair a (2*k)) := by
    intro d hd
    obtain ⟨x,y⟩ := Finset.mem_Icc.mp hd
    have hi : pair a d ++ pair a d <:+: pair a (2*k) := by
      refine ⟨[],pair a (2*k-(d+d)),?_⟩
      rw [List.nil_append,←pair_add,←pair_add]; congr 1; omega
    refine ⟨↑(pair a d ++ pair a d),⟨_,⟨hi,joined ?_ (.refl _)⟩,rfl⟩,?_⟩
    · rw [plen]; omega
    · simp only [f,Multiset.coe_card,List.length_append,plen]; omega
  conv => lhs; rw [←cd]
  exact le_trans (Set.ncard_le_ncard cover ((types_finite _).image f))
    (Set.ncard_image_le (types_finite _))

theorem extend_zig (a b : Bool) (j : ℕ) :
    j+1 ≤ numNonequiv (zig a (2*j+1) ++ [b]) := by
  by_cases e : b = a
  · subst b
    have hi : zig a (2*j) <:+: (zig a (2*j+1) ++ [a]) := by
      exact ⟨[],[!a,a,a],by simp only [zig,pair_add,List.nil_append,List.append_assoc]; rfl⟩
    have na : ¬alt (zig a (2*j+1) ++ [a]) := by
      intro h
      have hh : [a,a] <:+: (zig a (2*j+1) ++ [a]) :=
        ⟨pair a (2*j+1),[],by simp [zig]⟩
      exact List.isChain_pair.mp (List.IsChain.infix h hh) rfl
    have := long_alt (by omega) hi na
    omega
  · have eq : b = !a := by cases a <;> cases b <;> simp_all
    rw [eq,show zig a (2*j+1) ++ [!a] = pair a (2*(j+1)) by
      rw [show 2*(j+1)=2*j+1+1 by omega,pair_add a (2*j+1),zig,List.append_assoc]; rfl]
    exact alternating_pairs a (j+1)

theorem extend_center (a b : Bool) (j : ℕ) :
    j+1 ≤ numNonequiv (center a (2*j+1) ++ [b]) := by
  by_cases e : b = a
  · subst b
    have hi : R a (2*j+2) <:+: center a (2*j+1) ++ [a] := by
      refine ⟨R a (2*j+1) ++ [!a],[],?_⟩
      rw [List.append_nil,center,List.append_assoc _ (List.replicate _ _) [a]]
      unfold R
      rw [show 2*j+2=2*j+1+1 by omega,List.replicate_add (2*j+1) 1]
      rfl
    have h := two_pure_runs a (s:=0) hi ⟨[],center a (2*j+1) ++ [a],by simp⟩
    omega
  · have eq : b = !a := by cases a <;> cases b <;> simp_all
    rw [eq]
    have h := two_marks (j:=j) (w:=center a (2*j+1) ++ [!a]) a
      (c:=2*j+1) le_rfl ⟨[],[],by simp [center,R]⟩
    omega

/-- The classification at a single index j already forces the lower bound
at every length at least 4j+4. -/
theorem extend_bound {j : ℕ} {v : Word} (none : ∀ x, ¬ candidate j x)
    (len : 4*j+4 ≤ v.length) : j+1 ≤ numNonequiv v := by
  let x := v.take (4*j+3)
  have lx : x.length = 4*j+3 := by rw [show x=v.take _ from rfl,List.length_take]; omega
  let b := v[4*j+3]'(by omega)
  have hv : x ++ [b] <:+: v := by
    have eq : v.take (4*j+3+1) = x ++ [b] := by
      rw [List.take_add_one,List.getElem?_eq_getElem (by omega)]; rfl
    rw [←eq]
    exact (List.take_prefix _ _).isInfix
  apply le_trans _ (mono hv)
  by_contra! low
  have hc : numNonequiv x ≤ j :=
    (mono (u:=x) (v:=x++[b]) ⟨[],[b],by simp⟩).trans (by omega)
  by_cases hm : mixed x
  · have ha : alt x := by
      by_contra h
      exact none x ⟨lx,hc,hm,h⟩
    obtain ⟨a,e⟩ := zig_prefix (r:=2*j+1) (by omega) ha
    rw [e] at low
    exact (Nat.not_le_of_lt low) (extend_zig a b j)
  · obtain ⟨a,e⟩ := AbelianUnaryCenter.centered_of_all_unary lx hc hm
    rw [e] at low
    exact (Nat.not_le_of_lt low) (extend_center a b j)

def mt (w : Word) := {s ∈ types w | false ∈ s ∧ true ∈ s}
noncomputable def mcount (w : Word) := (mt w).ncard

theorem mf (w : Word) : (mt w).Finite := (types_finite w).subset (fun _ h => h.1)

theorem pos_m {w : Word} (hm : mixed w) : 1 ≤ mcount w := by
  obtain ⟨s,hs,hf,ht⟩ := hm
  exact (Set.ncard_pos (mf w)).mpr ⟨↑s,⟨s,hs,rfl⟩,hf,ht⟩

theorem rev_m (w : Word) : mcount w.reverse ≤ mcount w := by
  apply Set.ncard_le_ncard _ (mf w)
  rintro _ ⟨⟨s,⟨hs,hq⟩,rfl⟩,h⟩
  have hi := hs.reverse
  rw [List.reverse_reverse] at hi
  exact ⟨⟨s.reverse,⟨hi,reverse_square hq⟩,Multiset.coe_eq_coe.mpr (List.reverse_perm s)⟩,h⟩

theorem budget {w : Word} (a : Bool) {r s : ℕ}
    (hr : R a r <:+: w) (hs : R (!a) s <:+: w) :
    r/2 + s/2 + mcount w ≤ numNonequiv w := by
  classical
  let t (i : ℕ) := if i < r/2 then Multiset.replicate (2*(i+1)) a
    else Multiset.replicate (2*(i-r/2+1)) (!a)
  let I := Finset.range (r/2+s/2)
  have ing (i : ℕ) (hi : i∈I) : t i ∈ types w := by
    have hu : i < r/2+s/2 := Finset.mem_range.mp hi
    by_cases hh : i < r/2
    · simp only [t, if_pos hh]
      exact replicate_square_mem (i:=i+1) a hr (by omega) (by omega)
    · simp only [t, if_neg hh]
      exact replicate_square_mem (i:=i-r/2+1) (!a) hs (by omega) (by omega)
  have hinj : Set.InjOn t (I : Set ℕ) := by
    intro i _ j _ he
    have hv := congrArg (Multiset.count a) he
    have hc := congrArg Multiset.card he
    have hna : (!a) ≠ a := by cases a <;> decide
    by_cases hi : i < r/2 <;> by_cases hj : j < r/2 <;>
      simp only [t,hi,hj,if_true,if_false,Multiset.count_replicate,
        if_neg hna,Multiset.card_replicate] at hv hc <;> omega
  have hind : ((I.image t : Finset _) : Set _) ⊆ types w \ mt w := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨ing i hi,?_⟩
    rintro ⟨_,h1,h2⟩
    unfold t at h1 h2
    cases a <;> split at h1 <;> simp_all [Multiset.mem_replicate]

  have bound := Set.ncard_le_ncard hind ((types_finite w).subset Set.sdiff_subset)
  rw [Set.ncard_coe_finset, Finset.card_image_iff.mpr hinj, Finset.card_range,
    Set.ncard_sdiff (show mt w ⊆ types w from fun _ h => h.1) (mf w)] at bound
  have := Set.ncard_le_ncard (show mt w ⊆ types w from fun _ h => h.1) (types_finite w)
  change _ + (mt w).ncard ≤ (types w).ncard
  omega

def row (a : Bool) (x y z t u : ℕ) := R a x ++ R (!a) y ++ R a z ++ R (!a) t ++ R a u

/-- Shortening the first and last blocks of a four-block factor. -/
def fourB (a : Bool) (x y z t : ℕ) := R a x ++ R (!a) y ++ R a z ++ R (!a) t

theorem trimB {a : Bool} {x y z t p q : ℕ} (hx : p≤x) (ht : q≤t) :
    fourB a p y z q <:+: fourB a x y z t := by
  refine ⟨R a (x-p), R (!a) (t-q), ?_⟩
  have ha : R a (x-p) ++ R a p = R a x := by rw [← List.replicate_add]; congr 1; omega
  have hb : R (!a) q ++ R (!a) (t-q) = R (!a) t := by rw [← List.replicate_add]; congr 1; omega
  simpa only [fourB,List.append_assoc] using
    congrArg₂ (fun left right => left ++ R (!a) y ++ R a z ++ right) ha hb

private theorem balancedB {a : Bool} {z y e : ℕ} (hy : 0<y) (he : e ≤ y) (p : y%2=e%2)
    (hz : 0<z) : IsAbSq (fourB a z y z e) := by
  let h := (y-e)/2
  let b := !a
  let s := R a z ++ R b (h+e)
  let v := R b h ++ R a z ++ R b e
  have sy : y = (h+e)+h := by dsimp [h]; omega
  have rep : R (!a) y = R (!a) (h+e) ++ R (!a) h := by
    change List.replicate y (!a) = List.replicate (h+e) (!a) ++ List.replicate h (!a)
    rw [←List.replicate_add,sy]
  have eq : fourB a z y z e = s ++ v := by
    rw [fourB,rep]
    simp only [s,v,b,List.append_assoc]
  rw [eq]
  apply joined
  · simp only [s,R,List.length_append,List.length_replicate]; omega
  · apply List.perm_iff_count.mpr
    intro c
    simp only [s,v,R,List.count_append,List.count_replicate]
    split_ifs <;> omega

theorem witnessB {w : Word} {a : Bool} {z y e : ℕ} (hy : 0<y) (he : e ≤ y)
    (p : y%2=e%2) (hz : 0<z) (hi : fourB a z y z e <:+: w) :
    ↑(fourB a z y z e) ∈ mt w := by
  refine ⟨⟨_,⟨hi,balancedB hy he p hz⟩,rfl⟩,?_⟩
  cases a <;> simp [fourB,R,hy.ne',hz.ne']

def coord (a : Bool) (s : Multiset Bool) := s.count a / 2

theorem coverB {w : Word} {a : Bool} {x y z t u : ℕ}
    (hi : row a x y z t u <:+: w) (ht : 0<t) (hle : t≤y) (hz : 0<z) :
    (↑(Finset.Icc ((z+1)/2) ((z+min z u)/2)) : Set ℕ) ⊆ coord a '' mt w := by
  intro d hd
  obtain ⟨l,r⟩ := Finset.mem_Icc.mp hd
  let e := 2*d-z
  have sub : fourB (!a) y z t u <:+: w :=
    List.IsInfix.trans ⟨R a x,[],by simp [fourB,row]⟩ hi
  have trim := (trimB (a:=!a) (y:=z) (z:=t) hle (show e≤u by unfold e; omega)).trans sub
  refine ⟨_,witnessB hz (by unfold e; omega) (by unfold e; omega) ht trim,?_⟩
  cases a <;> simp [coord,fourB,R,List.count_replicate,e] <;> omega

theorem side_aux {w : Word} {a : Bool} {x y z t u A m : ℕ}
    (hi : row a x y z t u <:+: w) (ht : 0<t) (hle : t≤y) (hz : 0<z)
    (hx : x ≤ A) (hz' : z ≤ A) (hu : u ≤ A) (hm : mcount w ≤ m) (mp : 0 < m) :
    x+z+u < 2*A+2*m := by
  let D := (↑(Finset.Icc ((z+1)/2) ((z+min z u)/2)) : Set ℕ)
  have card : D.ncard = (z+min z u)/2 + 1 - (z+1)/2 := by
    unfold D; rw [Set.ncard_coe_finset,Nat.card_Icc]
  have sub : D ⊆ coord a '' mt w := coverB hi ht hle hz
  have bound : (coord a '' mt w).ncard ≤ m := (Set.ncard_image_le (mf w)).trans hm
  have le := (Set.ncard_le_ncard sub ((mf w).image _)).trans bound
  by_contra! large
  have smaller : u < z := by omega
  have eq : D = coord a '' mt w :=
    Set.eq_of_subset_of_ncard_le sub (by omega) ((mf w).image _)
  have sub' : fourB a x y z t <:+: w := List.IsInfix.trans ⟨[],R a u,by simp [row,fourB]⟩ hi
  have trim := (trimB (a:=a) (y:=y) (z:=z) (show z≤x by omega)
    (show y%2≤t by omega)).trans sub'
  have mem : z ∈ D := by
    rw [eq]
    refine ⟨_,witnessB (by omega) (by omega) (by omega) hz trim,?_⟩
    cases a <;> simp [coord,fourB,R,List.count_replicate] <;> omega
  have := Finset.mem_Icc.mp mem
  omega

theorem side {w : Word} {a : Bool} {x y z t u A m : ℕ}
    (hi : row a x y z t u <:+: w)
    (cap : ∀ i, R a i <:+: w → i ≤ A) (hm : mcount w ≤ m) (mp : 0 < m) :
    x+z+u < 2*A+2*m := by
  have hx := cap x (List.IsInfix.trans ⟨[],R (!a) y ++ R a z ++ R (!a) t ++ R a u,
    by simp [row]⟩ hi)
  have hu := cap u (List.IsInfix.trans ⟨fourB a x y z t,[],by simp [row,fourB]⟩ hi)
  have hz := cap z (List.IsInfix.trans ⟨R a x ++ R (!a) y,R (!a) t ++ R a u,by simp [row]⟩ hi)
  by_cases ey : y = 0
  · have := cap (x+z) (List.IsInfix.trans ⟨[],R (!a) t ++ R a u,
      by simp [row,ey,R,List.replicate_add,-List.replicate_append_replicate]⟩ hi)
    omega
  by_cases et : t = 0
  · have := cap (z+u) (List.IsInfix.trans ⟨R a x ++ R (!a) y,[],
      by simp [row,et,R,List.replicate_add,-List.replicate_append_replicate]⟩ hi)
    omega
  by_cases ez : z = 0
  · omega
  by_cases e : t ≤ y
  · exact side_aux hi (by omega) e (by omega) hx hz hu hm mp
  have hr : row a u t z y x <:+: w.reverse := by simpa [row,R] using hi.reverse
  have := side_aux hr (by omega) (by omega) (by omega) hu hz hx ((rev_m w).trans hm) mp
  omega

theorem maximum_run (w : Word) (a : Bool) :
    ∃ i : ℕ, R a i <:+: w ∧ ∀ j, R a j <:+: w → j ≤ i := by
  classical
  let S := (Finset.range (w.length+1)).filter (fun i => R a i <:+: w)
  have ne : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    ⟨[],w,by simp [R]⟩⟩⟩
  refine ⟨S.max' ne,(Finset.mem_filter.mp (Finset.max'_mem S ne)).2,?_⟩
  intro j hj
  have le := hj.length_le
  rw [R,List.length_replicate] at le
  exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hj⟩)

def six (w : Word) : Prop :=
  ∃ (a : Bool) (x y z t u v : ℕ), w = row a x y z t u ++ R (!a) v

/-- All words formed from at most six constant blocks, including empty
blocks at either end, satisfy a strict bound if a mixed square occurs. -/
theorem six_bound {w : Word} (h : six w) (hm : mixed w) :
    w.length ≤ 4*numNonequiv w + 2 := by
  obtain ⟨a,x,y,z,t,u,v,e⟩ := h
  obtain ⟨A,ha,ca⟩ := maximum_run w a
  obtain ⟨B,hb,cb⟩ := maximum_run w (!a)
  have l := budget a ha hb
  have L : row a x y z t u <:+: w := ⟨[],R (!a) v,by simp [e]⟩
  have R' : row (!a) y z t u v <:+: w := ⟨R a x,[],by simp [e,row]⟩
  have l1 := side L ca le_rfl (pos_m hm)
  have l2 := side R' cb le_rfl (pos_m hm)
  have len := congrArg List.length e
  simp only [row,R,List.length_append,List.length_replicate] at len
  omega

/-- Both lower bounds for words with at most six runs. -/
theorem six_lower {w : Word} (h : six w) :
    w.length/4 ≤ numNonequiv w ∧ w.length/4 ≤ numDistinct w := by
  suffices low : w.length/4 ≤ numNonequiv w from
    ⟨low,low.trans (Set.ncard_image_le (squareSet_finite w))⟩
  by_cases hm : mixed w
  · have := six_bound h hm
    omega
  by_cases small : w.length < 4
  · omega
  let j := w.length/4-1
  have len : 4*j+4 ≤ w.length := by unfold j; omega
  let x := w.take (4*j+3)
  have lx : x.length = 4*j+3 := by unfold x; rw [List.length_take]; omega
  let b := w[4*j+3]'(by omega)
  have hv : x ++ [b] <:+: w := by
    have eq : w.take (4*j+3+1) = x ++ [b] := by
      rw [List.take_add_one,List.getElem?_eq_getElem (by omega)]; rfl
    rw [←eq]
    exact (List.take_prefix _ _).isInfix
  have sub : x <:+: w := (List.take_prefix _ _).isInfix
  have unmixed : ¬mixed x := by
    rintro ⟨u,⟨hi,hs⟩,hf,ht⟩
    exact hm ⟨u,⟨hi.trans sub,hs⟩,hf,ht⟩
  by_contra! low
  have hc : numNonequiv x ≤ j := (mono sub).trans (by unfold j; omega)
  obtain ⟨a,e⟩ := AbelianUnaryCenter.centered_of_all_unary lx hc unmixed
  have hi := mono hv
  rw [e] at hi
  have le := (extend_center a b j).trans hi
  unfold j at le
  omega

def shortPeriodsExcluded (k : ℕ) (w : Word) : Prop :=
  ∀ (v : Word) (p : ℕ), v <:+: w → 2 ≤ p → 3*p ≤ v.length →
    (w.length ≤ v.length + 3 + 2*(p%2) ∨
     (w.length ≤ v.length + 4 + 2*(p%2) ∧ p + p%2 + 2 ≤ k)) →
    ¬ cyclic v p

theorem forbid_period {k : ℕ} {w : Word} (h : candidate k w) (q : dense k w)
    (minimal : ∀ j, j < k → ∀ v, ¬ candidate j v) : shortPeriodsExcluded k w := by
  obtain ⟨hl,hc,hm,ha⟩ := h
  have two := at_least_two ha hm
  intro v p hv hp hn near per
  have nv : ¬ alt v := by
    intro av
    let j := (k+1)/2
    have long : 4*j+1 ≤ v.length := by unfold j; omega
    have hx : v.take (4*j+1) <:+: v := (List.take_prefix _ _).isInfix
    have lx : (v.take (4*j+1)).length = 2*(2*j)+1 := by rw [List.length_take]; omega
    obtain ⟨a,e⟩ := zig_prefix lx (List.IsChain.infix av hx)
    rw [e] at hx
    have := long_alt (by omega) (hx.trans hv) ha
    unfold j at this
    omega
  have g := (periodic_gain hp hn per nv).trans ((mono hv).trans hc)
  let j := k-(p+1)/2-1
  have hj : j < k := by unfold j; omega
  let x := v.take (v.length-2*p)
  have lx : x.length = v.length-2*p := by
    simp only [x,List.length_take,Nat.min_eq_left (Nat.sub_le _ _)]
  have lower : j+1 ≤ numNonequiv x := by
    rcases near with l|⟨l,b⟩
    · exact extend_bound (minimal j hj) (by unfold j; omega)
    · exact q j x hj (by unfold j; omega) ((List.take_prefix _ _).isInfix.trans hv)
        (by unfold j; omega)
  change (p+1)/2+1+numNonequiv x ≤ k at g
  unfold j at lower
  omega

def critical (k : ℕ) (w : Word) : Prop :=
  2 ≤ k ∧ w.length = 4*k+3 ∧ numNonequiv w = k ∧ mixed w ∧ ¬ alt w ∧
    dense k w ∧
    (∀ v : Word, v <:+: w → w.length ≤ v.length+4 → types v = types w) ∧
    shortPeriodsExcluded k w ∧ ¬ six w

theorem obstruction (ex : ∃ k w, candidate k w) : ∃ k w, critical k w := by
  classical
  let k := Nat.find ex
  obtain ⟨w,hw⟩ := Nat.find_spec ex
  have minimal (j : ℕ) (hj : j < k) (v : Word) : ¬ candidate j v :=
    fun h => Nat.find_min ex hj ⟨v,h⟩
  have q := local_bound hw minimal
  have eq := stable hw q
  refine ⟨k,w,(at_least_two hw.2.2.2 hw.2.2.1).trans hw.2.1,hw.1,eq.1,hw.2.2.1,
    hw.2.2.2,q,eq.2,forbid_period hw q minimal,?_⟩
  intro sixw
  have le := six_bound sixw hw.2.2.1
  have len := hw.1
  have card := eq.1
  omega

theorem critical_iff : (∃ k w, critical k w) ↔ ∃ k w, candidate k w := by
  refine ⟨?_,obstruction⟩
  rintro ⟨k,w,_,l,c,m,h,_⟩
  refine ⟨k,w,l,c.le,m,h⟩

/-- Conclusion of the mixed branch of the project classification. -/
theorem classification (h : ∀ k w, ¬ critical k w) :
    ∀ (k : ℕ) (w : List Bool), w.length = 4*k+3 → numNonequiv w = k →
    (∃ u ∈ abSq w, false ∈ u ∧ true ∈ u) →
    ∃ a : Bool, w = (List.replicate (2*k+1) [a,!a]).flatten ++ [a] := by
  intro k w hl hc hm
  apply zig_prefix (r:=2*k+1) (by omega)
  by_contra hn
  obtain ⟨j,v,hv⟩ := obstruction ⟨k,w,hl,hc.le,hm,hn⟩
  exact h j v hv

theorem lower (h : ∀ k w, ¬ critical k w) (w : Word) : w.length/4 ≤ numNonequiv w := by
  have none (j : ℕ) (v : Word) : ¬ candidate j v := by
    intro bad
    obtain ⟨i,x,hx⟩ := obstruction ⟨j,v,bad⟩
    exact h i x hx
  by_cases small : w.length < 4
  · omega
  have := extend_bound (v:=w) (none (w.length/4-1)) (by omega)
  omega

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

theorem criterion (h : ∀ k w, ¬ critical k w) :
    ∀ n : ℕ, 1 ≤ n → minDistinct n = n / 4 ∧ minNonequiv n = n / 4 := by
  intro n hn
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
    exact (lower h w).trans (Set.ncard_image_le finite)
  exact ⟨le_antisymm high.1 (minimum numDistinct low),
    le_antisymm high.2 (minimum numNonequiv (lower h))⟩

end Extremal
