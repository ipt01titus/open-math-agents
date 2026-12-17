import A268084Seven

/-!
# A268084. Full half-length bound for doubled words with at most six runs

Double every letter of v into two copies to form D(v). In D(v), all even
prefixes are in the even-even parity class. The parity conjecture therefore
predicts T(D(v)) ≥ |v|, where T counts anagram types of abelian squares.

The theorem Extremal.Doubled.six_lower proves this for any v with at most six
runs, without bounding run lengths. The more general two_factors applies in
any binary word containing two suitable five-run factors at arbitrary positions.

A run of the first letter contributes the pure types. Two horizontal segments
together contribute the rest of the required count and two extra units. For
the other letter, use vertical segments and the analogous estimate. The two
pairs can share at most four types. The definition paid allows fewer segments
for shorter patterns, with one extra unit per segment used.

The general conjecture remains open in this work.
-/

namespace Extremal.Doubled
open OMA.S_oeis_a268084 AbelianSquareObstruction

/-- Together with a pure run, some mixed types on at most two lines cover
a target n. One extra type is required for each line used. -/
def paid (w : Word) (a : Bool) (n : ℕ) : Prop :=
  ∃ (i : ℕ) (S : Set (Multiset Bool)) (L : Set ℕ), R a (2*i) <:+: w ∧
    S ⊆ mt w ∧ L.Finite ∧ L.ncard ≤ 2 ∧
    (∀ v ∈ S, v.count (!a) ∈ L) ∧ n + L.ncard ≤ i + S.ncard

theorem combine {w : Word} {a : Bool} {m n : ℕ}
    (ha : paid w a m) (hb : paid w (!a) n) : m+n ≤ numNonequiv w := by
  obtain ⟨i,S,L,ri,sw,fl,ll,sl,ls⟩ := ha
  obtain ⟨j,T,K,rj,tw,fk,lk,tk,lt⟩ := hb
  have fs := (mf w).subset sw
  have ft := (mf w).subset tw
  have h : (S ∩ T).ncard ≤ (L ×ˢ K).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun s => (s.count (!a),s.count a)) ?_ ?_ (fl.prod fk)
    · rintro s ⟨x,y⟩
      exact ⟨sl _ x, by simpa using tk s y⟩
    · intro s _ t _ e
      have a1 : s.count (!a) = t.count (!a) := congrArg Prod.fst e
      have a2 : s.count a = t.count a := congrArg Prod.snd e
      apply Multiset.ext.mpr
      intro b
      rcases (show b = a ∨ b = !a by cases a <;> cases b <;> decide) with rfl|rfl
      · exact a2
      · exact a1
  rw [Set.ncard_prod] at h
  have le : (S ∩ T).ncard ≤ L.ncard + K.ncard := by
    rcases (show L.ncard = 0 ∨ L.ncard = 1 ∨ L.ncard = 2 by omega) with x|x|x <;>
      rw [x] at h <;> omega
  have h1 := Set.ncard_union_add_ncard_inter S T fs ft
  have h2 : (S ∪ T).ncard ≤ mcount w := Set.ncard_le_ncard (Set.union_subset sw tw) (mf w)
  have h3 := budget a ri rj
  omega

theorem pure {w : Word} {a : Bool} {n : ℕ} (h : R a (2*n) <:+: w) : paid w a n :=
  ⟨n,∅,∅,h,Set.empty_subset _,Set.finite_empty,by simp,by simp,by simp⟩

theorem one {w : Word} {a : Bool} {i n b l h : ℕ}
    (r : R a (2*i) <:+: w) (s : segment w a b l h)
    (enough : n+1 ≤ i+(h+1-l)) : paid w a n := by
  refine ⟨i,lineSet w a b l h,{2*b},r,ls_sub,Set.finite_singleton _,by simp,?_,?_⟩
  · intro v hv
    exact hv.2.1
  · rw [Set.ncard_singleton]
    exact enough.trans (Nat.add_le_add_left s.size _)

theorem two {w : Word} {a : Bool} {i n b l h c u v : ℕ}
    (r : R a (2*i) <:+: w) (s : segment w a b l h)
    (t : segment w a c u v) (ne : b ≠ c)
    (enough : n+2 ≤ i+(h+1-l)+(v+1-u)) : paid w a n := by
  have dj : Disjoint (lineSet w a b l h) (lineSet w a c u v) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_,x,_⟩ ⟨_,y,_⟩
    omega
  have pairs : ({2*b,2*c} : Set ℕ).ncard = 2 := Set.ncard_pair (by omega)
  refine ⟨i,lineSet w a b l h ∪ lineSet w a c u v,{2*b,2*c},r,
    Set.union_subset ls_sub ls_sub,(Set.finite_singleton _).insert _,pairs.le,?_,?_⟩
  · rintro _ (x|x)
    · exact .inl x.2.1
    · exact .inr x.2.1
  · rw [pairs,Set.ncard_union_eq dj (ls_fin ..) (ls_fin ..)]
    have := s.size
    have := t.size
    omega

abbrev rr (a : Bool) (n : ℕ) := R a (2*n)

theorem split (a : Bool) (x y : ℕ) : rr a (x+y) = rr a x ++ rr a y := by
  simp only [rr,R,Nat.mul_add,List.replicate_add]

theorem local_line {a : Bool} {x y z : ℕ} {w : Word}
    (h : rr a x ++ rr (!a) y ++ rr a z <:+: w) (pos : 0 < y) :
    segment w a y 1 (2*min x z) := by
  have sub : frame a (2*x) 0 (2*z) (R (!a) y) (R (!a) y) <:+: w := by
    have e : rr (!a) y = R (!a) y ++ R (!a) y := by unfold rr R; rw [←List.replicate_add]; congr 1; omega
    rw [e] at h
    simpa [frame,rr,R] using h
  apply span (x:=0) (y:=0) sub
  all_goals first | omega | cases a <;> simp [R,List.count_replicate]

theorem three {a : Bool} {x y z : ℕ} {w : Word}
    (h : rr a x ++ rr (!a) y ++ rr a z <:+: w) : paid w a (x+z) := by
  by_cases by0 : y = 0
  · apply pure
    rw [show R a (2*(x+z)) = rr a x ++ rr a z from split a x z]
    simpa [by0,rr,R] using h
  have r : rr a (max x z) <:+: w := by
    apply List.IsInfix.trans _ h
    rcases le_total x z with le|le
    · rw [max_eq_right le]
      exact ⟨rr a x ++ rr (!a) y,[],by simp⟩
    · rw [max_eq_left le]
      exact ⟨[],rr (!a) y ++ rr a z,by simp⟩
  by_cases null : min x z = 0
  · rw [show x+z=max x z by omega]
    exact pure r
  exact one r (local_line h (by omega)) (by omega)

def five (a : Bool) (x y z u v : ℕ) :=
  rr a x ++ rr (!a) y ++ rr a z ++ rr (!a) u ++ rr a v

/-- Cut inside one of the two runs of the other letter. Keeping both of
these runs fixes the other half-count at y+u. The z-run is wholly inside
one half. Which half contains it depends on whether y or u is larger. -/
theorem bridge {a : Bool} {x y z u v : ℕ} {w : Word}
    (h : five a x y z u v <:+: w) (mid : 0 < z) (pos : 0 < y+u) :
    segment w a (y+u) (2*z) (2*min x v) := by
  rcases le_total u y with hy|hy
  · have sub : frame a (2*x) 0 (2*v) (R (!a) (y+u))
        (R (!a) (y-u) ++ rr a z ++ rr (!a) u) <:+: w := by
      have cut : rr (!a) y = R (!a) (y+u) ++ R (!a) (y-u) := by
        unfold rr R; rw [←List.replicate_add]; congr 1; omega
      rw [five,cut] at h
      simpa only [frame,rr,R,List.replicate_zero,List.nil_append,List.append_nil,List.append_assoc] using h
    apply span (x:=0) (y:=2*z) sub
    all_goals first | omega | cases a <;> simp [R,rr,List.count_replicate] <;> omega
  · have sub : frame a (2*x) 0 (2*v)
        (rr (!a) y ++ rr a z ++ R (!a) (u-y)) (R (!a) (y+u)) <:+: w := by
      have cut : rr (!a) u = R (!a) (u-y) ++ R (!a) (y+u) := by
        unfold rr R; rw [←List.replicate_add]; congr 1; omega
      rw [five,cut] at h
      simpa only [frame,rr,R,List.replicate_zero,List.nil_append,List.append_nil,List.append_assoc] using h
    apply span (x:=2*z) (y:=0) sub
    all_goals first | omega | cases a <;> simp [R,rr,List.count_replicate] <;> omega

theorem equal_bridge {a : Bool} {x y z v : ℕ} {w : Word}
    (h : five a x y z y v <:+: w) (mid : 0 < z) (pos : 0 < y) :
    segment w a (2*y) z (2*min x v+z) := by
  have sub : frame a (2*x) (2*z) (2*v) (rr (!a) y) (rr (!a) y) <:+: w := h
  apply span (x:=0) (y:=0) sub
  all_goals first | omega | cases a <;> simp [R,rr,List.count_replicate]

/-- The three same-letter runs can be charged at full compressed length.
The extra two units cover the two lines even when their use is not disjoint
from the counting argument for the other letter. -/
theorem five_paid {a : Bool} {x y z u v : ℕ} {w : Word}
    (h : five a x y z u v <:+: w) : paid w a (x+z+v) := by
  by_cases y0 : y = 0
  · apply three (y:=u)
    rw [show rr a (x+z) = _ from split a x z]
    simpa [five,y0,rr,R] using h
  by_cases u0 : u = 0
  · rw [Nat.add_assoc]
    apply three (y:=y)
    rw [show rr a (z+v) = _ from split a z v]
    simpa [five,u0,rr,R] using h
  by_cases z0 : z = 0
  · rw [z0,Nat.add_zero]
    apply three (y:=y+u)
    rw [split]
    simpa [five,z0,rr,R] using h
  have left : rr a x ++ rr (!a) y ++ rr a z <:+: w :=
    List.IsInfix.trans ⟨[],rr (!a) u ++ rr a v,by simp [five]⟩ h
  have right : rr a z ++ rr (!a) u ++ rr a v <:+: w :=
    List.IsInfix.trans ⟨rr a x ++ rr (!a) y,[],by simp [five]⟩ h
  by_cases x0 : x = 0
  · rw [x0,Nat.zero_add]
    exact three right
  by_cases v0 : v = 0
  · rw [v0,Nat.add_zero]
    exact three left
  have cap : rr a (max (max x z) v) <:+: w := by
    rcases le_total (max x z) v with le|le
    · rw [max_eq_right le]
      exact List.IsInfix.trans ⟨rr a z ++ rr (!a) u,[],by simp⟩ right
    rw [max_eq_left le]
    rcases le_total x z with le|le
    · rw [max_eq_right le]
      exact List.IsInfix.trans ⟨rr a x ++ rr (!a) y,[],by simp⟩ left
    rw [max_eq_left le]
    exact List.IsInfix.trans ⟨[],rr (!a) y ++ rr a z,by simp⟩ left
  have first := local_line left (by omega)
  have last := local_line right (by omega)
  by_cases small : z < min x v
  · exact two cap first (bridge h (by omega) (by omega)) (by omega) (by omega)
  by_cases eq : y = u
  · subst u
    have mid := equal_bridge h (by omega) (by omega)
    rcases le_total x v with le|le
    · exact two cap last mid (by omega) (by omega)
    · exact two cap first mid (by omega) (by omega)
  exact two cap first last eq (by omega)

/-- Each letter can use its own five-run factor at any location. -/
theorem two_factors {a : Bool} {w : Word} {x y z u v i j k l m : ℕ}
    (one : five a x y z u v <:+: w) (other : five (!a) i j k l m <:+: w) :
    x+z+v+(i+k+m) ≤ numNonequiv w :=
  combine (five_paid one) (five_paid other)

def double (v : Word) : Word := (v.map (fun b => [b,b])).flatten

theorem double_append (v w : Word) : double (v ++ w) = double v ++ double w := by
  simp [double]

theorem double_run (a : Bool) (i : ℕ) : double (R a i) = rr a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [R,List.replicate_succ]
    change double ([a] ++ R a i) = _
    rw [double_append,ih,show i+1=1+i by omega,split a 1 i]
    rfl

theorem six_lower {v : Word} (h : six v) : v.length ≤ numNonequiv (double v) := by
  obtain ⟨a,x,y,z,u,b,t,rfl⟩ := h
  simp only [row,List.length_append,show ∀ n c, (R c n).length=n from
    fun _ _ => List.length_replicate,double_append,double_run]
  have sub : five a x y z u b <:+: five a x y z u b ++ rr (!a) t :=
    ⟨[],rr (!a) t,by simp⟩
  have sub' : five (!a) y z u b t <:+: five a x y z u b ++ rr (!a) t :=
    ⟨rr a x,[],by simp [five]⟩
  exact le_trans (by omega) (two_factors sub sub')

end Extremal.Doubled
