import A268084Rigidity

/-!
# A268084. Counting intervals of mixed abelian squares

This file extends A268084Rigidity. Run lengths are unbounded.

* `Extremal.span` constructs a whole interval of mixed square types. The
  central run separates two arbitrary words with equal counts of the
  opposite letter. The two outside runs can be trimmed independently.
* `Extremal.segment.cross` controls the only possible overlap of two
  perpendicular intervals. Parallel lines at different levels are disjoint.
* `Extremal.seven_strict` excludes seven-run mixed exceptions to the
  classification at length 4k+3 for k ≥ 2. The omitted k=1 word alternates.
* `Extremal.seven_lower` proves both lower bounds at all lengths for at most
  seven runs. `Extremal.criterion_eight` isolates the remaining open case.

All numeric branches are verified by Lean. The interval choices were found
using an integer arithmetic search. No answer from an external solver is
used as an assumption.

The base file and earlier credits are at
https://github.com/ipt01titus/open-math-agents/blob/eb38ce068a6eb9a76869fe196529ffc421c65e59/research/A268084Rigidity.lean
-/

namespace Extremal
open OMA.S_oeis_a268084 AbelianSquareObstruction

/-- A horizontal or vertical segment of mixed half-counts.
The varying count is that of the letter a. -/
def segment (w : Word) (a : Bool) (b l h : ℕ) : Prop :=
  ∀ d, l ≤ d → d ≤ h → ∃ s ∈ mt w, s.count a = 2*d ∧ s.count (!a) = 2*b

def lineSet (w : Word) (a : Bool) (b l h : ℕ) :=
  {s ∈ mt w | s.count (!a) = 2*b ∧ 2*l ≤ s.count a ∧ s.count a ≤ 2*h}

theorem ls_sub {w : Word} {a : Bool} {b l h : ℕ} : lineSet w a b l h ⊆ mt w :=
  fun _ h => h.1

theorem ls_fin (w : Word) (a : Bool) (b l h : ℕ) :
    (lineSet w a b l h).Finite := (mf w).subset ls_sub

theorem segment.size {w : Word} {a : Bool} {b l h : ℕ} (s : segment w a b l h) :
    h+1-l ≤ (lineSet w a b l h).ncard := by
  let S := lineSet w a b l h
  let D := (↑(Finset.Icc l h) : Set ℕ)
  have cover : D ⊆ coord a '' S := by
    intro d hd
    obtain ⟨i,j⟩ := Finset.mem_Icc.mp hd
    obtain ⟨t,ht,u,v⟩ := s d i j
    exact ⟨t,⟨ht,v,by omega,by omega⟩,by unfold coord; omega⟩
  have le := (Set.ncard_le_ncard cover ((ls_fin w a b l h).image _)).trans
    (Set.ncard_image_le (ls_fin w a b l h))
  rwa [show D.ncard = h+1-l by unfold D; rw [Set.ncard_coe_finset,Nat.card_Icc]] at le

theorem segment.one {w : Word} {a : Bool} {b l h : ℕ} (s : segment w a b l h) :
    h+1-l ≤ mcount w := s.size.trans (Set.ncard_le_ncard ls_sub (mf w))

theorem segment.both {w : Word} {a a' : Bool} {b l h b' l' h' : ℕ}
    (s : segment w a b l h) (t : segment w a' b' l' h')
    (hd : Disjoint (lineSet w a b l h) (lineSet w a' b' l' h')) :
    h+1-l + (h'+1-l') ≤ mcount w := by
  have le := Set.ncard_le_ncard
    (Set.union_subset (ls_sub (w:=w) (a:=a) (b:=b) (l:=l) (h:=h))
      (ls_sub (a:=a') (b:=b') (l:=l') (h:=h'))) (mf w)
  rw [Set.ncard_union_eq hd (ls_fin ..) (ls_fin ..)] at le
  exact (Nat.add_le_add s.size t.size).trans le

theorem segment.parallel {w : Word} {a : Bool} {b l h b' l' h' : ℕ}
    (s : segment w a b l h) (t : segment w a b' l' h') (ne : b ≠ b') :
    h+1-l + (h'+1-l') ≤ mcount w := by
  apply s.both t
  rw [Set.disjoint_left]
  rintro u ⟨_,e,_⟩ ⟨_,f,_⟩
  omega

theorem segment.cross {w : Word} {a : Bool} {b l h b' l' h' : ℕ}
    (s : segment w a b l h) (t : segment w (!a) b' l' h') :
    h+1-l + (h'+1-l') ≤ mcount w ∨
    (l ≤ b' ∧ b' ≤ h ∧ l' ≤ b ∧ b ≤ h' ∧ h+1-l + (h'+1-l') ≤ mcount w + 1) := by
  let S := lineSet w a b l h
  let T := lineSet w (!a) b' l' h'
  by_cases dj : Disjoint S T
  · exact .inl (s.both t dj)
  rw [Set.not_disjoint_iff] at dj
  obtain ⟨u,⟨_,f,i,j⟩,⟨_,g,k,m⟩⟩ := dj
  rw [Bool.not_not] at g
  refine .inr ⟨by omega,by omega,by omega,by omega,?_⟩
  have fs : S.Finite := ls_fin ..
  have ft : T.Finite := ls_fin ..
  have small : (S ∩ T).ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff (fs.inter_of_left _)).mpr
    rintro x y ⟨⟨_,xa,_⟩,_,xb,_⟩ ⟨⟨_,ya,_⟩,_,yb,_⟩
    rw [Bool.not_not] at xb yb
    apply Multiset.ext.mpr
    intro c
    rcases (show c = a ∨ c = !a by cases a <;> cases c <;> decide) with rfl|rfl <;> omega
  have upper : (S ∪ T).ncard ≤ mcount w :=
    Set.ncard_le_ncard (Set.union_subset ls_sub ls_sub) (mf w)
  have sum : h+1-l + (h'+1-l') ≤ S.ncard + T.ncard := Nat.add_le_add s.size t.size
  have := Set.ncard_union_add_ncard_inter S T fs ft
  omega

def frame (a : Bool) (X z Y : ℕ) (u v : Word) : Word :=
  R a X ++ u ++ R a z ++ v ++ R a Y

theorem slice_frame {w : Word} {a : Bool} {u v : Word} {X Y z x y p q : ℕ}
    (h : frame a X z Y u v <:+: w) (hx : x ≤ X) (hy : y ≤ Y) (hp : p+q=z) :
    (R a x ++ u ++ R a p) ++ (R a q ++ v ++ R a y) <:+: w := by
  apply List.IsInfix.trans _ h
  refine ⟨R a (X-x),R a (Y-y),?_⟩
  have fx : R a (X-x) ++ R a x = R a X := by rw [←List.replicate_add]; congr 1; omega
  have fy : R a y ++ R a (Y-y) = R a Y := by rw [←List.replicate_add]; congr 1; omega
  have fz : R a p ++ R a q = R a z := by rw [←List.replicate_add,hp]
  simpa only [frame,List.append_assoc] using
    congrArg₂ (fun i j => i ++ u ++ j ++ v ++ (R a y ++ R a (Y-y))) fx fz |>.trans
      (congrArg (fun i => R a X ++ u ++ R a z ++ v ++ i) fy)

theorem vector_mem {w l r : Word} (a : Bool) {d b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (hi : l ++ r <:+: w) (la : l.count a = d) (ra : r.count a = d)
    (lb : l.count (!a) = b) (rb : r.count (!a) = b) :
    ∃ s ∈ mt w, s.count a = 2*d ∧ s.count (!a) = 2*b := by
  have len := total l a
  have eq : l.Perm r := by
    apply List.perm_iff_count.mpr
    intro c
    rcases (show c = a ∨ c = !a by cases a <;> cases c <;> decide) with rfl|rfl <;> omega
  have ma : a ∈ l := List.count_pos_iff.mp (by omega)
  have mb : (!a) ∈ l := List.count_pos_iff.mp (by omega)
  refine ⟨↑(l++r),⟨⟨_,⟨hi,joined (by omega) eq⟩,rfl⟩,?_⟩,?_,?_⟩
  · cases a <;> simp_all
  · simp only [Multiset.coe_count,List.count_append,la,ra]; omega
  · simp only [Multiset.coe_count,List.count_append,lb,rb]; omega

/-- A whole interval of square types from a fixed central block. Outer blocks
can be shortened independently. u and v can each cross arbitrarily many runs. -/
theorem span {w : Word} {a : Bool} {u v : Word} {X Y z b x y l h : ℕ}
    (hi : frame a X z Y u v <:+: w)
    (hu : u.count (!a) = b) (hv : v.count (!a) = b)
    (hx : u.count a = x) (hy : v.count a = y)
    (hb : 0 < b) (hl : 0 < l ∧ x ≤ l ∧ y ≤ l ∧ x+y+z ≤ 2*l)
    (hh : h ≤ x+X+z ∧ h ≤ y+Y+z ∧ 2*h ≤ x+y+z+X+Y) :
    segment w a b l h := by
  intro d ld dh
  let p := max (z+y-d) (d-x-X)
  let q := z-p
  let i := d-x-p
  let j := d-y-q
  obtain ⟨i1,i2,i3,i4⟩ := hl
  obtain ⟨h1,h2,h3⟩ := hh
  have hp : p ≤ z ∧ x+p ≤ d ∧ d ≤ x+p+X ∧ y+(z-p) ≤ d ∧ d ≤ y+(z-p)+Y := by
    unfold p; omega
  have sub := slice_frame hi (x:=i) (y:=j) (p:=p) (q:=q)
    (by unfold i; omega) (by unfold j q; omega) (by unfold q; omega)
  apply vector_mem a (by omega) hb sub
  · simp [R,hx]; unfold i; omega
  · simp [R,hy]; unfold j q; omega
  · simp [R,List.count_replicate,hu]
  · simp [R,List.count_replicate,hv]

/- Index the seven runs by 0,...,6. Each lineXYZ lemma uses a square
starting in X, with midpoint in Y, ending in Z, allowing the boundaries
of those runs. The letters of the first, third, fifth and seventh runs
are o. By reversal we can suppose that c ≥ e. -/

def blocks (o : Bool) (a b c d e f g : ℕ) : Word :=
  R o a ++ R (!o) b ++ R o c ++ R (!o) d ++ R o e ++ R (!o) f ++ R o g

theorem line012 (o : Bool) {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g) (_ce : e≤c)
    (test : b%2=0) :
    segment (blocks o a b c d e f g) o (b/2) (1) (min a c) := by
  rcases pos with ⟨pa,pb,pc,pd,pe,pf,pg⟩
  have sub : frame o a 0 c (R (!o) (b/2)) (R (!o) (b/2)) <:+:
      blocks o a b c d e f g := by
    refine ⟨[],R (!o) d ++ R o e ++ R (!o) f ++ R o g,?_⟩
    have cut : R (!o) b = R (!o) (b/2) ++ R (!o) (b/2) := by
      rw [←List.replicate_add]; congr 1; omega
    rw [blocks,cut]
    simp only [frame,R,List.replicate_zero,List.nil_append,List.append_nil,List.append_assoc]
  apply span (x:=0) (y:=0) sub
  all_goals first | omega | cases o <;> simp [R,List.count_replicate]

theorem line023 (o : Bool) {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g) (ce : e≤c)
    (test : b≤d) :
    segment (blocks o a b c d e f g) o (b) ((c+1)/2) ((c+min a c)/2) := by
  rcases pos with ⟨pa,pb,pc,pd,pe,pf,pg⟩
  have sub : frame o a c 0 (R (!o) b) (R (!o) b) <:+:
      blocks o a b c d e f g := by
    refine ⟨[],R (!o) (d-b) ++ R o e ++ R (!o) f ++ R o g,?_⟩
    have cut : R (!o) d = R (!o) b ++ R (!o) (d-b) := by
      rw [←List.replicate_add]; congr 1; omega
    rw [blocks,cut]
    simp only [frame,R,List.replicate_zero,List.nil_append,List.append_nil,List.append_assoc]
  apply span (x:=0) (y:=0) sub
  all_goals first | omega | cases o <;> simp [R,List.count_replicate]

theorem line024 (o : Bool) {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g) (ce : e≤c)
    (test : b=d) :
    segment (blocks o a b c d e f g) o (b) ((c+1)/2) (min (min (a+c) (c+e)) ((a+c+e)/2)) := by
  rcases pos with ⟨pa,pb,pc,pd,pe,pf,pg⟩
  have sub : frame o a c e (R (!o) b) (R (!o) d) <:+:
      blocks o a b c d e f g := by
    refine ⟨[],R (!o) f ++ R o g,?_⟩
    rw [blocks]
    simp only [frame,R,List.nil_append,List.append_assoc]
  apply span (x:=0) (y:=0) sub
  all_goals first | omega | cases o <;> simp [R,List.count_replicate] <;> omega

theorem line025 (o : Bool) {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g) (ce : e≤c)
    (test : d≤b ∧ b≤d+f) :
    segment (blocks o a b c d e f g) o (b) ((c+e+1)/2) (min (min (a+c) (c+e)) ((a+c+e)/2)) := by
  rcases pos with ⟨pa,pb,pc,pd,pe,pf,pg⟩
  have sub : frame o a c 0 (R (!o) b) (R (!o) d ++ R o e ++ R (!o) (b-d)) <:+:
      blocks o a b c d e f g := by
    refine ⟨[],R (!o) (f-(b-d)) ++ R o g,?_⟩
    have cut : R (!o) f = R (!o) (b-d) ++ R (!o) (f-(b-d)) := by
      rw [←List.replicate_add]; congr 1; omega
    rw [blocks,cut]
    simp only [frame,R,List.replicate_zero,List.nil_append,List.append_nil,List.append_assoc]
  apply span (x:=0) (y:=e) sub
  all_goals first | omega | cases o <;> simp [R,List.count_replicate] <;> omega

theorem line124 (o : Bool) {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g) (ce : e≤c)
    (test : d≤b) :
    segment (blocks o a b c d e f g) o (d) ((c+1)/2) ((c+e)/2) := by
  rcases pos with ⟨pa,pb,pc,pd,pe,pf,pg⟩
  have sub : frame o 0 c e (R (!o) d) (R (!o) d) <:+:
      blocks o a b c d e f g := by
    refine ⟨R o a ++ R (!o) (b-d),R (!o) f ++ R o g,?_⟩
    have cut : R (!o) b = R (!o) (b-d) ++ R (!o) d := by
      rw [←List.replicate_add]; congr 1; omega
    rw [blocks,cut]
    simp only [frame,R,List.replicate_zero,List.nil_append,List.append_assoc]
  apply span (x:=0) (y:=0) sub
  all_goals first | omega | cases o <;> simp [R,List.count_replicate]

theorem line126 (o : Bool) {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g) (ce : e≤c)
    (test : d+f≤b) :
    segment (blocks o a b c d e f g) o (d+f) ((c+e+1)/2) (min c ((c+e+g)/2)) := by
  rcases pos with ⟨pa,pb,pc,pd,pe,pf,pg⟩
  have sub : frame o 0 c g (R (!o) (d+f)) (R (!o) d ++ R o e ++ R (!o) f) <:+:
      blocks o a b c d e f g := by
    refine ⟨R o a ++ R (!o) (b-(d+f)),[],?_⟩
    have cut : R (!o) b = R (!o) (b-(d+f)) ++ R (!o) (d+f) := by
      rw [←List.replicate_add]; congr 1; omega
    rw [blocks,cut]
    simp only [frame,R,List.replicate_zero,List.nil_append,List.append_nil,List.append_assoc]
  apply span (x:=0) (y:=e) sub
  all_goals first | omega | cases o <;> simp [R,List.count_replicate]

theorem line135 (o : Bool) {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g) (_ce : e≤c)
    (test : c=e) :
    segment (blocks o a b c d e f g) (!o) (c) ((d+1)/2) (min (min (b+d) (d+f)) ((b+d+f)/2)) := by
  rcases pos with ⟨pa,pb,pc,pd,pe,pf,pg⟩
  have sub : frame (!o) b d f (R o c) (R o e) <:+:
      blocks o a b c d e f g := by
    refine ⟨R o a,R o g,?_⟩
    rw [blocks]
    simp only [frame,R,List.append_assoc]
  apply span (x:=0) (y:=0) sub
  all_goals first | omega | cases o <;> simp [R,List.count_replicate] <;> omega

theorem line136 (o : Bool) {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g) (ce : e≤c)
    (test : c≤e+g) :
    segment (blocks o a b c d e f g) (!o) (c) (max f ((d+f+1)/2)) (min (min (b+d) (d+f)) ((b+d+f)/2)) := by
  rcases pos with ⟨pa,pb,pc,pd,pe,pf,pg⟩
  have sub : frame (!o) b d 0 (R o c) (R o e ++ R (!o) f ++ R o (c-e)) <:+:
      blocks o a b c d e f g := by
    refine ⟨R o a,R o (g-(c-e)),?_⟩
    have cut : R o g = R o (c-e) ++ R o (g-(c-e)) := by
      rw [←List.replicate_add]; congr 1; omega
    rw [blocks,cut]
    simp only [frame,R,List.replicate_zero,List.append_nil,List.append_assoc]
  apply span (x:=0) (y:=f) sub
  all_goals first | omega | cases o <;> simp [R,List.count_replicate] <;> omega

theorem line235 (o : Bool) {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g) (ce : e≤c)
    (_test : True) :
    segment (blocks o a b c d e f g) (!o) (e) ((d+1)/2) ((d+min d f)/2) := by
  rcases pos with ⟨pa,pb,pc,pd,pe,pf,pg⟩
  have sub : frame (!o) 0 d f (R o e) (R o e) <:+:
      blocks o a b c d e f g := by
    refine ⟨R o a ++ R (!o) b ++ R o (c-e),R o g,?_⟩
    have cut : R o c = R o (c-e) ++ R o e := by
      rw [←List.replicate_add]; congr 1; omega
    rw [blocks,cut]
    simp only [frame,R,List.replicate_zero,List.nil_append,List.append_assoc]
  apply span (x:=0) (y:=0) sub
  all_goals first | omega | cases o <;> simp [R,List.count_replicate]

theorem line245 (o : Bool) {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g) (ce : e≤c)
    (test : d≤f) :
    segment (blocks o a b c d e f g) o (d) ((e+1)/2) (e) := by
  rcases pos with ⟨pa,pb,pc,pd,pe,pf,pg⟩
  have sub : frame o c e 0 (R (!o) d) (R (!o) d) <:+:
      blocks o a b c d e f g := by
    refine ⟨R o a ++ R (!o) b,R (!o) (f-d) ++ R o g,?_⟩
    have cut : R (!o) f = R (!o) d ++ R (!o) (f-d) := by
      rw [←List.replicate_add]; congr 1; omega
    rw [blocks,cut]
    simp only [frame,R,List.replicate_zero,List.append_nil,List.append_assoc]
  apply span (x:=0) (y:=0) sub
  all_goals first | omega | cases o <;> simp [R,List.count_replicate]

theorem line346 (o : Bool) {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g) (_ce : e≤c)
    (test : f≤d) :
    segment (blocks o a b c d e f g) o (f) ((e+1)/2) ((e+min e g)/2) := by
  rcases pos with ⟨pa,pb,pc,pd,pe,pf,pg⟩
  have sub : frame o 0 e g (R (!o) f) (R (!o) f) <:+:
      blocks o a b c d e f g := by
    refine ⟨R o a ++ R (!o) b ++ R o c ++ R (!o) (d-f),[],?_⟩
    have cut : R (!o) d = R (!o) (d-f) ++ R (!o) f := by
      rw [←List.replicate_add]; congr 1; omega
    rw [blocks,cut]
    simp only [frame,R,List.replicate_zero,List.nil_append,List.append_nil,List.append_assoc]
  apply span (x:=0) (y:=0) sub
  all_goals first | omega | cases o <;> simp [R,List.count_replicate]

theorem line356 (o : Bool) {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g) (_ce : e≤c)
    (test : e≤g) :
    segment (blocks o a b c d e f g) (!o) (e) ((f+1)/2) ((f+min d f)/2) := by
  rcases pos with ⟨pa,pb,pc,pd,pe,pf,pg⟩
  have sub : frame (!o) d f 0 (R o e) (R o e) <:+:
      blocks o a b c d e f g := by
    refine ⟨R o a ++ R (!o) b ++ R o c,R o (g-e),?_⟩
    have cut : R o g = R o e ++ R o (g-e) := by
      rw [←List.replicate_add]; congr 1; omega
    rw [blocks,cut]
    simp only [frame,R,List.replicate_zero,List.append_nil,List.append_assoc]
  apply span (x:=0) (y:=0) sub
  all_goals first | omega | cases o <;> simp [R,List.count_replicate]

/- First compare b to d. Then a few more comparisons determine which
intervals are present and where they could intersect. In the parameter
list below, A,B bound the pure types and any slack is put into A. -/

set_option maxHeartbeats 2500000 in
theorem upBoth
    (o : Bool) {a b c d e f g A B : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g)
    (ce : e≤c)
    (cap : a≤2*A+1 ∧ c≤2*A+1 ∧ e≤2*A+1 ∧ g≤2*A+1 ∧
      b≤2*B+1 ∧ d≤2*B+1 ∧ f≤2*B+1)
    (_nontriv : 7 < a+b+c+d+e+f+g)
    (_posm : 1 ≤ mcount (blocks o a b c d e f g))
    (sideB : b+d+f < 4*B+2+2*mcount (blocks o a b c d e f g))
    (length : a+b+c+d+e+f+g = 4*(A+B+mcount (blocks o a b c d e f g))+3)
    (rel : b<d ∧ d≤f) : False := by
  have h0 := (line023 o pos ce (by omega)).parallel (line245 o pos ce (by omega)) (by omega)
  grind (splits := 50) only [min_def, max_def]

set_option maxHeartbeats 2500000 in
theorem upEqual
    (o : Bool) {a b c d e f g A B : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g)
    (ce : e≤c)
    (cap : a≤2*A+1 ∧ c≤2*A+1 ∧ e≤2*A+1 ∧ g≤2*A+1 ∧
      b≤2*B+1 ∧ d≤2*B+1 ∧ f≤2*B+1)
    (_nontriv : 7 < a+b+c+d+e+f+g)
    (_posm : 1 ≤ mcount (blocks o a b c d e f g))
    (_sideB : b+d+f < 4*B+2+2*mcount (blocks o a b c d e f g))
    (length : a+b+c+d+e+f+g = 4*(A+B+mcount (blocks o a b c d e f g))+3)
    (rel : b<d ∧ f<d ∧ c=e) : False := by
  have h0 := (line346 o pos ce (by omega)).one
  have h1 := (line023 o pos ce (by omega)).cross (line135 o pos ce (by omega))
  grind (splits := 50) only [min_def, max_def]

set_option maxHeartbeats 2500000 in
theorem upShort
    (o : Bool) {a b c d e f g A B : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g)
    (ce : e≤c)
    (cap : a≤2*A+1 ∧ c≤2*A+1 ∧ e≤2*A+1 ∧ g≤2*A+1 ∧
      b≤2*B+1 ∧ d≤2*B+1 ∧ f≤2*B+1)
    (_nontriv : 7 < a+b+c+d+e+f+g)
    (posm : 1 ≤ mcount (blocks o a b c d e f g))
    (_sideB : b+d+f < 4*B+2+2*mcount (blocks o a b c d e f g))
    (length : a+b+c+d+e+f+g = 4*(A+B+mcount (blocks o a b c d e f g))+3)
    (rel : b<d ∧ f<d ∧ e<c ∧ g<e) : False := by
  have h0 := (line346 o pos ce (by omega)).one
  have h1 := (line023 o pos ce (by omega)).cross (line235 o pos ce trivial)
  have h2 := show b%2=0 → _ from fun test => (line012 o pos ce (by omega)).one
  grind (splits := 50) only [min_def, max_def]

set_option maxHeartbeats 2500000 in
theorem upLong
    (o : Bool) {a b c d e f g A B : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g)
    (ce : e≤c)
    (cap : a≤2*A+1 ∧ c≤2*A+1 ∧ e≤2*A+1 ∧ g≤2*A+1 ∧
      b≤2*B+1 ∧ d≤2*B+1 ∧ f≤2*B+1)
    (_nontriv : 7 < a+b+c+d+e+f+g)
    (_posm : 1 ≤ mcount (blocks o a b c d e f g))
    (_sideB : b+d+f < 4*B+2+2*mcount (blocks o a b c d e f g))
    (length : a+b+c+d+e+f+g = 4*(A+B+mcount (blocks o a b c d e f g))+3)
    (rel : b<d ∧ f<d ∧ e<c ∧ e≤g) : False := by
  have h0 := (line346 o pos ce (by omega)).one
  have h1 := (line023 o pos ce (by omega)).cross (line356 o pos ce (by omega))
  grind (splits := 50) only [min_def, max_def]

set_option maxHeartbeats 2500000 in
theorem equalTwo
    (o : Bool) {a b c d e f g A B : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g)
    (ce : e≤c)
    (cap : a≤2*A+1 ∧ c≤2*A+1 ∧ e≤2*A+1 ∧ g≤2*A+1 ∧
      b≤2*B+1 ∧ d≤2*B+1 ∧ f≤2*B+1)
    (nontriv : 7 < a+b+c+d+e+f+g)
    (posm : 1 ≤ mcount (blocks o a b c d e f g))
    (sideB : b+d+f < 4*B+2+2*mcount (blocks o a b c d e f g))
    (length : a+b+c+d+e+f+g = 4*(A+B+mcount (blocks o a b c d e f g))+3)
    (rel : b=d ∧ c≤e+g) : False := by
  have h0 := (line024 o pos ce (by omega)).one
  have h1 := (line124 o pos ce (by omega)).cross (line136 o pos ce (by omega))
  grind (splits := 50) only [min_def, max_def]

set_option maxHeartbeats 2500000 in
theorem equalFar
    (o : Bool) {a b c d e f g A B : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g)
    (ce : e≤c)
    (cap : a≤2*A+1 ∧ c≤2*A+1 ∧ e≤2*A+1 ∧ g≤2*A+1 ∧
      b≤2*B+1 ∧ d≤2*B+1 ∧ f≤2*B+1)
    (_nontriv : 7 < a+b+c+d+e+f+g)
    (posm : 1 ≤ mcount (blocks o a b c d e f g))
    (sideB : b+d+f < 4*B+2+2*mcount (blocks o a b c d e f g))
    (length : a+b+c+d+e+f+g = 4*(A+B+mcount (blocks o a b c d e f g))+3)
    (rel : b=d ∧ e+g<c) : False := by
  have h0 := (line024 o pos ce (by omega)).one
  grind (splits := 50) only [min_def, max_def]

set_option maxHeartbeats 2500000 in
theorem downNear
    (o : Bool) {a b c d e f g A B : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g)
    (ce : e≤c)
    (cap : a≤2*A+1 ∧ c≤2*A+1 ∧ e≤2*A+1 ∧ g≤2*A+1 ∧
      b≤2*B+1 ∧ d≤2*B+1 ∧ f≤2*B+1)
    (_nontriv : 7 < a+b+c+d+e+f+g)
    (posm : 1 ≤ mcount (blocks o a b c d e f g))
    (sideB : b+d+f < 4*B+2+2*mcount (blocks o a b c d e f g))
    (length : a+b+c+d+e+f+g = 4*(A+B+mcount (blocks o a b c d e f g))+3)
    (rel : d<b ∧ b<d+f ∧ c≤e+g) : False := by
  have h0 := (line025 o pos ce (by omega)).parallel (line124 o pos ce (by omega)) (by omega)
  have h1 := (line124 o pos ce (by omega)).cross (line136 o pos ce (by omega))
  grind (splits := 50) only [min_def, max_def]

set_option maxHeartbeats 2500000 in
theorem downOut
    (o : Bool) {a b c d e f g A B : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g)
    (ce : e≤c)
    (cap : a≤2*A+1 ∧ c≤2*A+1 ∧ e≤2*A+1 ∧ g≤2*A+1 ∧
      b≤2*B+1 ∧ d≤2*B+1 ∧ f≤2*B+1)
    (_nontriv : 7 < a+b+c+d+e+f+g)
    (posm : 1 ≤ mcount (blocks o a b c d e f g))
    (sideB : b+d+f < 4*B+2+2*mcount (blocks o a b c d e f g))
    (length : a+b+c+d+e+f+g = 4*(A+B+mcount (blocks o a b c d e f g))+3)
    (rel : d<b ∧ b<d+f ∧ e+g<c) : False := by
  have h0 := (line025 o pos ce (by omega)).parallel (line124 o pos ce (by omega)) (by omega)
  grind (splits := 50) only [min_def, max_def]

set_option maxHeartbeats 2500000 in
theorem downFar
    (o : Bool) {a b c d e f g A B : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g)
    (ce : e≤c)
    (cap : a≤2*A+1 ∧ c≤2*A+1 ∧ e≤2*A+1 ∧ g≤2*A+1 ∧
      b≤2*B+1 ∧ d≤2*B+1 ∧ f≤2*B+1)
    (_nontriv : 7 < a+b+c+d+e+f+g)
    (posm : 1 ≤ mcount (blocks o a b c d e f g))
    (_sideB : b+d+f < 4*B+2+2*mcount (blocks o a b c d e f g))
    (length : a+b+c+d+e+f+g = 4*(A+B+mcount (blocks o a b c d e f g))+3)
    (rel : d+f≤b) : False := by
  have h0 := (line124 o pos ce (by omega)).parallel (line126 o pos ce (by omega)) (by omega)
  grind (splits := 50) only [min_def, max_def]

def seven (w : Word) : Prop :=
  ∃ (o : Bool) (a b c d e f g : ℕ), (0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g) ∧
    w = blocks o a b c d e f g

theorem oriented {o : Bool} {a b c d e f g k : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g)
    (ce : e≤c) (hk : 2 ≤ k)
    (hl : (blocks o a b c d e f g).length = 4*k+3)
    (low : numNonequiv (blocks o a b c d e f g) ≤ k)
    (hp : 1 ≤ mcount (blocks o a b c d e f g)) : False := by
  let w := blocks o a b c d e f g
  obtain ⟨r,hr,ca⟩ := maximum_run w o
  obtain ⟨s,hs,cb⟩ := maximum_run w (!o)
  have tot : r/2+s/2+mcount w ≤ k := (budget o hr hs).trans low
  let B := s/2
  let A := k-B-mcount w
  have sr : r ≤ 2*A+1 := by unfold A B; omega
  have ss : s ≤ 2*B+1 := by unfold B; omega
  have middle : row (!o) b c d e f <:+: w := ⟨R o a,R o g,by simp [w,blocks,row]⟩
  have sb : b+d+f < 4*B+2+2*mcount w := by
    have h := side middle cb le_rfl hp
    change b+d+f < 2*s+2*mcount w at h
    omega
  have cap : a≤2*A+1 ∧ c≤2*A+1 ∧ e≤2*A+1 ∧ g≤2*A+1 ∧
      b≤2*B+1 ∧ d≤2*B+1 ∧ f≤2*B+1 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · exact (ca a ⟨[],R (!o) b ++ R o c ++ R (!o) d ++ R o e ++ R (!o) f ++ R o g,by simp [w,blocks]⟩).trans sr
    · exact (ca c ⟨R o a ++ R (!o) b,R (!o) d ++ R o e ++ R (!o) f ++ R o g,by simp [w,blocks]⟩).trans sr
    · exact (ca e ⟨R o a ++ R (!o) b ++ R o c ++ R (!o) d,R (!o) f ++ R o g,by simp [w,blocks]⟩).trans sr
    · exact (ca g ⟨R o a ++ R (!o) b ++ R o c ++ R (!o) d ++ R o e ++ R (!o) f,[],by simp [w,blocks]⟩).trans sr
    · exact (cb b ⟨R o a,R o c ++ R (!o) d ++ R o e ++ R (!o) f ++ R o g,by simp [w,blocks]⟩).trans ss
    · exact (cb d ⟨R o a ++ R (!o) b ++ R o c,R o e ++ R (!o) f ++ R o g,by simp [w,blocks]⟩).trans ss
    · exact (cb f ⟨R o a ++ R (!o) b ++ R o c ++ R (!o) d ++ R o e,R o g,by simp [w,blocks]⟩).trans ss

  simp only [blocks,R,List.length_append,List.length_replicate] at hl
  have lg : 7 < a+b+c+d+e+f+g := by omega
  have eq : a+b+c+d+e+f+g = 4*(A+B+mcount w)+3 := by unfold A B; omega
  rcases lt_trichotomy b d with bd|bd|bd
  · by_cases fd : d ≤ f
    · exact upBoth o pos ce cap lg hp sb eq (by omega)
    by_cases ec : c=e
    · exact upEqual o pos ce cap lg hp sb eq (by omega)
    by_cases eg : e≤g
    · exact upLong o pos ce cap lg hp sb eq (by omega)
    · exact upShort o pos ce cap lg hp sb eq (by omega)
  · by_cases cg : c≤e+g
    · exact equalTwo o pos ce cap lg hp sb eq (by omega)
    · exact equalFar o pos ce cap lg hp sb eq (by omega)
  · by_cases bf : d+f≤b
    · exact downFar o pos ce cap lg hp sb eq (by omega)
    by_cases cg : c≤e+g
    · exact downNear o pos ce cap lg hp sb eq (by omega)
    · exact downOut o pos ce cap lg hp sb eq (by omega)

/-- Strict lower bound on the critical lengths for exactly seven runs. -/
theorem seven_strict {k : ℕ} {w : Word} (hk : 2 ≤ k) (hw : seven w)
    (len : w.length = 4*k+3) (hm : mixed w) : k+1 ≤ numNonequiv w := by
  by_contra! h
  have low : numNonequiv w ≤ k := by omega
  have hp := pos_m hm
  obtain ⟨o,a,b,c,d,e,f,g,p,eq⟩ := hw
  by_cases ce : e≤c
  · rw [eq] at len low hp
    exact oriented p ce hk len low hp
  · have rr : w.reverse = blocks o g f e d c b a := by simp [eq,blocks,R]
    have len' : w.reverse.length = 4*k+3 := by rw [List.length_reverse,len]
    have low' := (rev_bound w).trans low
    have hp' : 1 ≤ mcount w.reverse := by
      have := rev_m w.reverse
      rw [List.reverse_reverse] at this
      exact hp.trans this
    rw [rr] at len' low' hp'
    exact oriented (by omega) (by omega) hk len' low' hp'

theorem seven_not_candidate {w : Word} {k : ℕ} (h : seven w) : ¬candidate k w := by
  rintro ⟨len,low,mix,na⟩
  have two := (at_least_two na mix).trans low
  have := seven_strict two h len mix
  omega

theorem by_prefix {j : ℕ} {v : Word} (none : ¬candidate j (v.take (4*j+3)))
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
      exact none ⟨lx,hc,hm,h⟩
    obtain ⟨a,e⟩ := zig_prefix (r:=2*j+1) (by omega) ha
    rw [e] at low
    exact (Nat.not_le_of_lt low) (extend_zig a b j)
  · obtain ⟨a,e⟩ := AbelianUnaryCenter.centered_of_all_unary lx hc hm
    rw [e] at low
    exact (Nat.not_le_of_lt low) (extend_center a b j)


/-- The conjectured lower bounds hold at every length for at most seven runs. -/
theorem seven_lower {w : Word} (hw : six w ∨ seven w) :
    w.length/4 ≤ numNonequiv w ∧ w.length/4 ≤ numDistinct w := by
  rcases hw with h|h
  · exact six_lower h
  suffices low : w.length/4 ≤ numNonequiv w from
    ⟨low,low.trans (Set.ncard_image_le (squareSet_finite w))⟩
  obtain ⟨o,a,b,c,d,e,f,g,pos,hw⟩ := h
  let u := row o a b c d e ++ R (!o) f
  have hu : six u := ⟨o,a,b,c,d,e,f,rfl⟩
  have eq : w = u ++ R o g := hw
  have hi : u <:+: w := ⟨[],R o g,by simp [eq]⟩
  have len : w.length = u.length+g := by rw [eq,List.length_append,R,List.length_replicate]
  by_cases small : 4*(w.length/4) ≤ u.length
  · exact le_trans (by omega) ((six_lower hu).1.trans (mono hi))
  let j := w.length/4-1
  have hj : j+1=w.length/4 := by unfold j; omega
  have fit : 4*j+4 ≤ w.length := by omega
  rw [←hj]
  apply by_prefix _ fit
  let t := 4*j+3-u.length
  have pre : w.take (4*j+3) = u ++ R o t := by
    rw [eq,show 4*j+3=u.length+t by unfold t; omega,List.take_add,List.take_left,List.drop_left]
    rw [R,List.take_replicate,Nat.min_eq_left (by unfold t; omega)]
  rw [pre]
  by_cases ht : t=0
  · rw [ht,R,List.replicate_zero,List.append_nil]
    rintro ⟨l,q,m,_⟩
    have := six_bound hu m
    omega
  exact seven_not_candidate ⟨o,a,b,c,d,e,f,t,by omega,rfl⟩

/-- It now suffices to exclude critical words with at least eight runs. -/
theorem criterion_eight (h : ∀ k w, critical k w → ¬seven w → False) :
    ∀ n : ℕ, 1 ≤ n → minDistinct n = n / 4 ∧ minNonequiv n = n / 4 := by
  apply criterion
  intro k w bad
  apply h k w bad
  obtain ⟨_,l,c,m,n,_⟩ := bad
  exact (fun hs => seven_not_candidate hs (k:=k) ⟨l,c.le,m,n⟩)

end Extremal
