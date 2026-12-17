import A268084Doubled

/-!
# A268084. Bounds with no limit on the number of runs

* Extremal.Doubled.regular_lower proves both counts in D(v) are at least
  |v| when both letters in v satisfy the explicit predicate regular. For each
  letter a, the a-run lengths rise and then fall, and the separating lengths
  of the other letter are pairwise distinct. The end runs of the other letter
  need not participate. Sum the minima of successive a-run lengths: this
  gives every length once except a maximum. A local construction yields
  twice this sum in distinct mixed types.

* Extremal.Profiles.weak proves 4T(w)+2 ≥ |w| for ordinary words admitting
  two profiles, and sharp proves 4T(w) ≥ |w| when the profiles are compatible.
  The hypotheses are local inequalities and factorizations, with no counts
  of abelian squares in them. A link charges an amount p to a separating
  run of length y. The four consecutive run lengths x,y,z,u in either
  orientation need only satisfy p ≤ min(x,z), 0 < p, 0 < y ≤ u.
  The resulting types have y copies of the separating letter per half.

Here is a sufficient condition for compatible profiles. Suppose w has at
least seven runs, and for each letter the run lengths increase up to the
maximum then decrease, and are pairwise distinct. For each letter a,
assign min(x,z) to the level y between consecutive a-runs of lengths x,z.
The amounts assigned are exactly the nonmaximum a-run lengths. Leave out
the one assignment if y is the maximum of its letter. Otherwise one of the
neighbouring runs of that letter is longer, providing a link. The nonempty
lists on both axes cover each other's levels. This last construction is
an explanation of how to use the profiles. The Lean proof of sharp takes
the two profiles themselves as witnesses.

There is no claim of a general solution.
-/

namespace Extremal.Doubled
open OMA.S_oeis_a268084 AbelianSquareObstruction

/-- Read a first a-run of length x followed by pairs (other run, a-run). -/
abbrev Pairs := List (ℕ × ℕ)

def chain (a : Bool) (x : ℕ) : Pairs → Word
  | [] => R a x
  | t::s => R a x ++ R (!a) t.1 ++ chain a t.2 s

def high (x : ℕ) : Pairs → ℕ
  | [] => x
  | t::s => max x (high t.2 s)

/-- After a strict decrease, the next term must be the largest remaining
term. Thus the sequence of a-run lengths may go up and then go down. -/
def unimodal (x : ℕ) : Pairs → Prop
  | [] => True
  | t::s => (x ≤ t.2 ∨ high t.2 s = t.2) ∧ unimodal t.2 s

/-- Adjacent a-runs have different separating lengths from all other
adjacent pairs. The displayed factor must contain all occurrences of a. -/
def regular (v : Word) (a : Bool) : Prop :=
  ∃ (x : ℕ) (s : Pairs), chain a x s <:+: v ∧ (chain a x s).count a = v.count a ∧
    unimodal x s ∧ (s.map Prod.fst).Nodup ∧ 0 ∉ s.map Prod.fst

theorem high_ge (x : ℕ) (s : Pairs) : x ≤ high x s := by
  cases s <;> simp [high]

theorem grow {v w : Word} (h : v <:+: w) : double v <:+: double w := by
  obtain ⟨x,y,e⟩ := h
  exact ⟨double x,double y,by rw [←e,double_append,double_append]⟩

theorem chain_run {a : Bool} {x : ℕ} {s : Pairs} {w : Word}
    (h : chain a x s <:+: w) : rr a x <:+: double w := by
  rw [←double_run]
  apply grow
  apply List.IsInfix.trans _ h
  cases s with
  | nil => exact ⟨[],[],by simp [chain]⟩
  | cons t s => exact ⟨[],R (!a) t.1 ++ chain a t.2 s,by simp [chain]⟩

theorem chain_line {a : Bool} {x : ℕ} {s : Pairs} {w : Word}
    {t : ℕ × ℕ} (h : chain a x (t::s) <:+: w) (hy : 0 < t.1) :
    segment (double w) a t.1 1 (2*min x t.2) := by
  apply local_line _ hy
  rw [←double_run,←double_run,←double_run,←double_append,←double_append]
  apply grow
  apply List.IsInfix.trans _ h
  cases s with
  | nil => exact ⟨[],[],by simp [chain]⟩
  | cons u s => exact ⟨[],R (!a) u.1 ++ chain a u.2 s,by simp [chain]⟩

theorem chain_count {w : Word} {a : Bool} {x : ℕ} {s : Pairs}
    (sub : chain a x s <:+: w) (uni : unimodal x s)
    (sep : (s.map Prod.fst).Nodup) (nz : 0 ∉ s.map Prod.fst) :
    rr a (high x s) <:+: double w ∧
    ∃ S ⊆ mt (double w), 2*(chain a x s).count a ≤ 2*high x s + S.ncard ∧
      (∀ v ∈ S, ∃ y ∈ s.map Prod.fst, Multiset.count (!a) v = 2*y) := by
  induction s generalizing x with
  | nil =>
    refine ⟨chain_run sub,∅,Set.empty_subset _,?_,by simp⟩
    simp [chain,high,R]
  | cons t s ih =>
    have tail : chain a t.2 s <:+: w :=
      List.IsInfix.trans ⟨R a x ++ R (!a) t.1,[],by simp [chain]⟩ sub
    obtain ⟨order,u⟩ := uni
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp sep
    simp only [List.map_cons,List.mem_cons,not_or] at nz
    obtain ⟨rt,S,inc,size,levels⟩ := ih tail u rest nz.2
    have line := chain_line sub (by omega)
    let T := lineSet (double w) a t.1 1 (2*min x t.2)
    have dj : Disjoint T S := by
      rw [Set.disjoint_left]
      intro z zt zs
      obtain ⟨y,mem,eq⟩ := levels z zs
      have e := zt.2.1
      exact absent ((show y=t.1 by omega) ▸ mem)
    refine ⟨?_,T ∪ S,Set.union_subset ls_sub inc,?_,?_⟩
    · rw [high]
      rcases le_total x (high t.2 s) with h|h
      · rw [max_eq_right h]; exact rt
      rw [max_eq_left h]; exact chain_run sub
    · rw [Set.ncard_union_eq dj (ls_fin ..) ((mf _).subset inc)]
      have card : 2*min x t.2 + 1 - 1 ≤ T.ncard := line.size
      have eq : (chain a x (t::s)).count a = x + (chain a t.2 s).count a := by
        cases a <;> simp [chain,R,List.count_replicate]
      rw [eq,high]
      have := high_ge t.2 s
      omega
    rintro v (h|h)
    · exact ⟨t.1,by simp,h.2.1⟩
    obtain ⟨y,m,e⟩ := levels v h
    exact ⟨y,List.mem_cons_of_mem _ m,e⟩

theorem regular_lower {w : Word} {a : Bool} (h : regular w a) (g : regular w (!a)) :
    w.length ≤ numNonequiv (double w) ∧ w.length ≤ numDistinct (double w) := by
  obtain ⟨x,s,sub,eq,uni,sep,nz⟩ := h
  obtain ⟨y,t,sub',eq',uni',sep',nz'⟩ := g
  obtain ⟨ra,S,is',size,_⟩ := chain_count sub uni sep nz
  obtain ⟨rb,T,it,size',_⟩ := chain_count sub' uni' sep' nz'
  have x1 : S.ncard ≤ mcount (double w) := Set.ncard_le_ncard is' (mf _)
  have x2 : T.ncard ≤ mcount (double w) := Set.ncard_le_ncard it (mf _)
  have := budget a ra rb
  have := total w a
  have low : w.length ≤ numNonequiv (double w) := by omega
  exact ⟨low,low.trans (Set.ncard_image_le (squareSet_finite _))⟩

end Extremal.Doubled

namespace Extremal.Profiles
open OMA.S_oeis_a268084 AbelianSquareObstruction

/-- The shorter neighbour of a run of the other letter can be charged
to this run if the next run of the other letter is no shorter. -/
def link (w : Word) (a : Bool) (p y : ℕ) : Prop :=
  ∃ (x z u : ℕ), 0 < y ∧ y ≤ u ∧ 0 < p ∧ p ≤ x ∧ p ≤ z ∧
    (fourB a x y z u <:+: w ∨ fourB a x y z u <:+: w.reverse)

def bucket (w : Word) (a : Bool) (y : ℕ) :=
  {t ∈ mt w | t.count (!a) = 2*y}

theorem finite_bucket (w : Word) (a : Bool) (y : ℕ) :
    (bucket w a y).Finite := (mf w).subset (fun _ h => h.1)

theorem rev {w : Word} : mt w.reverse ⊆ mt w := by
  rintro _ ⟨⟨s,⟨hs,hq⟩,rfl⟩,h⟩
  have hi := hs.reverse
  rw [List.reverse_reverse] at hi
  exact ⟨⟨s.reverse,⟨hi,reverse_square hq⟩,Multiset.coe_eq_coe.mpr (List.reverse_perm s)⟩,h⟩

theorem forward {w : Word} {a : Bool} {x y z u p : ℕ}
    (hy : 0 < y) (le : y ≤ u) (hp : 0 < p) (px : p ≤ x) (pz : p ≤ z)
    (h : fourB a x y z u <:+: w) :
    (p+1)/2 ≤ (bucket w a y).ncard ∧
    (y%2=0 → (bucket w a (y/2)).Nonempty) := by
  have sub : frame a x z 0 (R (!a) y) (R (!a) y) <:+: w := by
    have e : R (!a) u = R (!a) y ++ R (!a) (u-y) := by
      rw [←List.replicate_add,Nat.add_sub_of_le le]
    refine List.IsInfix.trans ⟨[],R (!a) (u-y),?_⟩ h
    rw [fourB,e]
    simp only [frame,R,List.replicate_zero,List.nil_append,List.append_nil,List.append_assoc]
  have line : segment w a y ((z+1)/2) ((z+p)/2) := by
    apply span (x:=0) (y:=0) sub
    all_goals first | omega | cases a <;> simp [R,List.count_replicate]
  constructor
  · have incl : lineSet w a y ((z+1)/2) ((z+p)/2) ⊆ bucket w a y :=
      fun _ e => ⟨e.1,e.2.1⟩
    have := line.size.trans (Set.ncard_le_ncard incl (finite_bucket w a y))
    omega
  intro even
  have f : frame a x 0 z (R (!a) (y/2)) (R (!a) (y/2)) <:+: w := by
    have e : R (!a) y = R (!a) (y/2) ++ R (!a) (y/2) := by
      rw [←List.replicate_add]; congr 1; omega
    refine List.IsInfix.trans ⟨[],R (!a) u,?_⟩ h
    rw [fourB,e]
    simp only [frame,R,List.replicate_zero,List.nil_append,List.append_nil,List.append_assoc]
  have l : segment w a (y/2) 1 1 := by
    apply span (x:=0) (y:=0) f
    all_goals first | omega | cases a <;> simp [R,List.count_replicate]
  obtain ⟨s,hs,_,count⟩ := l 1 le_rfl le_rfl
  exact ⟨s,hs,count⟩

theorem link_bound {w : Word} {a : Bool} {p y : ℕ} (ok : link w a p y) :
    (p+1)/2 ≤ (bucket w a y).ncard ∧
    (y%2=0 → (bucket w a (y/2)).Nonempty) ∧ 0 < y := by
  obtain ⟨x,z,u,hy,le,hp,px,pz,f|f⟩ := ok
  · have q := forward hy le hp px pz f
    exact ⟨q.1,q.2,hy⟩
  have q := forward hy le hp px pz f
  have sub (j : ℕ) : bucket w.reverse a j ⊆ bucket w a j := fun _ h => ⟨rev h.1,h.2⟩
  exact ⟨q.1.trans (Set.ncard_le_ncard (sub y) (finite_bucket w a y)),
    fun e => (q.2 e).mono (sub _),hy⟩

abbrev Links := List (ℕ × ℕ)

def mass : Links → ℕ
  | [] => 0
  | t::s => t.1 + mass s

def value : Links → ℕ
  | [] => 0
  | t::s => (t.1+1)/2 + value s

theorem rounding (s : Links) :
    mass s ≤ 2*value s ∧ (mass s = 2*value s → ∀ p ∈ s.map Prod.fst, p%2=0) := by
  induction s with
  | nil => simp [mass,value]
  | cons t s ih =>
    rw [mass,value]
    have low := ih.1
    refine ⟨by omega,?_⟩
    intro tight p hp
    rcases List.mem_cons.mp hp with eq|mem
    · rw [eq]; omega
    exact ih.2 (by omega) p mem

theorem collect {w : Word} {a : Bool} {s : Links}
    (unique : (s.map Prod.snd).Nodup) (good : ∀ t ∈ s, link w a t.1 t.2) :
    ∃ S ⊆ mt w, value s ≤ S.ncard ∧
      (∀ v ∈ S, ∃ y ∈ s.map Prod.snd, Multiset.count (!a) v = 2*y) := by
  induction s with
  | nil => exact ⟨∅,Set.empty_subset _,Nat.zero_le _,by simp⟩
  | cons t s ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp unique
    obtain ⟨S,inc,size,levels⟩ := ih rest (fun z h => good z (List.mem_cons_of_mem _ h))
    have dj : Disjoint (bucket w a t.2) S := by
      rw [Set.disjoint_left]
      intro v vb vs
      obtain ⟨y,mem,eq⟩ := levels v vs
      have e := vb.2
      exact absent ((show y=t.2 by omega) ▸ mem)
    have hw := (link_bound (good t (by simp))).1
    refine ⟨bucket w a t.2 ∪ S,Set.union_subset (fun _ p => p.1) inc,?_,?_⟩
    · rw [Set.ncard_union_eq dj (finite_bucket ..) ((mf w).subset inc)]
      exact Nat.add_le_add hw size
    rintro v (h|h)
    · exact ⟨t.2,by simp,h.2⟩
    obtain ⟨y,m,e⟩ := levels v h
    exact ⟨y,List.mem_cons_of_mem _ m,e⟩

/-- For one letter, select a longest run and leave at most one shorter
run uncharged. Assign every other run size to a different level of the
opposite letter. Each assignment needs a local four-run witness. -/
structure Profile (w : Word) (a : Bool) where
  peak : ℕ
  skip : ℕ
  entries : Links
  piece : R a peak <:+: w
  short : skip < peak
  total_count : w.count a = peak + skip + mass entries
  unique : (entries.map Prod.snd).Nodup
  good : ∀ t ∈ entries, link w a t.1 t.2
  active : entries ≠ []

theorem value_le {w : Word} {a : Bool} (P : Profile w a) :
    value P.entries ≤ mcount w := by
  obtain ⟨S,inc,size,_⟩ := collect P.unique P.good
  exact size.trans (Set.ncard_le_ncard inc (mf w))

/-- An even smallest level also contributes a type at half that level.
That type does not belong to the previous collection. -/
theorem bonus {w : Word} {a : Bool} (P : Profile w a)
    (even : ∀ y ∈ P.entries.map Prod.snd, y%2=0) :
    value P.entries + 1 ≤ mcount w := by
  classical
  have ex : ∃ y, y ∈ P.entries.map Prod.snd := by
    have h := P.active
    cases e : P.entries with
    | nil => exact (h e).elim
    | cons t s => exact ⟨t.2,by simp⟩
  let y := Nat.find ex
  have hy : y ∈ P.entries.map Prod.snd := Nat.find_spec ex
  obtain ⟨t,m,eq⟩ := List.mem_map.mp hy
  have linky := P.good t m
  rw [eq] at linky
  obtain ⟨_,grant,pos⟩ := link_bound linky
  obtain ⟨z,hz,hc⟩ := grant (even y hy)
  obtain ⟨S,inc,size,levels⟩ := collect P.unique P.good
  have missing : z ∉ S := by
    intro h
    obtain ⟨q,mq,eq'⟩ := levels z h
    exact Nat.find_min ex (show q < y by omega) mq
  have sub : insert z S ⊆ mt w := Set.insert_subset hz inc
  have le := Set.ncard_le_ncard sub (mf w)
  rw [Set.ncard_insert_of_notMem missing ((mf w).subset inc)] at le
  exact le_trans (Nat.add_le_add_right size 1) le

/-- The nonmaximal lengths of the first profile include the levels
charged in the other orientation. -/
def covers {w : Word} {a b : Bool} (P : Profile w a) (Q : Profile w b) : Prop :=
  ∀ y ∈ Q.entries.map Prod.snd, y = P.skip ∨ y ∈ P.entries.map Prod.fst

theorem axis {w : Word} {a : Bool} (P : Profile w a) :
    w.count a + 1 ≤ 2*P.peak + 2*value P.entries := by
  have h := (rounding P.entries).1
  have := P.total_count
  have := P.short
  omega

/-- This weaker version works even without requiring compatibility
between the profiles. At length 4k+3 it already forces k+1 types. -/
theorem weak {w : Word} {a : Bool} (P : Profile w a) (Q : Profile w (!a)) :
    w.length ≤ 4*numNonequiv w + 2 := by
  have := axis P
  have := axis Q
  have := value_le P
  have := value_le Q
  have := budget a P.piece Q.piece
  have := total w a
  omega

theorem slack {w : Word} {a b : Bool} {P : Profile w a} {Q : Profile w b}
    (ok : covers P Q) (odd : P.peak%2=1) :
    w.count a + 2 ≤ 2*P.peak + 2*value P.entries ∨
    value Q.entries + 1 ≤ mcount w := by
  by_cases h : w.count a + 2 ≤ 2*P.peak + 2*value P.entries
  · exact Or.inl h
  have := P.total_count
  have := P.short
  have low := (rounding P.entries).1
  right
  apply bonus
  intro y hy
  rcases ok y hy with e|e
  · omega
  exact (rounding P.entries).2 (by omega) y e

/-- With compatible profiles the bound is the ceiling of n/4.
Neither the number of runs nor the sizes of the runs are bounded. -/
theorem sharp {w : Word} {a : Bool} {P : Profile w a} {Q : Profile w (!a)}
    (ab : covers P Q) (ba : covers Q P) :
    w.length ≤ 4*numNonequiv w ∧ w.length ≤ 4*numDistinct w := by
  suffices h : w.length ≤ 4*numNonequiv w from
    ⟨h,le_trans h (Nat.mul_le_mul_left 4 (Set.ncard_image_le (squareSet_finite w)))⟩
  have := axis P
  have := axis Q
  have := value_le P
  have := value_le Q
  have := budget a P.piece Q.piece
  have := total w a
  by_cases op : P.peak%2 = 1
  · by_cases oq : Q.peak%2 = 1
    · have := slack ab op
      have := slack ba oq
      omega
    omega
  omega

end Extremal.Profiles
