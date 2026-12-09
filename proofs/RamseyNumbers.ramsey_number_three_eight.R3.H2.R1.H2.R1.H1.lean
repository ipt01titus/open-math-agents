import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H2_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Two saturated color classes meeting in one vertex

Four-color incidence counting from PR #240392 bounds the largest support.
Double counting the surplus above two incidences per row forces a singleton
intersection between two saturated classes, except for a rigid family of
three size-four supports. A fourteen-vertex Ramsey argument rules it out.
Hall's marriage theorem supplies the matching on the exclusive vertices.
-/
-- Credit: @ipt01titus
namespace RamseyPalette
open Finset SimpleGraph
open scoped Classical

abbrev Color := Fin 7
def palettes := (univ : Finset Color).powersetCard 4
def incid (a : Finset Color) := (palettes.filter (fun u => a ⊆ u)).card

lemma palette_count : palettes.card = 35 := by decide +kernel

lemma weight_table : ∀ a : Finset Color, 2 ≤ a.card →
    29 + (if a.card = 2 then 5 else 0) + (if 4 ≤ a.card then 1 else 0)
    ≤ 7 * a.card + 2 * incid a := by decide +kernel

lemma large_table : ∀ a : Finset Color, 4 ≤ a.card →
    incid a ≤ (if a.card = 4 then 1 else 0) := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
def rows (A : V → Finset Color) (u : Finset Color) := univ.filter (fun i => A i ⊆ u)
noncomputable def arcs (G : SimpleGraph V) (s : Finset V) := ∑ i ∈ s, (s.filter (G.Adj i)).card

lemma insert_arcs (G : SimpleGraph V) (s : Finset V) (v : V) (hv : v ∉ s) :
    arcs G (insert v s) = arcs G s + 2*(s.filter (G.Adj v)).card := by
  classical
  have add (i : V) : ((insert v s).filter (G.Adj i)).card =
      (s.filter (G.Adj i)).card + (if G.Adj v i then 1 else 0) := by
    by_cases h : G.Adj v i
    · simp [Finset.filter_insert, h, h.symm, Finset.card_insert_of_notMem, hv, Nat.add_comm]
    · have h' : ¬ G.Adj i v := fun e => h e.symm
      simp [Finset.filter_insert,h,h']
  simp only [arcs, Finset.sum_insert hv, add, Finset.sum_add_distrib, Finset.sum_boole,
    G.loopless.irrefl, if_false, Nat.add_zero, Nat.cast_id, two_mul]
  ac_rfl

lemma many_stable (G : SimpleGraph V) (s : Finset V) :
    ∃ t ⊆ s, Gᶜ.IsClique t ∧ 2*s.card ≤ 2*t.card + arcs G s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp [arcs]⟩
  | @insert v s hv ih =>
    obtain ⟨t,sub,ind,bound⟩ := ih
    rw [Finset.card_insert_of_notMem hv, insert_arcs G s v hv]
    by_cases empty : (s.filter (G.Adj v)).card = 0
    · have vt : v ∉ t := fun h => hv (sub h)
      refine ⟨insert v t,insert_subset_insert v sub,?_,?_⟩
      · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
        refine ⟨ind,fun x hx ne => ⟨ne,fun e => ?_⟩⟩
        have := Finset.mem_filter.mpr ⟨sub hx,e⟩
        exact (Finset.card_ne_zero_of_mem this) empty
      · rw [Finset.card_insert_of_notMem vt]; omega
    · exact ⟨t, sub.trans (subset_insert _ _),ind,by omega⟩

lemma count_filter {X : Type} (s : Finset X) (p : X → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, (if p i then 1 else 0 : ℕ) := by simp

lemma incidence_sum (A : V → Finset Color) :
    (∑ u ∈ palettes, (rows A u).card) = ∑ i, incid (A i) := by
  classical
  simp only [rows, incid, count_filter]
  rw [Finset.sum_comm]

lemma arcs_sum (G : SimpleGraph V) (A : V → Finset Color) :
    (∑ u ∈ palettes, arcs G (rows A u)) =
      ∑ i, ∑ j, if G.Adj i j then incid (A i ∪ A j) else 0 := by
  classical
  have local_eq (u : Finset Color) : arcs G (rows A u) =
      ∑ i, ∑ j, if G.Adj i j ∧ A i ∪ A j ⊆ u then 1 else 0 := by
    unfold arcs rows
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : A i ⊆ u
    · simp [hi,Finset.union_subset_iff, and_comm, Finset.filter_filter]
    · simp [hi,Finset.union_subset_iff]
  simp_rw [local_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : G.Adj i j <;> simp [e,incid,Finset.sum_boole]

lemma pure_row_bound (G : SimpleGraph V) (A : V → Finset Color)
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card) (i j : V) (e : G.Adj i j) :
    incid (A i ∪ A j) ≤ (if (A i).card = 2 ∧ (A j).card = 2 then 1 else 0) := by
  have eq := Finset.card_union_of_disjoint (dis i j e)
  have := size i
  have := size j
  have key := large_table (A i ∪ A j) (by omega)
  split at key <;> split <;> omega

lemma degree_bound (G : SimpleGraph V) (A : V → Finset Color)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) (i : V) :
    G.degree i + (A i).card ≤ 7 := by
  have sub : (G.neighborFinset i).biUnion A ⊆ (A i)ᶜ := by
    intro c hc
    obtain ⟨j,hj,hc⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_compl.mpr (fun hi => Finset.disjoint_left.mp (dis i j ((G.mem_neighborFinset i j).mp hj)) hi hc)
  have h := (hall _ (neigh i)).trans (card_le_card sub)
  rw [G.card_neighborFinset_eq_degree, Finset.card_compl, Fintype.card_fin] at h
  have cap := Finset.card_le_univ (A i)
  simp only [Fintype.card_fin] at cap
  omega

noncomputable def pureDegree (G : SimpleGraph V) (A : V → Finset Color) (i : V) :=
  if (A i).card = 2 then ((G.neighborFinset i).filter (fun j => (A j).card = 2)).card else 0

lemma arcs_cap (G : SimpleGraph V) (A : V → Finset Color)
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card) :
    (∑ u ∈ palettes, arcs G (rows A u)) ≤ ∑ i, pureDegree G A i := by
  classical
  rw [arcs_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : (A i).card = 2
  · have h (j : V) : (if G.Adj i j then incid (A i ∪ A j) else 0) ≤
        (if G.Adj i j ∧ (A j).card = 2 then 1 else 0) := by
      by_cases e : G.Adj i j
      · simpa [e,hi] using pure_row_bound G A dis size i j e
      · simp [e]
    have := Finset.sum_le_sum (s := univ) (fun j _ => h j)
    simpa [pureDegree,hi,Finset.sum_boole,SimpleGraph.neighborFinset_eq_filter,Finset.filter_filter] using this
  · have h (j : V) (e : G.Adj i j) : incid (A i ∪ A j) = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [hi] using pure_row_bound G A dis size i j e)
    simpa [pureDegree,hi] using h

lemma palette_bound (G : SimpleGraph V) (A : V → Finset Color)
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) :
    2 * (∑ i, incid (A i)) ≤ 280 + ∑ u ∈ palettes, arcs G (rows A u) := by
  classical
  have local_bound (u : Finset Color) (hu : u ∈ palettes) : 2 * (rows A u).card ≤ 8 + arcs G (rows A u) := by
    obtain ⟨s,sub,ind,hs⟩ := many_stable G (rows A u)
    have cover : s.biUnion A ⊆ u := by
      intro c hc
      obtain ⟨i,hi,hc⟩ := Finset.mem_biUnion.mp hc
      exact (Finset.mem_filter.mp (sub hi)).2 hc
    have := (hall s ind).trans (Finset.card_le_card cover)
    have four := (Finset.mem_powersetCard.mp hu).2
    omega
  have h := Finset.sum_le_sum local_bound
  rw [← Finset.mul_sum, incidence_sum, Finset.sum_add_distrib] at h
  simpa [palette_count] using h


def fiber (A : V → Finset Color) (c : Color) := univ.filter (fun i => c ∈ A i)
def sur (A : V → Finset Color) (i : V) := (A i).card - 2
def mass (A : V → Finset Color) (c : Color) := ∑ i ∈ fiber A c, sur A i

lemma weighted (A : V → Finset Color) (f : V → ℕ) :
    (∑ c, ∑ i ∈ fiber A c, f i) = ∑ i, (A i).card * f i := by
  classical
  simp only [fiber, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [← Finset.sum_filter]

lemma common_sum (A : V → Finset Color) (c : Color) :
    (∑ b, (fiber A c ∩ fiber A b).card) = ∑ i ∈ fiber A c, (A i).card := by
  classical
  have point (b : Color) : (fiber A c ∩ fiber A b).card =
      ∑ i ∈ fiber A c, (if b ∈ A i then 1 else 0 : ℕ) := by
    rw [sum_boole]
    congr 1
    ext x
    simp [fiber]
  simp_rw [point]
  rw [sum_comm]
  simp

lemma unique_or_extra (G : SimpleGraph V) (A : V → Finset Color)
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (size : ∀ i, 2 ≤ (A i).card) :
    (∀ c, (fiber A c).card ≤ 7) ∧
    (∀ c b, (fiber A c).card = 7 → 1 ≤ (fiber A c ∩ fiber A b).card) := by
  classical
  have stable (c : Color) : Gᶜ.IsClique (fiber A c) := by
    intro x hx y hy hne
    exact ⟨hne,fun h => Finset.disjoint_left.mp (dis x y h) (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩
  have cover (c : Color) := hall _ (stable c)
  constructor
  · intro c
    exact (cover c).trans (Finset.card_le_univ _)
  · intro c b hc
    have eq : (fiber A c).biUnion A = univ :=
      eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa [hc] using cover c))
    have mem : b ∈ (fiber A c).biUnion A := eq ▸ mem_univ b
    obtain ⟨i,hi,bi⟩ := mem_biUnion.mp mem
    exact card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,bi⟩⟩⟩

lemma matching (G : SimpleGraph V) (L R : Finset V) (hL : Gᶜ.IsClique L)
    (hR : Gᶜ.IsClique R) (sizeL : L.card = 7) (sizeR : R.card = 7)
    (bound : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ 7) :
    ∃ f : ↥(L \ R) ≃ ↥(R \ L), ∀ i, G.Adj i.val (f i).val := by
  classical
  let nbr (i : ↥(L \ R)) : Finset ↥(R \ L) := univ.filter (fun j => G.Adj i.val j.val)
  have cond (s : Finset ↥(L \ R)) : s.card ≤ (s.biUnion nbr).card := by
    let x := s.map (Function.Embedding.subtype _)
    let y := (s.biUnion nbr).map (Function.Embedding.subtype _)
    have xsub {i} (hi : i ∈ x) : i ∈ L \ R := by
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact j.property
    have ysub : y ⊆ R := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact (mem_sdiff.mp j.property).1
    have cross {i j} (hi : i ∈ x) (hj : j ∈ R \ y) : Gᶜ.Adj i j := by
      have hy := mem_sdiff.mp hj
      have hx := mem_sdiff.mp (xsub hi)
      refine ⟨fun eq => hx.2 (eq ▸ hy.1),fun adj => ?_⟩
      have jl : j ∉ L := fun jl => (hL hx.1 jl adj.ne).2 adj
      let v : ↥(R \ L) := ⟨j,mem_sdiff.mpr ⟨hy.1,jl⟩⟩
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hi
      exact hy.2 (mem_map.mpr ⟨v,mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,adj⟩⟩,rfl⟩)
    have sep : Disjoint x (R \ y) := disjoint_left.mpr fun i hi hj =>
      (mem_sdiff.mp (xsub hi)).2 (mem_sdiff.mp hj).1
    have stable : Gᶜ.IsClique (↑(x ∪ (R \ y)) : Set V) := by
      intro i hi j hj ne
      rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
      · exact hL (mem_sdiff.mp (xsub hi)).1 (mem_sdiff.mp (xsub hj)).1 ne
      · exact cross hi hj
      · exact (cross hj hi).symm
      · exact hR (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 ne
    have h := bound _ stable
    rw [card_union_of_disjoint sep,card_sdiff_of_subset ysub] at h
    have xc : x.card = s.card := card_map _
    have yc : y.card = (s.biUnion nbr).card := card_map _
    have := card_le_card ysub
    omega
  obtain ⟨f,inj,edge⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp cond
  have card : Fintype.card ↥(L \ R) = Fintype.card ↥(R \ L) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff, Finset.card_sdiff, sizeL, sizeR, Finset.inter_comm L R]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩),
    fun i => (mem_filter.mp (edge i)).2⟩

lemma pure_cap (G : SimpleGraph V) (A : V → Finset Color)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) (i : V) :
    pureDegree G A i ≤ (if (A i).card = 2 then 5 else 0) := by
  by_cases h : (A i).card = 2
  · have le := card_le_card (filter_subset (fun j => (A j).card = 2) (G.neighborFinset i))
    rw [G.card_neighborFinset_eq_degree] at le
    have cap := degree_bound G A neigh dis hall i
    simpa [pureDegree,h] using (show ((G.neighborFinset i).filter _).card ≤ 5 from by omega)
  · simp [pureDegree,h]

lemma max_support (G : SimpleGraph V) (A : V → Finset Color) (order : Fintype.card V = 21)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card)
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (hi : (∑ i, (A i).card) ≤ 49) (v : V) :
    (A v).card ≤ 6 ∧ ((∑ i, (A i).card) = 48 → (A v).card ≤ 5) := by
  let charge (n : ℕ) := (if 7 ≤ n then 19 else if 6 ≤ n then 13 else 0)
  have table : ∀ s : Finset Color, 2 ≤ s.card → 29 + (if s.card = 2 then 5 else 0) + charge s.card ≤
      7*s.card + 2*incid s := by decide +kernel
  have point := sum_le_sum (s := univ) (fun i _ => table (A i) (size i))
  have pure := sum_le_sum (s := univ) (fun i _ => pure_cap G A neigh dis hall i)
  have ar := arcs_cap G A dis size
  have pal := palette_bound G A hall
  simp only [sum_add_distrib, sum_const, card_univ,order,nsmul_eq_mul,← mul_sum] at point
  have one := single_le_sum (f := fun i => charge (A i).card) (fun _ _ => Nat.zero_le _) (mem_univ v)
  have ae : charge (A v).card + 609 ≤ 7 * (∑ i, (A i).card) + 280 := by omega
  by_cases h : 7 ≤ (A v).card
  · simp [charge,h] at ae
    omega
  · by_cases k : 6 ≤ (A v).card
    · simp [charge,h,k] at ae; omega
    · omega

open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3 in
lemma five_on_fourteen : RamseyNumbers.IsGraphRamsey 14 3 5 := by
  classical
  have base : RamseyNumbers.IsGraphRamsey 0 3 0 := by intro H bad; exact bad.2 ∅ ⟨by simp,by simp⟩
  have three : RamseyNumbers.IsGraphRamsey 6 3 3 := triangular_step (triangular_step (triangular_step base))
  have four : RamseyNumbers.IsGraphRamsey 9 3 4 := by
    intro G bad
    have reg (v : Fin 9) : G.degree v = 3 := by
      have u := degree_lt G bad.1 bad.2 v
      have l := nonneighbors_lt three G bad.1 bad.2 v
      rw [G.degree_compl, Fintype.card_fin] at l
      omega
    have parity := G.sum_degrees_eq_twice_card_edges
    simp [reg] at parity
    omega
  exact triangular_step four

lemma quintet (G : SimpleGraph V) (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (s : Finset V) (hs : 14 ≤ s.card) : ∃ t ⊆ s, Gᶜ.IsClique t ∧ t.card = 5 := by
  classical
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 14) (s := s) (by simpa using hs)
  let H := G.comap f
  have tri : H.CliqueFree 3 := by
    intro x h
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := (SimpleGraph.is3Clique_iff.mp h)
    exact (neigh (f a) ((G.mem_neighborFinset _ _).mpr ab) ((G.mem_neighborFinset _ _).mpr ac)
      (show G.Adj _ _ from bc).ne).2 bc
  obtain ⟨u,hu⟩ : ∃ u, Hᶜ.IsNClique 5 u := by
    by_contra! h
    exact five_on_fourteen H ⟨tri,h⟩
  refine ⟨u.map f,fun i hi => ?_,?_,(card_map _).trans hu.card_eq⟩
  · obtain ⟨x,_,rfl⟩ := mem_map.mp hi
    exact hf ⟨x,rfl⟩
  · intro i hi j hj ne
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hj
    exact ⟨ne,(hu.isClique hx hy (fun eq => ne (congrArg f eq))).2⟩

lemma no_three_quads (G : SimpleGraph V) (A : V → Finset Color) (order : Fintype.card V = 21)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (choice : ∀ i, (A i).card = 2 ∨ (A i).card = 4) (wt : (∑ i, (A i).card) = 48) : False := by
  classical
  let large := univ.filter (fun i => (A i).card = 4)
  have decomp (i : V) : (A i).card = 2 + 2*(if (A i).card = 4 then 1 else 0) := by
    rcases choice i with h|h <;> simp [h]
  have totals := sum_congr (s₁ := univ) rfl (fun i _ => decomp i)
  simp only [sum_add_distrib, sum_const, card_univ,order,nsmul_eq_mul,← mul_sum,sum_boole] at totals
  change (∑ i, (A i).card) = 21*2 + 2*large.card at totals
  have three : large.card = 3 := by omega
  have uniqueTable : ∀ s : Finset Color, (s.card = 2 ∨ s.card = 4) →
      incid s + 9*(if s.card = 4 then 1 else 0) = 10 := by decide +kernel
  have vals := sum_congr (s₁ := univ) rfl (fun i _ => uniqueTable (A i) (choice i))
  simp only [sum_add_distrib, sum_const, card_univ,order,nsmul_eq_mul,← mul_sum,sum_boole] at vals
  change (∑ i, incid (A i)) + 9*large.card = 21*10 at vals
  have weight : (∑ i, incid (A i)) = 183 := by omega
  have s1 := palette_bound G A hall
  have s2 := arcs_cap G A dis (fun i => by rcases choice i with h|h <;> omega)
  let clean := univ.filter (fun i => pureDegree G A i = 5)
  have point (i) : pureDegree G A i + 4*(if (A i).card = 4 then 1 else 0) ≤
      4 + (if pureDegree G A i = 5 then 1 else 0) := by
    have h := pure_cap G A neigh dis hall i
    rcases choice i with k|k <;> simp [k] at h ⊢ <;> split <;> omega
  have b := sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_add_distrib, sum_const, card_univ,order,nsmul_eq_mul,← mul_sum,sum_boole] at b
  have big : 14 ≤ clean.card := by
    change (∑ i, pureDegree G A i) + 4*large.card ≤ 21*4 + clean.card at b
    omega
  obtain ⟨t,sub,ind,five⟩ := quintet G neigh clean big
  have allpairs (i) (hi : i ∈ clean) : (A i).card = 2 ∧ ∀ j, G.Adj i j → (A j).card = 2 := by
    have deg := (mem_filter.mp hi).2
    have cap := pure_cap G A neigh dis hall i
    rcases choice i with h|h
    · have eq : ((G.neighborFinset i).filter (fun j => (A j).card = 2)).card = 5 := by simpa [pureDegree,h] using deg
      have small := degree_bound G A neigh dis hall i
      have same := Finset.eq_of_subset_of_card_le (filter_subset (fun j => (A j).card = 2) (G.neighborFinset i))
        (by rw [eq,G.card_neighborFinset_eq_degree]; omega)
      refine ⟨h,fun j adj => ?_⟩
      have mem : j ∈ (G.neighborFinset i).filter (fun k => (A k).card = 2) := by rw [same]; exact (G.mem_neighborFinset i j).mpr adj
      exact (mem_filter.mp mem).2
    · simp [h] at cap
      omega
  have sep : Disjoint t large := disjoint_left.mpr fun i hi hj => by
    have := (allpairs i (sub hi)).1; have := (mem_filter.mp hj).2; omega
  have cross {i j} (hi : i ∈ t) (hj : j ∈ large) : Gᶜ.Adj i j := by
    refine ⟨fun h => disjoint_left.mp sep hi (h ▸ hj),fun e => ?_⟩
    have := (allpairs i (sub hi)).2 j e; have := (mem_filter.mp hj).2; omega
  have stable : Gᶜ.IsClique (↑(t ∪ large) : Set V) := by
    intro i hi j hj ne
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact ind hi hj ne
    · exact cross hi hj
    · exact (cross hj hi).symm
    · refine ⟨ne,fun e => ?_⟩
      have := Finset.card_union_of_disjoint (dis i j e)
      have := Finset.card_le_univ (A i ∪ A j)
      have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2
      simp only [Fintype.card_fin] at *
      omega
  have hh := (hall _ stable).trans (Finset.card_le_univ _)
  rw [card_union_of_disjoint sep,Fintype.card_fin] at hh
  omega

theorem frame_pair (G : SimpleGraph V) (A : V → Finset Color) (order : Fintype.card V = 21)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card)
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (lo : 48 ≤ (∑ i, (A i).card)) (hi : (∑ i, (A i).card) ≤ 49) :
    ∃ a b : Color, a ≠ b ∧ (fiber A a).card = 7 ∧ (fiber A b).card = 7 ∧ (fiber A a ∩ fiber A b).card = 1 := by
  classical
  by_contra! no
  let d (c : Color) := 7 - (fiber A c).card
  let D := ∑ c, d c
  let W := ∑ i, (A i).card
  obtain ⟨cap,meet⟩ := unique_or_extra G A dis hall size
  have bal (c : Color) : (fiber A c).card + d c = 7 := Nat.add_sub_of_le (cap c)
  have wcols : (∑ c, (fiber A c).card) = W := by simpa [W] using weighted A (fun _ => 1)
  have db := sum_congr (s₁ := univ) rfl (fun c _ => bal c)
  rw [sum_add_distrib,wcols] at db
  change W + D = _ at db
  simp at db
  change 48 ≤ W at lo
  change W ≤ 49 at hi
  have dr : D ≤ 1 := by omega
  have sb (i : V) : sur A i + 2 = (A i).card := Nat.sub_add_cancel (size i)
  have es := sum_congr (s₁ := univ) rfl (fun i _ => sb i)
  simp only [sum_add_distrib,sum_const,card_univ,order,nsmul_eq_mul] at es
  change (∑ i, sur A i) + 21*2 = W at es
  have msum := weighted A (sur A)
  change (∑ c, mass A c) = _ at msum
  have ml (c : Color) (hc : (fiber A c).card = 7) : 5 ≤ mass A c + D := by
    have pt (b : Color) : 2 + (if b = c then 5 else 0) ≤ (fiber A c ∩ fiber A b).card + d b := by
      by_cases e : b = c
      · subst b; simp [hc]
      · simp only [e,if_false,Nat.add_zero]
        have yes := meet c b hc
        have h := bal b
        by_cases sat : (fiber A b).card = 7
        · have := no c b (Ne.symm e) hc sat
          omega
        · have := cap b; omega
    have tot := sum_le_sum (s := univ) (fun b _ => pt b)
    simp only [sum_add_distrib, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,common_sum] at tot
    have it : (∑ b : Color, if b = c then 5 else 0) = 5 := by simp
    rw [it] at tot
    have cv := sum_congr (s₁ := fiber A c) rfl (fun i _ => sb i)
    simp only [sum_add_distrib,sum_const,hc,nsmul_eq_mul] at cv
    change mass A c + 7*2 = _ at cv
    change 7*2 + 5 ≤ _ + D at tot
    omega
  have missing (i : V) : ∃ c : Color, c ∉ A i ∧ (fiber A c).card = 7 := by
    by_contra! bad
    have pt (c : Color) : (if c ∈ (A i)ᶜ then 1 else 0 : ℕ) ≤ d c := by
      split
      · next h => have := bad c (mem_compl.mp h); have := bal c; omega
      · omega
    have h := sum_le_sum (s := univ) (fun c _ => pt c)
    simp only [sum_boole,filter_mem_eq_inter,univ_inter,card_compl,Fintype.card_fin] at h
    change 7 - (A i).card ≤ D at h
    have ob := max_support G A order neigh dis size hall hi i
    by_cases w : W = 48
    · have h' := ob.2 w; omega
    · omega
  have small (i : V) : (A i).card ≤ 4 := by
    obtain ⟨c,miss,sat⟩ := missing i
    have hn : i ∉ fiber A c := fun p => miss (mem_filter.mp p).2
    have le := sum_le_sum_of_subset_of_nonneg (f := sur A) (subset_univ (insert i (fiber A c))) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hn] at le
    change sur A i + mass A c ≤ _ at le
    have := ml c sat; have := sb i; omega
  have each (c : Color) : 5-D ≤ mass A c + (5-D)*d c := by
    by_cases sat : (fiber A c).card = 7
    · have := ml c sat; omega
    · have h : 1 ≤ d c := by have := bal c; omega
      exact (Nat.le_mul_of_pos_right _ h).trans (Nat.le_add_left _ _)
  have ev := sum_le_sum (s := univ) (fun c _ => each c)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,←mul_sum] at ev
  change 7*(5-D) ≤ (∑ c, mass A c) + (5-D)*D at ev
  have up (i : V) : (A i).card * sur A i ≤ 4 * sur A i := Nat.mul_le_mul_right _ (small i)
  have ub := sum_le_sum (s := univ) (fun i _ => up i)
  rw [← mul_sum,← msum] at ub
  have one : D = 1 := by
    by_contra! hn
    have z : D = 0 := by omega
    rw [z] at ev
    omega
  rw [one] at ev
  have tight : (∑ i, (A i).card * sur A i) = ∑ i, 4 * sur A i := by
    rw [← msum,← mul_sum]
    omega
  have dich (i : V) : (A i).card = 2 ∨ (A i).card = 4 := by
    by_contra! fail
    have e : (A i).card = 3 := by have := size i; have := small i; omega
    have lt : (A i).card * sur A i < 4 * sur A i := by simp [sur,e]
    exact (ne_of_lt (sum_lt_sum (s := univ) (fun j _ => up j) ⟨i,mem_univ i,lt⟩)) tight
  exact no_three_quads G A order neigh dis hall dich (show W=48 by omega)
end RamseyPalette

open Finset SimpleGraph RamseyPalette
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H2_R1.H1 := by
  classical
  intro G A n dis size lo hi hall
  have neigh (i) : Gᶜ.IsClique (G.neighborFinset i) := by simpa using n i
  obtain ⟨a,b,ab,ca,cb,one⟩ := frame_pair G A (by simp) neigh dis size hall lo hi
  have stable (c : Color) : Gᶜ.IsClique (fiber A c) := by
    intro x hx y hy ne
    exact ⟨ne,fun h => Finset.disjoint_left.mp (dis x y h) (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩
  exact ⟨a,b,ab,ca,cb,one,matching G _ _ (stable a) (stable b) ca cb
    (fun s hs => (hall s hs).trans (card_le_univ _))⟩
