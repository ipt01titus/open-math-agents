import FrameFacts
import Bridge

/-! Necessary conditions on the supports alone. The completeness question
after the kernel-checked exclusions is a finite arithmetic census. -/
namespace RamseyRowCertificate
open Finset SimpleGraph RamseyPalette
open scoped Classical
def pairs (A : Row → Finset C) := univ.filter (fun i => (A i).card = 2)
def uncovered (A : Row → Finset C) (i : Row) : Finset C :=
  univ.filter (fun c => c ∉ A i ∧ (fiber A c).card = 7 ∧
    ∀ j, 3 ≤ (A j).card → Disjoint (A i) (A j) → c ∉ A j)
def need (A : Row → Finset C) (i : Row) : Nat :=
  if (A i).card = 2 then 0 else ((uncovered A i).card+1)/2

def Admissible (A : Row → Finset C) : Prop :=
  (∀ i, 2 ≤ (A i).card) ∧ 48 ≤ (∑ i, (A i).card) ∧ (∑ i, (A i).card) ≤ 49 ∧
  (∀ c, (fiber A c).card ≤ 7) ∧
  (∀ t : Finset Row, (∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ Disjoint (A i) (A j)) →
    t.card ≤ (t.biUnion A).card) ∧
  2*(∑ u ∈ palettes, ((rows A u).card-4)) + ∑ i, need A i ≤ 5*(pairs A).card

lemma covers_missing (G : SimpleGraph Row) (A : Row → Finset C)
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (i : Row) (c : C) (miss : c ∉ A i) (sat : (fiber A c).card = 7) :
    ∃ j, G.Adj i j ∧ c ∈ A j := by
  classical
  by_contra! h
  have stable : Gᶜ.IsClique (↑(insert i (fiber A c)) : Set Row) := by
    rw [coe_insert,SimpleGraph.isClique_insert]
    constructor
    · intro x hx y hy ne
      exact ⟨ne,fun e => Finset.disjoint_left.mp (dis _ _ e) (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩
    · intro j hj ne
      exact ⟨ne,fun e => h j e (mem_filter.mp hj).2⟩
  have bound := (hall _ stable).trans (Finset.card_le_univ _)
  have ni : i ∉ fiber A c := fun p => miss (mem_filter.mp p).2
  rw [card_insert_of_notMem ni,sat,Fintype.card_fin] at bound
  omega

noncomputable def cross (G : SimpleGraph Row) (A : Row → Finset C) (i : Row) :=
  if (A i).card = 2 then 0 else ((G.neighborFinset i).filter (fun j => (A j).card = 2)).card

lemma need_edges (G : SimpleGraph Row) (A : Row → Finset C)
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card)
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) (i : Row) :
    need A i ≤ cross G A i := by
  classical
  by_cases pair : (A i).card = 2
  · simp [need,cross,pair]
  simp only [need,cross,pair,if_false]
  let J := (G.neighborFinset i).filter (fun j => (A j).card = 2)
  have sub : uncovered A i ⊆ J.biUnion A := by
    intro c hc
    obtain ⟨miss,sat,no⟩ := (mem_filter.mp hc).2
    obtain ⟨j,ij,cj⟩ := covers_missing G A dis hall i c miss sat
    have pairj : (A j).card = 2 := by
      by_contra! other
      have := size j; exact no j (by omega) (dis _ _ ij) cj
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨(G.mem_neighborFinset i j).mpr ij,pairj⟩,cj⟩
  have cover := (card_le_card sub).trans (Finset.card_biUnion_le)
  have sum : (∑ j ∈ J, (A j).card) = J.card * 2 := by
    calc _ = ∑ _j ∈ J, 2 := sum_congr rfl fun j hj => (mem_filter.mp hj).2
         _ = _ := by simp
  change _ ≤ J.card
  omega

lemma edge_budget (G : SimpleGraph Row) (A : Row → Finset C)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) :
    (∑ i, pureDegree G A i) + (∑ i, cross G A i) ≤ 5*(pairs A).card := by
  classical
  let back (i : Row) := if (A i).card = 2 then ((G.neighborFinset i).filter (fun j => (A j).card ≠ 2)).card else 0
  have toeq (i : Row) : cross G A i = ∑ j : Row,
      (if (A i).card ≠ 2 ∧ G.Adj i j ∧ (A j).card = 2 then 1 else 0 : ℕ) := by
    by_cases h : (A i).card = 2 <;> simp [cross,h,SimpleGraph.neighborFinset_eq_filter,filter_filter,sum_boole]
  have rev (i : Row) : back i = ∑ j : Row,
      (if (A j).card ≠ 2 ∧ G.Adj j i ∧ (A i).card = 2 then 1 else 0 : ℕ) := by
    by_cases h : (A i).card = 2
    · simp [back,h,SimpleGraph.neighborFinset_eq_filter,filter_filter,sum_boole,G.adj_comm,and_comm]
    · simp [back,h]
  have counts : (∑ i, cross G A i) = ∑ i, back i := by simp_rw [toeq,rev]; rw [sum_comm]
  have localcap (i) : pureDegree G A i + back i ≤ 5*(if (A i).card = 2 then 1 else 0) := by
    by_cases h : (A i).card = 2
    · have eq := Finset.card_filter_add_card_filter_not (s := G.neighborFinset i) (fun j => (A j).card = 2)
      have cap := degree_bound G A neigh dis hall i
      rw [G.card_neighborFinset_eq_degree] at eq
      simpa [pureDegree,back,h] using eq.le.trans (show G.degree i ≤ 5 from by omega)
    · simp [pureDegree,back,h]
  have total := sum_le_sum (s := univ) (fun i _ => localcap i)
  simpa only [sum_add_distrib,←mul_sum,sum_boole,counts,pairs,Nat.cast_id] using total

lemma necessary (G : SimpleGraph Row) (A : Row → Finset C)
    (n : ∀ i, Gᶜ.IsClique (G.neighborSet i)) (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card) (lo : 48 ≤ (∑ i, (A i).card)) (hi : (∑ i, (A i).card) ≤ 49)
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) : Admissible A := by
  classical
  have neigh (i) : Gᶜ.IsClique (G.neighborFinset i) := by simpa using n i
  have cap := (unique_or_extra G A dis hall size).1
  refine ⟨size,lo,hi,cap,?_,?_⟩
  · intro s hs
    exact hall s (fun i hi j hj ne => ⟨ne,fun e => hs i hi j hj ne (dis i j e)⟩)
  · have rowbound (u) (hu : u ∈ palettes) : 2*((rows A u).card-4) ≤ arcs G (rows A u) := by
      obtain ⟨s,sub,ind,bound⟩ := many_stable G (rows A u)
      have subs : s.biUnion A ⊆ u := by
        intro c hc
        obtain ⟨i,hi,hc⟩ := mem_biUnion.mp hc
        exact (mem_filter.mp (sub hi)).2 hc
      have small := (hall s ind).trans (card_le_card subs)
      have four := (mem_powersetCard.mp hu).2
      omega
    have main := sum_le_sum rowbound
    rw [←mul_sum] at main
    have pal := arcs_cap G A dis size
    have mixed := sum_le_sum (s := univ) (fun i _ => need_edges G A dis size hall i)
    have budget := edge_budget G A neigh dis hall
    omega

def ArithmeticCoverage (cases : List (List Nat × List Nat)) : Prop :=
  ∀ A : Row → Finset C, Admissible A → ∃ p ∈ cases, Represents A p.1

theorem closes_from_arithmetic (cases : List (List Nat × List Nat))
    (checked : cases.all validated = true) (cover : ArithmeticCoverage cases) :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H2_R1.H2 :=
  closes_residual cases checked fun G A n dis size lo hi hall =>
    cover A (necessary G A n dis size lo hi hall)
/-- Equal support multiplicities after a color permutation supply a row permutation. -/
lemma represents_of_counts (A : Row → Finset C) (data : List Nat) (e : C ≃ C)
    (h : ∀ t : Finset C, Fintype.card {i : V // (decode data i).map e.toEmbedding = t} =
      Fintype.card {j : Row // A j = t}) : Represents A data := by
  classical
  let f (t : Finset C) := Fintype.equivOfCardEq (h t)
  refine ⟨Equiv.ofFiberEquiv f,e,?_⟩
  intro i c
  have eq := Equiv.ofFiberEquiv_map f i
  change A (Equiv.ofFiberEquiv f i) = (decode data i).map e.toEmbedding at eq
  rw [eq]
  simp

/-- The outstanding statement is entirely about integer multiplicities of subsets of seven colors. -/
def HistogramCoverage (cases : List (List Nat × List Nat)) : Prop :=
  ∀ A : Row → Finset C, Admissible A →
    ∃ p ∈ cases, ∃ e : C ≃ C, ∀ t : Finset C,
      Fintype.card {i : V // (decode p.1 i).map e.toEmbedding = t} = Fintype.card {j : Row // A j = t}

theorem closes_from_histograms (cases : List (List Nat × List Nat))
    (checked : cases.all validated = true) (cover : HistogramCoverage cases) :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H2_R1.H2 := by
  apply closes_from_arithmetic cases checked
  intro A ha
  obtain ⟨p,hp,e,hist⟩ := cover A ha
  exact ⟨p,hp,represents_of_counts A p.1 e hist⟩
end RamseyRowCertificate
