import Certificate
import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H2_R1

/-! Conditional bridge from a complete support census to the exact remaining
Left to Solve hypothesis. The census premise must be proved separately. -/
namespace RamseyRowCertificate
open Finset SimpleGraph
abbrev Row := Option (Fin 20)
def Represents (A : Row → Finset C) (data : List Nat) : Prop :=
  ∃ (f : V ≃ Row) (e : C ≃ C), ∀ i c, c ∈ decode data i ↔ e c ∈ A (f i)

lemma transport (G : SimpleGraph Row) (A : Row → Finset C)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborSet i)) (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (data : List Nat) (rep : Represents A data) :
    ∃ H : SimpleGraph V, Tri H ∧ Compatible H (decode data) ∧ Hall H (decode data) := by
  classical
  obtain ⟨f,e,m⟩ := rep
  let H := G.comap f
  refine ⟨H,?_,?_,?_⟩
  · intro x y z xz yz xy
    exact (neigh (f z) (show G.Adj _ _ from xz).symm (show G.Adj _ _ from yz).symm
      (show G.Adj _ _ from xy).ne).2 xy
  · intro x y xy
    exact Finset.disjoint_left.mpr fun c hx hy => Finset.disjoint_left.mp (dis _ _ xy) ((m x c).mp hx) ((m y c).mp hy)
  · intro s hs
    have ind : Gᶜ.IsClique (↑(s.map f.toEmbedding) : Set Row) := by
      intro a ha b hb ne
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
      exact ⟨ne,(hs hx hy (fun eq => ne (congrArg f eq))).2⟩
    have same : (s.biUnion (decode data)).map e.toEmbedding = (s.map f.toEmbedding).biUnion A := by
      ext y
      constructor
      · intro h
        obtain ⟨c,hc,rfl⟩ := mem_map.mp h
        obtain ⟨i,hi,hic⟩ := mem_biUnion.mp hc
        exact mem_biUnion.mpr ⟨f i,mem_map.mpr ⟨i,hi,rfl⟩,(m i c).mp hic⟩
      · intro h
        obtain ⟨j,hj,hjy⟩ := mem_biUnion.mp h
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
        exact mem_map.mpr ⟨e.symm y,mem_biUnion.mpr ⟨i,hi,(m i (e.symm y)).mpr (by simpa using hjy)⟩,e.apply_symm_apply _⟩
    have hh := hall _ ind
    rwa [← same,Finset.card_map, Finset.card_map] at hh

def Coverage (cases : List (List Nat × List Nat)) : Prop :=
  ∀ (G : SimpleGraph Row) (A : Row → Finset C),
    (∀ i, Gᶜ.IsClique (G.neighborSet i)) →
    (∀ i j, G.Adj i j → Disjoint (A i) (A j)) →
    (∀ i, 2 ≤ (A i).card) → 48 ≤ (∑ i, (A i).card) → (∑ i, (A i).card) ≤ 49 →
    (∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) →
    ∃ p ∈ cases, Represents A p.1

theorem closes_residual (cases : List (List Nat × List Nat))
    (checked : cases.all validated = true) (cover : Coverage cases) :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H2_R1.H2 := by
  classical
  intro G A neigh dis size lo hi _
  by_contra! h
  obtain ⟨p,hp,rep⟩ := cover G A neigh dis size lo hi h
  obtain ⟨H,ht,hc,hh⟩ := transport G A neigh dis h _ rep
  exact listed_excluded cases checked p hp H ht hc hh
end RamseyRowCertificate
