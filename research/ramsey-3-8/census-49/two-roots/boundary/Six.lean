import Boundary

/-! The degree-four subgraph on the 31-edge boundary.
Adjacent columns of size three are disjoint in a universe of seven.
A 4-cycle would force two vertices with four common neighbours in the
original graph. A 5-cycle is impossible by counting columns. -/
namespace Sixteen
open SimpleGraph Finset RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

def Short (D : SimpleGraph W) (L : Finset W) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ c ∈ L, D.Adj a c → D.Adj b c →
    ∀ d, D.Adj a d → D.Adj b d → c = d

theorem girth (D : SimpleGraph W) [DecidableRel D.Adj] (L : Finset W)
    (tri : D.CliqueFree 3) (C : W → Finset I) (num : Fintype.card I = 7)
    (col : ∀ a ∈ L, (C a).card = 3) (dis : ∀ a b, D.Adj a b → Disjoint (C a) (C b))
    (no : Short D L) (many : ∀ v ∈ L, 2 ≤ (D.neighborFinset v ∩ L).card)
    (nonempty : L.Nonempty) : 6 ≤ L.card := by
  have meet (a b c : W) (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
      (ab : D.Adj a b) (bc : D.Adj b c) : 2 ≤ (C a ∩ C c).card := by
    have h := card_le_univ ((C a ∪ C c) ∪ C b)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis a b ab,dis c b bc.symm⟩),
        num,col b hb] at h
    have eq := card_union_add_card_inter (C a) (C c)
    rw [col a ha,col c hc] at eq
    omega
  have next (x z : W) (hx : x ∈ L) : ∃ v ∈ L, D.Adj x v ∧ v ≠ z := by
    have pos := many x hx
    obtain ⟨v,hv,hz⟩ := Finset.exists_mem_ne (s := D.neighborFinset x ∩ L)
      (by omega) z
    exact ⟨v,(mem_inter.mp hv).2,(D.mem_neighborFinset ..).mp (mem_inter.mp hv).1,hz⟩
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨b,hb,ab,_⟩ := next a a ha
  obtain ⟨c,hc,bc,ca⟩ := next b a hb
  obtain ⟨d,hd,cd,db⟩ := next c b hc
  obtain ⟨e,he,de,ec⟩ := next d c hd
  obtain ⟨f,hf,ef,fd⟩ := next e d he
  have split (x y z : W) (xy : D.Adj x y) (yz : D.Adj y z) : ¬ D.Adj x z := by
    intro xz
    exact D.isIndepSet_neighborSet_of_triangleFree tri y xy.symm yz xz.ne xz
  have da : d ≠ a := by intro h; exact split a b c ab bc (h ▸ cd.symm)
  have eb : e ≠ b := by intro h; exact split b c d bc cd (h ▸ de.symm)
  have fc : f ≠ c := by intro h; exact split c d e cd de (h ▸ ef.symm)
  have ea : e ≠ a := by
    intro h
    have r := no b hb d hd db.symm c hc bc cd.symm a ab.symm (h ▸ de)
    exact ca r
  have fb : f ≠ b := by
    intro h
    have r := no c hc e he ec.symm d hd cd de.symm b bc.symm (h ▸ ef)
    exact db r
  have fa : f ≠ a := by
    intro h
    have ac := meet a b c ha hb hc ab bc
    have ad := meet a e d ha he hd (h ▸ ef.symm) de.symm
    have sep : Disjoint (C a ∩ C c) (C a ∩ C d) :=
      (dis c d cd).mono inter_subset_right inter_subset_right
    have le := card_le_card (show (C a ∩ C c) ∪ (C a ∩ C d) ⊆ C a from
      union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint sep,col a ha] at le
    omega
  have sub : ({f,e,d,c,b,a} : Finset W) ⊆ L := by
    simp [insert_subset_iff,hf,he,hd,hc,hb,ha]
  have h := card_le_card sub
  simpa [ef.ne.symm,fd,fc,fb,fa,de.ne.symm,ec,eb,ea,cd.ne.symm,db,da,bc.ne.symm,ca,ab.ne.symm] using h

#print axioms girth
end Sixteen
