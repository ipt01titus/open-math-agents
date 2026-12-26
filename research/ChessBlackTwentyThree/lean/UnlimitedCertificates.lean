import FiniteCertificates

/-! Indexed certificates for genuinely unlimited waiting. Unlike
FiniteCertificates, *every* legal White move within the capture
budget is checked, including all lower-half moves, and the wait
coordinate in the child certificate is always zero. Cycles are allowed;
the invariant is proved by induction over an arbitrary round count. -/
namespace ChessStaticThreshold
open ChessB7Rules ChessB7Decisions
def unlimitedRowB (rows : Array FinRow) (a : FinRow) : Bool :=
  decide (a.p.turn = .white) && (if 0 < a.d then
    everyAllowed a.p a.q 1 (finEdgeB rows {a with w := 0})
  else true)

def unlimitedGraphB (rows : Array FinRow) : Bool :=
  rows.toList.all (unlimitedRowB rows)

theorem unlimitedGraph_sound (rows : Array FinRow)
    (good : unlimitedGraphB rows = true) (p : Position) (d q : Nat)
    (cover : FinCover rows p d q 0) : AllRounds p d q := by
  apply budget_hub_closed (fun p d q => FinCover rows p d q 0) _ p d q cover
  intro t e r h
  obtain ⟨a,ha,eq,hd,hq,_⟩ := h
  subst t
  have goodRow := List.all_eq_true.mp good a ha
  have turn : a.p.turn = .white := by
    simp only [unlimitedRowB,Bool.and_eq_true,decide_eq_true_eq] at goodRow
    exact goodRow.1
  refine ⟨turn,fun pos m hm cap => ?_⟩
  have ad : 0 < a.d := Nat.lt_of_lt_of_le pos hd
  simp only [unlimitedRowB,if_pos ad,Bool.and_eq_true,decide_eq_true_eq,everyAllowed_iff] at goodRow
  have low : lowerCharge m ≤ 1 := Nat.sub_le 1 (landing m)
  have ok := goodRow.2 m hm (Nat.le_trans cap hq) low
  obtain ⟨nm,rule⟩ := finEdge_sound rows {a with w := 0} m ok
  simp only [Nat.zero_sub] at rule
  refine ⟨nm,fun more has => ?_⟩
  obtain ⟨b,hb,⟨c,hc,eq,bd,bq,bw⟩⟩ := rule (by omega) has
  exact ⟨b,hb,⟨c,hc,eq,Nat.le_trans (Nat.sub_le_sub_right hd _) bd,
    Nat.le_trans (Nat.sub_le_sub_right hq _) bq,Nat.zero_le _⟩⟩

theorem unlimitedCertificate (rows : Array FinRow) (i : Nat)
    (p : Position) (d q : Nat) (good : unlimitedGraphB rows = true)
    (root : finCoverAtB rows i p d q 0 = true) : AllRounds p d q :=
  unlimitedGraph_sound rows good p d q (finCoverAt_sound rows i p d q 0 root)

#print axioms unlimitedGraph_sound
#print axioms unlimitedCertificate
end ChessStaticThreshold
