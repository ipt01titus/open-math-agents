import ChessSharedScandinavian

namespace ChessMasterBishopBranch
open OMA.S_wp_first_move_advantage_in_chess ChessSharedScandinavian ChessMoveDecisions ChessRestart
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def nf6 : Move := ⟨(6,7),(5,5),none⟩
def takes : Move := ⟨(5,5),(3,4),none⟩
def bishop : Move := ⟨(5,0),(2,3),none⟩
def recaptured := (early nf6).next takes
def afterBishop := recaptured.next bishop
def observed : List Move := [⟨(3,4),(1,5),none⟩, ⟨(2,6),(2,5),none⟩, ⟨(4,6),(4,5),none⟩, ⟨(3,4),(2,2),none⟩, ⟨(2,7),(4,5),none⟩, ⟨(3,4),(5,5),none⟩]
def unobserved : List Move := [⟨(0,6),(0,4),none⟩, ⟨(0,6),(0,5),none⟩, ⟨(1,6),(1,4),none⟩, ⟨(1,6),(1,5),none⟩, ⟨(1,7),(0,5),none⟩, ⟨(1,7),(2,5),none⟩, ⟨(1,7),(3,6),none⟩, ⟨(2,6),(2,4),none⟩, ⟨(2,7),(3,6),none⟩, ⟨(2,7),(5,4),none⟩, ⟨(2,7),(6,3),none⟩, ⟨(2,7),(7,2),none⟩, ⟨(3,4),(1,3),none⟩, ⟨(3,4),(4,2),none⟩, ⟨(3,4),(5,3),none⟩, ⟨(3,7),(3,5),none⟩, ⟨(3,7),(3,6),none⟩, ⟨(4,6),(4,4),none⟩, ⟨(4,7),(3,6),none⟩, ⟨(5,6),(5,4),none⟩, ⟨(5,6),(5,5),none⟩, ⟨(6,6),(6,4),none⟩, ⟨(6,6),(6,5),none⟩, ⟨(7,6),(7,4),none⟩, ⟨(7,6),(7,5),none⟩, ⟨(7,7),(6,7),none⟩]
def responses := observed ++ unobserved

theorem counts : observed.length = 6 ∧ unobserved.length = 26 ∧ responses.Nodup ∧
    responses.length = 32 ∧ responses.all (fun m => decide (Legal afterBishop.pos m)) := by decide +kernel

theorem complete {m : Move} (hm : Legal afterBishop.pos m) : m ∈ responses := by
  have covers : ChessSparseCandidates.allLegal afterBishop.pos (fun n => decide (n ∈ responses)) := by decide +kernel
  exact of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp covers m hm)

theorem same_recapture (c : Color) (P : Outcome → Prop) :
    Guarantees c P recaptured ↔ Guarantees c P ((late nf6).next takes) :=
  identical_after_reset (by decide : nf6 ∈ shared) (by decide : Legal (early nf6).pos takes) (by decide) c P

theorem both_orders (remaining : ∀ m ∈ responses, Safe .white (afterBishop.next m)) :
    Safe .white recaptured ∧ Safe .white ((late nf6).next takes) := by
  have white : Safe .white recaptured := by
    apply ChessMasterRoot.fold (Step.pick (g := recaptured) (c := .white) (m := bishop) rfl (by decide) ?_)
    apply ChessMasterRoot.fold (Step.cover (g := afterBishop) (c := .white) (m := ⟨(2,6),(2,5),none⟩) (by decide) (by decide) ?_)
    intro m hm
    exact remaining m (complete hm)
  exact ⟨white,(same_recapture .white _).mp white⟩

#print axioms counts
#print axioms complete
#print axioms both_orders
end ChessMasterBishopBranch
