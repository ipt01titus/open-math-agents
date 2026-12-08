import ChessChainEndpoint
import ChessHistoryDominanceOrder
import ChessSingleVisits

namespace ChessEndpointTempo
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRepairs ChessRestart ChessRankSwap ChessSparseCandidates

/-- A candidate black response and the second half of its white imitation. -/
structure Route where
  response : Move
  finish : Move

def direct (g : Game) (u : Move) (r : Route) := (g.next u).next r.response
def delayed (g : Game) (s v : Move) (r : Route) := ((g.next s).next v).next r.finish

def link (g : Game) (s v : Move) (r : Route) : Bool :=
  let d := direct g (mv v) r
  let e := delayed g s v r
  decide (Legal g.pos (mv v) ∧ Legal ((g.next s).next v).pos r.finish ∧
    ChessSingleVisits.distinctEarlier d ∧ d.clock ≤ e.clock) &&
    ChessFrontierSame.samePosition (pos d.pos) e.pos

def works (g : Game) (s : Move) (r : Route) : Bool :=
  allLegal g.pos (fun u => decide (Legal (g.next u).pos r.response)) &&
  allLegal (g.next s).pos (fun v => !decide (Legal (g.next s).pos v) || link g s v r)

def covered (g : Game) (routes : List Route) : Prop := ∀ u, Legal g.pos u →
  ∃ r ∈ routes, Safe .black (direct g u r)

theorem draw_of_cover {g : Game} {s : Move} {routes : List Route}
    (turn : g.pos.turn = .white) (start : Legal g.pos s)
    (probe : Legal (g.next s).pos (mv s))
    (checked : ∀ r ∈ routes, works g s r = true) (holds : covered g routes) :
    Safe .white g ∧ Safe .black g := by
  have tb (u : Move) : (g.next u).pos.turn = .black := by
    change g.pos.turn.other = .black; rw [turn]; rfl
  constructor
  · apply pick turn start
    apply face (m := mv s) (by rw [tb]; decide) probe
    intro v lv
    obtain ⟨seed,member,_⟩ := holds s start
    have paired (r : Route) (hr : r ∈ routes) : link g s v r = true := by
      have a := (allLegal_spec ..).mp (Bool.and_eq_true_iff.mp (checked r hr)).2 v lv
      simpa [lv] using a
    have lu := (of_decide_eq_true (Bool.and_eq_true_iff.mp (paired seed member)).1).1
    obtain ⟨r,hr,safe⟩ := holds (mv v) lu
    obtain ⟨facts,same⟩ := Bool.and_eq_true_iff.mp (paired r hr)
    obtain ⟨_,lf,distinct,clock⟩ := of_decide_eq_true facts
    apply pick (m := r.finish) (by change g.pos.turn.other.other = .white; rw [turn]; rfl) lf
    have fresh := (ChessSingleVisits.forget .black _ (ChessSingleVisits.of_distinct _ distinct)).mp safe
    have swapped := (ChessRankSwap.freshSwap .black _ _).mpr fresh
    exact ChessHistoryDominanceOrder.from_fresh (ChessFrontierSame.sound same) clock .white swapped
  · apply face (m := s) (by rw [turn]; decide) start
    intro u lu
    obtain ⟨r,hr,safe⟩ := holds u lu
    exact pick (tb _) ((allLegal_spec ..).mp (Bool.and_eq_true_iff.mp (checked r hr)).1 u lu |> of_decide_eq_true) safe

#print axioms draw_of_cover
end ChessEndpointTempo
