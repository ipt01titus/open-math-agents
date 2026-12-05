import ChessE5Line
import ChessDefenseAdvance

namespace ChessMasterReplay
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate
open ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

structure Ply where
  move : Move
  pos : Position
  clock : Nat
  a : Square
  b : Square

def next (g : Game) (s : Ply) : Game := ⟨s.pos,s.clock,g.pos :: g.earlier⟩
def finish : Game → List Ply → Game
  | g,[] => g
  | g,s :: ss => finish (next g s) ss

def similar (p : Position) (a b : Square) (q : Position) :=
  decide (p.turn = q.turn ∧ p.board a = q.board a ∧ p.board b = q.board b)

theorem no_five {g : Game} {a b : Square}
    (few : ((g.pos::g.earlier).filter (similar g.pos a b)).length < 5) : ¬ Repeated 5 g := by
  rintro ⟨l,sub,ln,same⟩
  have yes : l.filter (similar g.pos a b) = l := by
    apply List.filter_eq_self.mpr
    intro q hq
    have e := same q hq
    simp [similar,e.1,e.2.1]
  have count := (sub.filter (similar g.pos a b)).length_le
  rw [yes,ln] at count
  omega

def valid (g : Game) (s : Ply) :=
  decide (Legal g.pos s.move) && ChessSafetyGraph.posEq (play g.pos s.move) s.pos &&
  decide ((g.next s.move).clock = s.clock) && decide (g.clock < 150) &&
  decide (((g.pos :: g.earlier).filter (similar g.pos s.a s.b)).length < 5)

def verify : Game → List Ply → Bool
  | _,[] => true
  | g,s :: ss => valid g s && verify (next g s) ss

theorem replay {g : Game} {ss : List Ply} (ok : verify g ss = true)
    (can : CanMate (finish g ss).pos) : CanMate g.pos ∧ Played g ss.length (finish g ss) := by
  induction ss generalizing g with
  | nil => exact ⟨can,.stop _⟩
  | cons s rest ih =>
    obtain ⟨v,tail⟩ := Bool.and_eq_true_iff.mp ok
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨⟨⟨⟨legal,board⟩,clock⟩,early⟩,few⟩ := v
    have eq := ChessSafetyGraph.posEq_sound board
    have step : g.next s.move = next g s := ChessGuardedLine.eqGame eq clock rfl
    obtain ⟨future,played⟩ := ih tail can
    have possible := step_mate legal eq future
    refine ⟨possible,.move s.move (ChessGuardedLine.live_of legal (fun hd => hd possible) (no_five few) early) legal ?_⟩
    rw [step]
    exact played

theorem force_claim {g : Game} {c : Color} {m : Move} (turn : g.pos.turn = c) (move : Legal g.pos m)
    (claim : CanClaimDraw g) : Guarantees c (fun o => o = .draw) g := by
  by_cases e : ∃ o, Ended g o
  · obtain ⟨o,he⟩ := e
    apply Guarantees.ended he
    rcases he with ⟨mate,_⟩ | ⟨_,rfl,_⟩
    · exact (mate.2 ⟨m,move⟩).elim
    · rfl
  · exact .claim (fun o h => e ⟨o,h⟩) turn claim rfl

#print axioms replay
#print axioms force_claim
end ChessMasterReplay
