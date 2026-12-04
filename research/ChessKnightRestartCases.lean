import ChessOpeningReturns
import ChessRootRestarts
import ChessFifthMoveFrontier

namespace ChessKnightRestartCases
open OMA.S_wp_first_move_advantage_in_chess ChessBlackOpeningPolicy ChessOpeningReturns
open ChessCheckingMate ChessMoveDecisions ChessExecutable ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

def g1 (i : Fin 20) := initial.next (opener i)
def g2 (i j : Fin 20) := (g1 i).next (answer j)
def g3 (i j : Fin 20) := (g2 i j).next (back (opener i))
def g4 (i j : Fin 20) := (g3 i j).next (back (answer j))

theorem black_leaf {i j : Fin 20} (wi : 16 ≤ i.val) (bj : 16 ≤ j.val) :
    ChessRootRestarts.OneBack .black (g3 i j) :=
  .inr ⟨rfl,back (answer j),(restore wi bj).2.1,(restore wi bj).2.2⟩

private theorem mate_possible : CanMate initial.pos := by
  by_contra no
  have played := ChessFifthMoveFrontier.real_game
  cases played with
  | move m l legal _ =>
    exact l .draw (.inr ⟨fun ck => ck.2 ⟨m,legal⟩,rfl,.inr (.inl no)⟩)

private theorem fresh_prefix (i j : Fin 20) (wi : 16 ≤ i.val) (bj : 16 ≤ j.val) :
    unique (g1 i) ∧ unique (g2 i j) ∧ unique (g3 i j) ∧
    (g1 i).clock < 99 ∧ (g2 i j).clock < 99 ∧ (g3 i j).clock < 99 := by
  have checked : ∀ i j : Fin 20, 16 ≤ i.val → 16 ≤ j.val →
      unique (g1 i) ∧ unique (g2 i j) ∧ unique (g3 i j) ∧
      (g1 i).clock < 99 ∧ (g2 i j).clock < 99 ∧ (g3 i j).clock < 99 := by decide +kernel
  exact checked i j wi bj

theorem actual_round {i j : Fin 20} (wi : 16 ≤ i.val) (bj : 16 ≤ j.val) :
    Played initial 4 (g4 i j) ∧ (g4 i j).pos = initial.pos ∧ (g4 i j).clock = 4 := by
  obtain ⟨l1,l2⟩ := indexed i j
  obtain ⟨l3,l4,board⟩ := restore wi bj
  obtain ⟨u1,u2,u3,c1,c2,c3⟩ := fresh_prefix i j wi bj
  have mate3 := step_mate l4 board mate_possible
  have mate2 := step_mate l3 rfl mate3
  have mate1 := step_mate l2 rfl mate2
  have clocks : ∀ i j : Fin 20, 16 ≤ i.val → 16 ≤ j.val → (g4 i j).clock = 4 := by decide +kernel
  refine ⟨?_,board,clocks i j wi bj⟩
  apply Played.move (opener i) (live (g := initial) l1 mate_possible (by decide) (by decide)) l1
  apply Played.move (answer j) (live (g := g1 i) l2 mate1 u1 c1) l2
  apply Played.move (back (opener i)) (live (g := g2 i j) l3 mate2 u2 c2) l3
  apply Played.move (back (answer j)) (live (g := g3 i j) l4 mate3 u3 c3) l4
  exact .stop _

#print axioms actual_round
#print axioms black_leaf
end ChessKnightRestartCases
