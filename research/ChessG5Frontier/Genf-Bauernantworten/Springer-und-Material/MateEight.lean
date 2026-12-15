import MatesSeven
/-! Example continuations of the bishop recapture, starting at the ordinary initial game. -/
namespace ChessSevenMates
open OMA.S_wp_first_move_advantage_in_chess ChessSingleVisits ChessCastleTrade
open ChessSparseCandidates ChessMoveDecisions

set_option maxHeartbeats 130000000
set_option maxRecDepth 24000

def eighth : Line :=
  ⟨[bishop,b1c3,⟨(4,7),(3,7),none⟩,⟨(4,3),(4,4),none⟩,⟨(3,7),(2,6),none⟩,
      ⟨(5,0),(1,4),none⟩,⟨(4,6),(3,7),none⟩],[c3d5]⟩

theorem eighth_win :
    Played initial eighth.path ∧ WhiteWins eighth.game ∧
    Ended (eighth.game.next c3d5) .whiteWins := by
  have v : verify eighth = true := by decide +kernel
  obtain ⟨p,_,win,_,finish⟩ := sound v
  exact ⟨p,win,finish c3d5 (by simp [eighth])⟩

def trap (f g : Move) := opening ++ [bishop,f,⟨(3,6),(3,4),none⟩,g,⟨(2,7),(6,3),none⟩,
  ⟨(4,3),(3,4),none⟩,⟨(4,6),(7,3),none⟩]
def pushF : Move := ⟨(5,1),(5,3),none⟩
def pushG : Move := ⟨(6,1),(6,3),none⟩
def traps := [trap pushF pushG,trap pushG pushF]
def trapEnd (xs : List Move) := xs.foldl Game.next initial
def trapCheck (xs : List Move) : Bool :=
  let p := (trapEnd xs).pos
  walk initial xs && decide (p.turn = .white ∧ InCheck p.board p.turn) &&
    allLegal p (fun _ => false)

theorem black_mates (xs : List Move) (hx : xs ∈ traps) :
    Played initial xs ∧ Ended (trapEnd xs) .blackWins := by
  have ok : traps.all trapCheck = true := by decide +kernel
  obtain ⟨a,no⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok xs hx)
  obtain ⟨path,v⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨turn,check⟩ := of_decide_eq_true v
  have mat : Checkmate (trapEnd xs).pos := by
    refine ⟨check,?_⟩
    rintro ⟨m,leg⟩
    exact Bool.false_ne_true ((allLegal_spec ..).mp no m leg)
  have alive : ¬ Dead (trapEnd xs).pos :=
    fun d => d ⟨_,Relation.ReflTransGen.refl,mat⟩
  refine ⟨(walk_sound path alive).1,.inl ⟨mat,?_⟩⟩
  rw [turn]
  rfl

#print axioms eighth_win
#print axioms black_mates
end ChessSevenMates
