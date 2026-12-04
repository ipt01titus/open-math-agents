import ChessBlackOpeningPolicy
import ChessBlackThreats

/-! A six-ply certificate from the standard position. After two White moves and the
black knight's round trip, the shield test handles every legal third White move. -/
namespace ChessBlackKnightHold
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessBoundedSearch
open ChessBlackOpeningPolicy

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def second (p : Position) : Bool :=
  (candidates p).all fun m =>
    !decide (PseudoLegal p m) || ChessBlackThreats.check (play (play p m) knightBack)

private def first (i : Fin 20) : Bool := second (play (play initial.pos (opener i)) knightOut)
private theorem branch0 : first 0 = true := by decide
private theorem branch1 : first 1 = true := by decide
private theorem branch2 : first 2 = true := by decide
private theorem branch3 : first 3 = true := by decide
private theorem branch4 : first 4 = true := by decide
private theorem branch5 : first 5 = true := by decide
private theorem branch6 : first 6 = true := by decide
private theorem branch7 : first 7 = true := by decide
private theorem branch8 : first 8 = true := by decide
private theorem branch9 : first 9 = true := by decide
private theorem branch10 : first 10 = true := by decide
private theorem branch11 : first 11 = true := by decide
private theorem branch12 : first 12 = true := by decide
private theorem branch13 : first 13 = true := by decide
private theorem branch14 : first 14 = true := by decide
private theorem branch15 : first 15 = true := by decide
private theorem branch16 : first 16 = true := by decide
private theorem branch17 : first 17 = true := by decide
private theorem branch18 : first 18 = true := by decide
private theorem branch19 : first 19 = true := by decide

private theorem all_first (i : Fin 20) : first i = true := by
  fin_cases i
  · exact branch0
  · exact branch1
  · exact branch2
  · exact branch3
  · exact branch4
  · exact branch5
  · exact branch6
  · exact branch7
  · exact branch8
  · exact branch9
  · exact branch10
  · exact branch11
  · exact branch12
  · exact branch13
  · exact branch14
  · exact branch15
  · exact branch16
  · exact branch17
  · exact branch18
  · exact branch19

/-- All legal third moves by White against the prescribed knight manoeuvre avoid Black checkmate. -/
theorem third_move {a b c : Move} (ha : Legal initial.pos a)
    (hb : Legal (play (play initial.pos a) knightOut) b)
    (hc : Legal (play (play (play (play initial.pos a) knightOut) b) knightBack) c) :
    ¬ Checkmate (play (play (play (play (play initial.pos a) knightOut) b) knightBack) c) := by
  obtain ⟨i,rfl⟩ := every_opener ha
  have passed := List.all_eq_true.mp (all_first i) b (covers hb)
  simp only [hb.1,decide_true,Bool.not_true,Bool.false_or] at passed
  apply ChessBlackThreats.check_sound rfl _ passed hc
  change (if _ then _ else _) = none
  apply if_neg
  rintro ⟨_,wrong,_⟩
  exact (by decide : knightBack.src.2 ≠ pawnRank .black) wrong

private theorem mate_free {g : Game} (turn : g.pos.turn = .black) (safe : ¬ Checkmate g.pos) :
    Held .black 2 g := by
  apply (ChessHorizonParity.skip_last .black 1 g (by simp [ChessHorizonParity.turnAfter,turn,Color.other])).mpr
  refine ⟨fun hm => (safe hm).elim, fun active => ?_⟩
  rw [if_pos turn]
  have existsMove : ∃ m, Legal g.pos m := by
    by_contra absent
    by_cases check : InCheck g.pos.board g.pos.turn
    · exact safe ⟨check,absent⟩
    · exact active.2.1 ⟨check,absent⟩
  obtain ⟨m,hm⟩ := existsMove
  exact Or.inr ⟨m,hm,True.intro⟩

theorem black_six : Held .black 7 initial := by
  apply white_all rfl
  intro a ha
  obtain ⟨out,back⟩ := knight_policy ha
  apply black_pick rfl out
  apply white_all rfl
  intro b hb
  apply black_pick rfl (back b hb)
  apply white_all rfl
  intro c hc
  exact mate_free rfl (third_move ha hb hc)

#print axioms third_move
#print axioms black_six
end ChessBlackKnightHold
