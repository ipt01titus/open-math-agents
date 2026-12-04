import ChessFifthMoveBranches
import ChessMateHorizon

namespace ChessFifthMoveQuick
open OMA.S_wp_first_move_advantage_in_chess ChessCheckingMate ChessMoveDecisions ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

open ChessFifthMoveBranches

private def v0 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.","p.......","........",".pp.pppp","rn..kbnr"] .white true true true true (some (0,5))
private def g0 : Game := ⟨v0,0,position :: game.earlier⟩
private theorem legal0 : Legal position a7a5 := by decide
private theorem board0 : play position a7a5 = v0 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after0 : game.next a7a5 = g0 := ChessGuardedLine.eqGame board0 (by decide) rfl

private def m1 : Move := ⟨(6,3),(2,7),none⟩
private def v1 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","p.......","........",".pp.pppp","rnQ.kbnr"] .black true true true true none
private def g1 : Game := ⟨v1,1,v0 :: g0.earlier⟩
private theorem legal1 : Legal v0 m1 := by decide
private theorem board1 : play v0 m1 = v1 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after1 : g0.next m1 = g1 := ChessGuardedLine.eqGame board1 (by decide) rfl

private def v2 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.","........","p.......",".pp.pppp","rn..kbnr"] .white true true true true none
private def g2 : Game := ⟨v2,0,position :: game.earlier⟩
private theorem legal2 : Legal position a7a6 := by decide
private theorem board2 : play position a7a6 = v2 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after2 : game.next a7a6 = g2 := ChessGuardedLine.eqGame board2 (by decide) rfl

private def m3 : Move := ⟨(6,3),(2,7),none⟩
private def v3 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","........","p.......",".pp.pppp","rnQ.kbnr"] .black true true true true none
private def g3 : Game := ⟨v3,1,v2 :: g2.earlier⟩
private theorem legal3 : Legal v2 m3 := by decide
private theorem board3 : play v2 m3 = v3 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after3 : g2.next m3 = g3 := ChessGuardedLine.eqGame board3 (by decide) rfl

private def v4 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.",".p......","........","p.p.pppp","rn..kbnr"] .white true true true true (some (1,5))
private def g4 : Game := ⟨v4,0,position :: game.earlier⟩
private theorem legal4 : Legal position b7b5 := by decide
private theorem board4 : play position b7b5 = v4 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after4 : game.next b7b5 = g4 := ChessGuardedLine.eqGame board4 (by decide) rfl

private def m5 : Move := ⟨(6,3),(2,7),none⟩
private def v5 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........",".p......","........","p.p.pppp","rnQ.kbnr"] .black true true true true none
private def g5 : Game := ⟨v5,1,v4 :: g4.earlier⟩
private theorem legal5 : Legal v4 m5 := by decide
private theorem board5 : play v4 m5 = v5 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after5 : g4.next m5 = g5 := ChessGuardedLine.eqGame board5 (by decide) rfl

private def v6 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.","........",".p......","p.p.pppp","rn..kbnr"] .white true true true true none
private def g6 : Game := ⟨v6,0,position :: game.earlier⟩
private theorem legal6 : Legal position b7b6 := by decide
private theorem board6 : play position b7b6 = v6 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after6 : game.next b7b6 = g6 := ChessGuardedLine.eqGame board6 (by decide) rfl

private def m7 : Move := ⟨(6,3),(2,7),none⟩
private def v7 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","........",".p......","p.p.pppp","rnQ.kbnr"] .black true true true true none
private def g7 : Game := ⟨v7,1,v6 :: g6.earlier⟩
private theorem legal7 : Legal v6 m7 := by decide
private theorem board7 : play v6 m7 = v7 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after7 : g6.next m7 = g7 := ChessGuardedLine.eqGame board7 (by decide) rfl

private def v8 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.","..p.....","........","pp..pppp","rn..kbnr"] .white true true true true (some (2,5))
private def g8 : Game := ⟨v8,0,position :: game.earlier⟩
private theorem legal8 : Legal position c7c5 := by decide
private theorem board8 : play position c7c5 = v8 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after8 : game.next c7c5 = g8 := ChessGuardedLine.eqGame board8 (by decide) rfl

private def m9 : Move := ⟨(6,3),(2,7),none⟩
private def v9 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","..p.....","........","pp..pppp","rnQ.kbnr"] .black true true true true none
private def g9 : Game := ⟨v9,1,v8 :: g8.earlier⟩
private theorem legal9 : Legal v8 m9 := by decide
private theorem board9 : play v8 m9 = v9 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after9 : g8.next m9 = g9 := ChessGuardedLine.eqGame board9 (by decide) rfl

private def v10 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.","........","..p.....","pp..pppp","rn..kbnr"] .white true true true true none
private def g10 : Game := ⟨v10,0,position :: game.earlier⟩
private theorem legal10 : Legal position c7c6 := by decide
private theorem board10 : play position c7c6 = v10 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after10 : game.next c7c6 = g10 := ChessGuardedLine.eqGame board10 (by decide) rfl

private def m11 : Move := ⟨(6,3),(2,7),none⟩
private def v11 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","........","..p.....","pp..pppp","rnQ.kbnr"] .black true true true true none
private def g11 : Game := ⟨v11,1,v10 :: g10.earlier⟩
private theorem legal11 : Legal v10 m11 := by decide
private theorem board11 : play v10 m11 = v11 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after11 : g10.next m11 = g11 := ChessGuardedLine.eqGame board11 (by decide) rfl

private def v12 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.","......p.","........","ppp.pp.p","rn..kbnr"] .white true true true true (some (6,5))
private def g12 : Game := ⟨v12,0,position :: game.earlier⟩
private theorem legal12 : Legal position g7g5 := by decide
private theorem board12 : play position g7g5 = v12 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after12 : game.next g7g5 = g12 := ChessGuardedLine.eqGame board12 (by decide) rfl

private def m13 : Move := ⟨(6,3),(2,7),none⟩
private def v13 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","......p.","........","ppp.pp.p","rnQ.kbnr"] .black true true true true none
private def g13 : Game := ⟨v13,1,v12 :: g12.earlier⟩
private theorem legal13 : Legal v12 m13 := by decide
private theorem board13 : play v12 m13 = v13 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after13 : g12.next m13 = g13 := ChessGuardedLine.eqGame board13 (by decide) rfl

private def v14 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.","........","......p.","ppp.pp.p","rn..kbnr"] .white true true true true none
private def g14 : Game := ⟨v14,0,position :: game.earlier⟩
private theorem legal14 : Legal position g7g6 := by decide
private theorem board14 : play position g7g6 = v14 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after14 : game.next g7g6 = g14 := ChessGuardedLine.eqGame board14 (by decide) rfl

private def m15 : Move := ⟨(6,3),(2,7),none⟩
private def v15 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","........","......p.","ppp.pp.p","rnQ.kbnr"] .black true true true true none
private def g15 : Game := ⟨v15,1,v14 :: g14.earlier⟩
private theorem legal15 : Legal v14 m15 := by decide
private theorem board15 : play v14 m15 = v15 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after15 : g14.next m15 = g15 := ChessGuardedLine.eqGame board15 (by decide) rfl

private def v16 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.","........",".....n..","ppp.pppp","rn..kb.r"] .white true true true true none
private def g16 : Game := ⟨v16,1,position :: game.earlier⟩
private theorem legal16 : Legal position g8f6 := by decide
private theorem board16 : play position g8f6 = v16 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after16 : game.next g8f6 = g16 := ChessGuardedLine.eqGame board16 (by decide) rfl

private def m17 : Move := ⟨(6,3),(2,7),none⟩
private def v17 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","........",".....n..","ppp.pppp","rnQ.kb.r"] .black true true true true none
private def g17 : Game := ⟨v17,2,v16 :: g16.earlier⟩
private theorem legal17 : Legal v16 m17 := by decide
private theorem board17 : play v16 m17 = v17 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after17 : g16.next m17 = g17 := ChessGuardedLine.eqGame board17 (by decide) rfl

private def v18 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.","........",".......n","ppp.pppp","rn..kb.r"] .white true true true true none
private def g18 : Game := ⟨v18,1,position :: game.earlier⟩
private theorem legal18 : Legal position g8h6 := by decide
private theorem board18 : play position g8h6 = v18 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after18 : game.next g8h6 = g18 := ChessGuardedLine.eqGame board18 (by decide) rfl

private def m19 : Move := ⟨(6,3),(2,7),none⟩
private def v19 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","........",".......n","ppp.pppp","rnQ.kb.r"] .black true true true true none
private def g19 : Game := ⟨v19,2,v18 :: g18.earlier⟩
private theorem legal19 : Legal v18 m19 := by decide
private theorem board19 : play v18 m19 = v19 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after19 : g18.next m19 = g19 := ChessGuardedLine.eqGame board19 (by decide) rfl

private def v20 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.",".......p","........","ppp.ppp.","rn..kbnr"] .white true true true true (some (7,5))
private def g20 : Game := ⟨v20,0,position :: game.earlier⟩
private theorem legal20 : Legal position h7h5 := by decide
private theorem board20 : play position h7h5 = v20 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after20 : game.next h7h5 = g20 := ChessGuardedLine.eqGame board20 (by decide) rfl

private def m21 : Move := ⟨(6,3),(2,7),none⟩
private def v21 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........",".......p","........","ppp.ppp.","rnQ.kbnr"] .black true true true true none
private def g21 : Game := ⟨v21,1,v20 :: g20.earlier⟩
private theorem legal21 : Legal v20 m21 := by decide
private theorem board21 : play v20 m21 = v21 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after21 : g20.next m21 = g21 := ChessGuardedLine.eqGame board21 (by decide) rfl

private def v22 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.","........",".......p","ppp.ppp.","rn..kbnr"] .white true true true true none
private def g22 : Game := ⟨v22,0,position :: game.earlier⟩
private theorem legal22 : Legal position h7h6 := by decide
private theorem board22 : play position h7h6 = v22 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after22 : game.next h7h6 = g22 := ChessGuardedLine.eqGame board22 (by decide) rfl

private def m23 : Move := ⟨(6,3),(2,7),none⟩
private def v23 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","........",".......p","ppp.ppp.","rnQ.kbnr"] .black true true true true none
private def g23 : Game := ⟨v23,1,v22 :: g22.earlier⟩
private theorem legal23 : Legal v22 m23 := by decide
private theorem board23 : play v22 m23 = v23 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after23 : g22.next m23 = g23 := ChessGuardedLine.eqGame board23 (by decide) rfl

private theorem mate23 : Checkmate v23 := isMate (by decide) (by decide)
private theorem can23 : CanMate v23 := ⟨v23,.refl,mate23⟩
private theorem win23 : ChessMateHorizon.Within 0 g23 := .mate rfl mate23

private theorem can22 : CanMate v22 := step_mate legal23 board23 can23
private theorem win22 : ChessMateHorizon.Within 1 g22 := ChessMateHorizon.own rfl legal23 can22 (by decide) (by decide) (after23 ▸ win23)

private theorem mate21 : Checkmate v21 := isMate (by decide) (by decide)
private theorem can21 : CanMate v21 := ⟨v21,.refl,mate21⟩
private theorem win21 : ChessMateHorizon.Within 0 g21 := .mate rfl mate21

private theorem can20 : CanMate v20 := step_mate legal21 board21 can21
private theorem win20 : ChessMateHorizon.Within 1 g20 := ChessMateHorizon.own rfl legal21 can20 (by decide) (by decide) (after21 ▸ win21)

private theorem mate19 : Checkmate v19 := isMate (by decide) (by decide)
private theorem can19 : CanMate v19 := ⟨v19,.refl,mate19⟩
private theorem win19 : ChessMateHorizon.Within 0 g19 := .mate rfl mate19

private theorem can18 : CanMate v18 := step_mate legal19 board19 can19
private theorem win18 : ChessMateHorizon.Within 1 g18 := ChessMateHorizon.own rfl legal19 can18 (by decide) (by decide) (after19 ▸ win19)

private theorem mate17 : Checkmate v17 := isMate (by decide) (by decide)
private theorem can17 : CanMate v17 := ⟨v17,.refl,mate17⟩
private theorem win17 : ChessMateHorizon.Within 0 g17 := .mate rfl mate17

private theorem can16 : CanMate v16 := step_mate legal17 board17 can17
private theorem win16 : ChessMateHorizon.Within 1 g16 := ChessMateHorizon.own rfl legal17 can16 (by decide) (by decide) (after17 ▸ win17)

private theorem mate15 : Checkmate v15 := isMate (by decide) (by decide)
private theorem can15 : CanMate v15 := ⟨v15,.refl,mate15⟩
private theorem win15 : ChessMateHorizon.Within 0 g15 := .mate rfl mate15

private theorem can14 : CanMate v14 := step_mate legal15 board15 can15
private theorem win14 : ChessMateHorizon.Within 1 g14 := ChessMateHorizon.own rfl legal15 can14 (by decide) (by decide) (after15 ▸ win15)

private theorem mate13 : Checkmate v13 := isMate (by decide) (by decide)
private theorem can13 : CanMate v13 := ⟨v13,.refl,mate13⟩
private theorem win13 : ChessMateHorizon.Within 0 g13 := .mate rfl mate13

private theorem can12 : CanMate v12 := step_mate legal13 board13 can13
private theorem win12 : ChessMateHorizon.Within 1 g12 := ChessMateHorizon.own rfl legal13 can12 (by decide) (by decide) (after13 ▸ win13)

private theorem mate11 : Checkmate v11 := isMate (by decide) (by decide)
private theorem can11 : CanMate v11 := ⟨v11,.refl,mate11⟩
private theorem win11 : ChessMateHorizon.Within 0 g11 := .mate rfl mate11

private theorem can10 : CanMate v10 := step_mate legal11 board11 can11
private theorem win10 : ChessMateHorizon.Within 1 g10 := ChessMateHorizon.own rfl legal11 can10 (by decide) (by decide) (after11 ▸ win11)

private theorem mate9 : Checkmate v9 := isMate (by decide) (by decide)
private theorem can9 : CanMate v9 := ⟨v9,.refl,mate9⟩
private theorem win9 : ChessMateHorizon.Within 0 g9 := .mate rfl mate9

private theorem can8 : CanMate v8 := step_mate legal9 board9 can9
private theorem win8 : ChessMateHorizon.Within 1 g8 := ChessMateHorizon.own rfl legal9 can8 (by decide) (by decide) (after9 ▸ win9)

private theorem mate7 : Checkmate v7 := isMate (by decide) (by decide)
private theorem can7 : CanMate v7 := ⟨v7,.refl,mate7⟩
private theorem win7 : ChessMateHorizon.Within 0 g7 := .mate rfl mate7

private theorem can6 : CanMate v6 := step_mate legal7 board7 can7
private theorem win6 : ChessMateHorizon.Within 1 g6 := ChessMateHorizon.own rfl legal7 can6 (by decide) (by decide) (after7 ▸ win7)

private theorem mate5 : Checkmate v5 := isMate (by decide) (by decide)
private theorem can5 : CanMate v5 := ⟨v5,.refl,mate5⟩
private theorem win5 : ChessMateHorizon.Within 0 g5 := .mate rfl mate5

private theorem can4 : CanMate v4 := step_mate legal5 board5 can5
private theorem win4 : ChessMateHorizon.Within 1 g4 := ChessMateHorizon.own rfl legal5 can4 (by decide) (by decide) (after5 ▸ win5)

private theorem mate3 : Checkmate v3 := isMate (by decide) (by decide)
private theorem can3 : CanMate v3 := ⟨v3,.refl,mate3⟩
private theorem win3 : ChessMateHorizon.Within 0 g3 := .mate rfl mate3

private theorem can2 : CanMate v2 := step_mate legal3 board3 can3
private theorem win2 : ChessMateHorizon.Within 1 g2 := ChessMateHorizon.own rfl legal3 can2 (by decide) (by decide) (after3 ▸ win3)

private theorem mate1 : Checkmate v1 := isMate (by decide) (by decide)
private theorem can1 : CanMate v1 := ⟨v1,.refl,mate1⟩
private theorem win1 : ChessMateHorizon.Within 0 g1 := .mate rfl mate1

private theorem can0 : CanMate v0 := step_mate legal1 board1 can1
private theorem win0 : ChessMateHorizon.Within 1 g0 := ChessMateHorizon.own rfl legal1 can0 (by decide) (by decide) (after1 ▸ win1)

theorem within_a7a5 : ChessMateHorizon.Within 1 (game.next a7a5) := after0 ▸ win0
theorem win_a7a5 : Wins (game.next a7a5) := within_a7a5.wins
theorem within_a7a6 : ChessMateHorizon.Within 1 (game.next a7a6) := after2 ▸ win2
theorem win_a7a6 : Wins (game.next a7a6) := within_a7a6.wins
theorem within_b7b5 : ChessMateHorizon.Within 1 (game.next b7b5) := after4 ▸ win4
theorem win_b7b5 : Wins (game.next b7b5) := within_b7b5.wins
theorem within_b7b6 : ChessMateHorizon.Within 1 (game.next b7b6) := after6 ▸ win6
theorem win_b7b6 : Wins (game.next b7b6) := within_b7b6.wins
theorem within_c7c5 : ChessMateHorizon.Within 1 (game.next c7c5) := after8 ▸ win8
theorem win_c7c5 : Wins (game.next c7c5) := within_c7c5.wins
theorem within_c7c6 : ChessMateHorizon.Within 1 (game.next c7c6) := after10 ▸ win10
theorem win_c7c6 : Wins (game.next c7c6) := within_c7c6.wins
theorem within_g7g5 : ChessMateHorizon.Within 1 (game.next g7g5) := after12 ▸ win12
theorem win_g7g5 : Wins (game.next g7g5) := within_g7g5.wins
theorem mating_play : CanMate position := step_mate legal12 board12 can12
theorem actual_qc8_mate : Checkmate (play (play position g7g5) ⟨(6,3),(2,7),none⟩) := by
  rw [board12]
  exact board13 ▸ mate13
theorem within_g7g6 : ChessMateHorizon.Within 1 (game.next g7g6) := after14 ▸ win14
theorem win_g7g6 : Wins (game.next g7g6) := within_g7g6.wins
theorem within_g8f6 : ChessMateHorizon.Within 1 (game.next g8f6) := after16 ▸ win16
theorem win_g8f6 : Wins (game.next g8f6) := within_g8f6.wins
theorem within_g8h6 : ChessMateHorizon.Within 1 (game.next g8h6) := after18 ▸ win18
theorem win_g8h6 : Wins (game.next g8h6) := within_g8h6.wins
theorem within_h7h5 : ChessMateHorizon.Within 1 (game.next h7h5) := after20 ▸ win20
theorem win_h7h5 : Wins (game.next h7h5) := within_h7h5.wins
theorem within_h7h6 : ChessMateHorizon.Within 1 (game.next h7h6) := after22 ▸ win22
theorem win_h7h6 : Wins (game.next h7h6) := within_h7h6.wins

#print axioms win_a7a5
end ChessFifthMoveQuick
