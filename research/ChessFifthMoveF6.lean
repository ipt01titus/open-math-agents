import ChessFifthMoveBranches
import ChessMateHorizon

namespace ChessFifthMoveF6
open OMA.S_wp_first_move_advantage_in_chess ChessCheckingMate ChessMoveDecisions ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

open ChessFifthMoveBranches

private def v0 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.","........",".....p..","ppp.p.pp","rn..kbnr"] .white true true true true none
private def g0 : Game := ⟨v0,0,position :: game.earlier⟩
private theorem legal0 : Legal position f7f6 := by decide
private theorem board0 : play position f7f6 = v0 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after0 : game.next f7f6 = g0 := ChessGuardedLine.eqGame board0 (by decide) rfl

private def m1 : Move := ⟨(6,3),(2,7),none⟩
private def v1 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","........",".....p..","ppp.p.pp","rnQ.kbnr"] .black true true true true none
private def g1 : Game := ⟨v1,1,v0 :: g0.earlier⟩
private theorem legal1 : Legal v0 m1 := by decide
private theorem board1 : play v0 m1 = v1 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after1 : g0.next m1 = g1 := ChessGuardedLine.eqGame board1 (by decide) rfl

private def m2 : Move := ⟨(4,7),(5,6),none⟩
private def v2 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","........",".....p..","ppp.pkpp","rnQ..bnr"] .white true false true false none
private def g2 : Game := ⟨v2,2,v1 :: g1.earlier⟩
private theorem legal2 : Legal v1 m2 := by decide
private theorem board2 : play v1 m2 = v2 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after2 : g1.next m2 = g2 := ChessGuardedLine.eqGame board2 (by decide) rfl

private def m3 : Move := ⟨(5,0),(2,3),none⟩
private def v3 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","..B.....","........",".....p..","ppp.pkpp","rnQ..bnr"] .black true false true false none
private def g3 : Game := ⟨v3,3,v2 :: g2.earlier⟩
private theorem legal3 : Legal v2 m3 := by decide
private theorem board3 : play v2 m3 = v3 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after3 : g2.next m3 = g3 := ChessGuardedLine.eqGame board3 (by decide) rfl

private def m4 : Move := ⟨(5,6),(6,5),none⟩
private def v4 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","..B.....","........",".....pk.","ppp.p.pp","rnQ..bnr"] .white true false true false none
private def g4 : Game := ⟨v4,4,v3 :: g3.earlier⟩
private theorem legal4 : Legal v3 m4 := by decide
private theorem board4 : play v3 m4 = v4 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after4 : g3.next m4 = g4 := ChessGuardedLine.eqGame board4 (by decide) rfl

private def m5 : Move := ⟨(2,7),(6,3),none⟩
private def v5 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","..B...Q.","........",".....pk.","ppp.p.pp","rn...bnr"] .black true false true false none
private def g5 : Game := ⟨v5,5,v4 :: g4.earlier⟩
private theorem legal5 : Legal v4 m5 := by decide
private theorem board5 : play v4 m5 = v5 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after5 : g4.next m5 = g5 := ChessGuardedLine.eqGame board5 (by decide) rfl

private def m6 : Move := ⟨(6,5),(7,5),none⟩
private def v6 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","..B...Q.","........",".....p.k","ppp.p.pp","rn...bnr"] .white true false true false none
private def g6 : Game := ⟨v6,6,v5 :: g5.earlier⟩
private theorem legal6 : Legal v5 m6 := by decide
private theorem board6 : play v5 m6 = v6 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after6 : g5.next m6 = g6 := ChessGuardedLine.eqGame board6 (by decide) rfl

private def m7 : Move := ⟨(3,1),(5,2),none⟩
private def v7 := ChessGuardedLine.snap #["R.B.K.NR","PPP..P.P",".....N..","..B...Q.","........",".....p.k","ppp.p.pp","rn...bnr"] .black true false true false none
private def g7 : Game := ⟨v7,7,v6 :: g6.earlier⟩
private theorem legal7 : Legal v6 m7 := by decide
private theorem board7 : play v6 m7 = v7 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after7 : g6.next m7 = g7 := ChessGuardedLine.eqGame board7 (by decide) rfl

private def m8 : Move := ⟨(6,6),(6,4),none⟩
private def v8 := ChessGuardedLine.snap #["R.B.K.NR","PPP..P.P",".....N..","..B...Q.","......p.",".....p.k","ppp.p..p","rn...bnr"] .white true false true false (some (6,5))
private def g8 : Game := ⟨v8,0,v7 :: g7.earlier⟩
private theorem legal8 : Legal v7 m8 := by decide
private theorem board8 : play v7 m8 = v8 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after8 : g7.next m8 = g8 := ChessGuardedLine.eqGame board8 (by decide) rfl

private def m9 : Move := ⟨(2,0),(6,4),none⟩
private def v9 := ChessGuardedLine.snap #["R...K.NR","PPP..P.P",".....N..","..B...Q.","......B.",".....p.k","ppp.p..p","rn...bnr"] .black true false true false none
private def g9 : Game := ⟨v9,0,v8 :: g8.earlier⟩
private theorem legal9 : Legal v8 m9 := by decide
private theorem board9 : play v8 m9 = v9 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after9 : g8.next m9 = g9 := ChessGuardedLine.eqGame board9 (by decide) rfl

private def m10 : Move := ⟨(7,5),(6,5),none⟩
private def v10 := ChessGuardedLine.snap #["R...K.NR","PPP..P.P",".....N..","..B...Q.","......B.",".....pk.","ppp.p..p","rn...bnr"] .white true false true false none
private def g10 : Game := ⟨v10,1,v9 :: g9.earlier⟩
private theorem legal10 : Legal v9 m10 := by decide
private theorem board10 : play v9 m10 = v10 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after10 : g9.next m10 = g10 := ChessGuardedLine.eqGame board10 (by decide) rfl

private def m11 : Move := ⟨(6,4),(2,0),none⟩
private def v11 := ChessGuardedLine.snap #["R.B.K.NR","PPP..P.P",".....N..","..B...Q.","........",".....pk.","ppp.p..p","rn...bnr"] .black true false true false none
private def g11 : Game := ⟨v11,2,v10 :: g10.earlier⟩
private theorem legal11 : Legal v10 m11 := by decide
private theorem board11 : play v10 m11 = v11 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after11 : g10.next m11 = g11 := ChessGuardedLine.eqGame board11 (by decide) rfl

private def m12 : Move := ⟨(7,5),(6,6),none⟩
private def v12 := ChessGuardedLine.snap #["R...K.NR","PPP..P.P",".....N..","..B...Q.","......B.",".....p..","ppp.p.kp","rn...bnr"] .white true false true false none
private def g12 : Game := ⟨v12,1,v9 :: g9.earlier⟩
private theorem legal12 : Legal v9 m12 := by decide
private theorem board12 : play v9 m12 = v12 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after12 : g9.next m12 = g12 := ChessGuardedLine.eqGame board12 (by decide) rfl

private def m13 : Move := ⟨(6,4),(2,0),none⟩
private def v13 := ChessGuardedLine.snap #["R.B.K.NR","PPP..P.P",".....N..","..B...Q.","........",".....p..","ppp.p.kp","rn...bnr"] .black true false true false none
private def g13 : Game := ⟨v13,2,v12 :: g12.earlier⟩
private theorem legal13 : Legal v12 m13 := by decide
private theorem board13 : play v12 m13 = v13 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after13 : g12.next m13 = g13 := ChessGuardedLine.eqGame board13 (by decide) rfl

private def m14 : Move := ⟨(5,5),(6,4),none⟩
private def v14 := ChessGuardedLine.snap #["R...K.NR","PPP..P.P",".....N..","..B...Q.","......p.",".......k","ppp.p..p","rn...bnr"] .white true false true false none
private def g14 : Game := ⟨v14,0,v9 :: g9.earlier⟩
private theorem legal14 : Legal v9 m14 := by decide
private theorem board14 : play v9 m14 = v14 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after14 : g9.next m14 = g14 := ChessGuardedLine.eqGame board14 (by decide) rfl

private def m15 : Move := ⟨(6,3),(6,4),none⟩
private def v15 := ChessGuardedLine.snap #["R...K.NR","PPP..P.P",".....N..","..B.....","......Q.",".......k","ppp.p..p","rn...bnr"] .black true false true false none
private def g15 : Game := ⟨v15,0,v14 :: g14.earlier⟩
private theorem legal15 : Legal v14 m15 := by decide
private theorem board15 : play v14 m15 = v15 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after15 : g14.next m15 = g15 := ChessGuardedLine.eqGame board15 (by decide) rfl

private def m16 : Move := ⟨(4,6),(4,5),none⟩
private def v16 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","..B.....","........","....pp..","ppp..kpp","rnQ..bnr"] .white true false true false none
private def g16 : Game := ⟨v16,0,v3 :: g3.earlier⟩
private theorem legal16 : Legal v3 m16 := by decide
private theorem board16 : play v3 m16 = v16 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after16 : g3.next m16 = g16 := ChessGuardedLine.eqGame board16 (by decide) rfl

private def m17 : Move := ⟨(2,7),(4,5),none⟩
private def v17 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","..B.....","........","....Qp..","ppp..kpp","rn...bnr"] .black true false true false none
private def g17 : Game := ⟨v17,0,v16 :: g16.earlier⟩
private theorem legal17 : Legal v16 m17 := by decide
private theorem board17 : play v16 m17 = v17 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after17 : g16.next m17 = g17 := ChessGuardedLine.eqGame board17 (by decide) rfl

private def m18 : Move := ⟨(5,6),(6,5),none⟩
private def v18 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","..B.....","........","....Qpk.","ppp...pp","rn...bnr"] .white true false true false none
private def g18 : Game := ⟨v18,1,v17 :: g17.earlier⟩
private theorem legal18 : Legal v17 m18 := by decide
private theorem board18 : play v17 m18 = v18 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after18 : g17.next m18 = g18 := ChessGuardedLine.eqGame board18 (by decide) rfl

private def m19 : Move := ⟨(2,3),(3,2),none⟩
private def v19 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","...B....","........","........","....Qpk.","ppp...pp","rn...bnr"] .black true false true false none
private def g19 : Game := ⟨v19,2,v18 :: g18.earlier⟩
private theorem legal19 : Legal v18 m19 := by decide
private theorem board19 : play v18 m19 = v19 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after19 : g18.next m19 = g19 := ChessGuardedLine.eqGame board19 (by decide) rfl

private def m20 : Move := ⟨(6,5),(6,4),none⟩
private def v20 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","...B....","........","......k.","....Qp..","ppp...pp","rn...bnr"] .white true false true false none
private def g20 : Game := ⟨v20,3,v19 :: g19.earlier⟩
private theorem legal20 : Legal v19 m20 := by decide
private theorem board20 : play v19 m20 = v20 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after20 : g19.next m20 = g20 := ChessGuardedLine.eqGame board20 (by decide) rfl

private def m21 : Move := ⟨(5,1),(5,3),none⟩
private def v21 := ChessGuardedLine.snap #["R.B.K.NR","PPPN...P","...B....",".....P..","......k.","....Qp..","ppp...pp","rn...bnr"] .black true false true false (some (5,2))
private def g21 : Game := ⟨v21,0,v20 :: g20.earlier⟩
private theorem legal21 : Legal v20 m21 := by decide
private theorem board21 : play v20 m21 = v21 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after21 : g20.next m21 = g21 := ChessGuardedLine.eqGame board21 (by decide) rfl

private def m22 : Move := ⟨(6,4),(5,3),none⟩
private def v22 := ChessGuardedLine.snap #["R.B.K.NR","PPPN...P","...B....",".....k..","........","....Qp..","ppp...pp","rn...bnr"] .white true false true false none
private def g22 : Game := ⟨v22,0,v21 :: g21.earlier⟩
private theorem legal22 : Legal v21 m22 := by decide
private theorem board22 : play v21 m22 = v22 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after22 : g21.next m22 = g22 := ChessGuardedLine.eqGame board22 (by decide) rfl

private def m23 : Move := ⟨(6,0),(7,2),none⟩
private def v23 := ChessGuardedLine.snap #["R.B.K..R","PPPN...P","...B...N",".....k..","........","....Qp..","ppp...pp","rn...bnr"] .black true false true false none
private def g23 : Game := ⟨v23,1,v22 :: g22.earlier⟩
private theorem legal23 : Legal v22 m23 := by decide
private theorem board23 : play v22 m23 = v23 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after23 : g22.next m23 = g23 := ChessGuardedLine.eqGame board23 (by decide) rfl

private def m24 : Move := ⟨(6,4),(7,3),none⟩
private def v24 := ChessGuardedLine.snap #["R.B.K.NR","PPPN...P","...B....",".....P.k","........","....Qp..","ppp...pp","rn...bnr"] .white true false true false none
private def g24 : Game := ⟨v24,1,v21 :: g21.earlier⟩
private theorem legal24 : Legal v21 m24 := by decide
private theorem board24 : play v21 m24 = v24 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after24 : g21.next m24 = g24 := ChessGuardedLine.eqGame board24 (by decide) rfl

private def m25 : Move := ⟨(4,5),(7,2),none⟩
private def v25 := ChessGuardedLine.snap #["R.B.K.NR","PPPN...P","...B...Q",".....P.k","........",".....p..","ppp...pp","rn...bnr"] .black true false true false none
private def g25 : Game := ⟨v25,2,v24 :: g24.earlier⟩
private theorem legal25 : Legal v24 m25 := by decide
private theorem board25 : play v24 m25 = v25 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after25 : g24.next m25 = g25 := ChessGuardedLine.eqGame board25 (by decide) rfl

private def m26 : Move := ⟨(6,4),(7,4),none⟩
private def v26 := ChessGuardedLine.snap #["R.B.K.NR","PPPN...P","...B....",".....P..",".......k","....Qp..","ppp...pp","rn...bnr"] .white true false true false none
private def g26 : Game := ⟨v26,1,v21 :: g21.earlier⟩
private theorem legal26 : Legal v21 m26 := by decide
private theorem board26 : play v21 m26 = v26 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after26 : g21.next m26 = g26 := ChessGuardedLine.eqGame board26 (by decide) rfl

private def m27 : Move := ⟨(4,5),(7,2),none⟩
private def v27 := ChessGuardedLine.snap #["R.B.K.NR","PPPN...P","...B...Q",".....P..",".......k",".....p..","ppp...pp","rn...bnr"] .black true false true false none
private def g27 : Game := ⟨v27,2,v26 :: g26.earlier⟩
private theorem legal27 : Legal v26 m27 := by decide
private theorem board27 : play v26 m27 = v27 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after27 : g26.next m27 = g27 := ChessGuardedLine.eqGame board27 (by decide) rfl

private def m28 : Move := ⟨(6,4),(7,5),none⟩
private def v28 := ChessGuardedLine.snap #["R.B.K.NR","PPPN...P","...B....",".....P..","........","....Qp.k","ppp...pp","rn...bnr"] .white true false true false none
private def g28 : Game := ⟨v28,1,v21 :: g21.earlier⟩
private theorem legal28 : Legal v21 m28 := by decide
private theorem board28 : play v21 m28 = v28 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after28 : g21.next m28 = g28 := ChessGuardedLine.eqGame board28 (by decide) rfl

private def m29 : Move := ⟨(4,5),(7,2),none⟩
private def v29 := ChessGuardedLine.snap #["R.B.K.NR","PPPN...P","...B...Q",".....P..","........",".....p.k","ppp...pp","rn...bnr"] .black true false true false none
private def g29 : Game := ⟨v29,2,v28 :: g28.earlier⟩
private theorem legal29 : Legal v28 m29 := by decide
private theorem board29 : play v28 m29 = v29 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after29 : g28.next m29 = g29 := ChessGuardedLine.eqGame board29 (by decide) rfl

private def m30 : Move := ⟨(6,5),(7,4),none⟩
private def v30 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","...B....","........",".......k","....Qp..","ppp...pp","rn...bnr"] .white true false true false none
private def g30 : Game := ⟨v30,3,v19 :: g19.earlier⟩
private theorem legal30 : Legal v19 m30 := by decide
private theorem board30 : play v19 m30 = v30 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after30 : g19.next m30 = g30 := ChessGuardedLine.eqGame board30 (by decide) rfl

private def m31 : Move := ⟨(4,5),(7,2),none⟩
private def v31 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","...B...Q","........",".......k",".....p..","ppp...pp","rn...bnr"] .black true false true false none
private def g31 : Game := ⟨v31,4,v30 :: g30.earlier⟩
private theorem legal31 : Legal v30 m31 := by decide
private theorem board31 : play v30 m31 = v31 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after31 : g30.next m31 = g31 := ChessGuardedLine.eqGame board31 (by decide) rfl

private def m32 : Move := ⟨(7,4),(6,4),none⟩
private def v32 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","...B...Q","........","......k.",".....p..","ppp...pp","rn...bnr"] .white true false true false none
private def g32 : Game := ⟨v32,5,v31 :: g31.earlier⟩
private theorem legal32 : Legal v31 m32 := by decide
private theorem board32 : play v31 m32 = v32 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after32 : g31.next m32 = g32 := ChessGuardedLine.eqGame board32 (by decide) rfl

private def m33 : Move := ⟨(3,1),(1,0),none⟩
private def v33 := ChessGuardedLine.snap #["RNB.K.NR","PPP..P.P","...B...Q","........","......k.",".....p..","ppp...pp","rn...bnr"] .black true false true false none
private def g33 : Game := ⟨v33,6,v32 :: g32.earlier⟩
private theorem legal33 : Legal v32 m33 := by decide
private theorem board33 : play v32 m33 = v33 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after33 : g32.next m33 = g33 := ChessGuardedLine.eqGame board33 (by decide) rfl

private def m34 : Move := ⟨(6,5),(7,5),none⟩
private def v34 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","...B....","........","........","....Qp.k","ppp...pp","rn...bnr"] .white true false true false none
private def g34 : Game := ⟨v34,3,v19 :: g19.earlier⟩
private theorem legal34 : Legal v19 m34 := by decide
private theorem board34 : play v19 m34 = v34 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after34 : g19.next m34 = g34 := ChessGuardedLine.eqGame board34 (by decide) rfl

private def m35 : Move := ⟨(4,5),(7,2),none⟩
private def v35 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","...B...Q","........","........",".....p.k","ppp...pp","rn...bnr"] .black true false true false none
private def g35 : Game := ⟨v35,4,v34 :: g34.earlier⟩
private theorem legal35 : Legal v34 m35 := by decide
private theorem board35 : play v34 m35 = v35 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after35 : g34.next m35 = g35 := ChessGuardedLine.eqGame board35 (by decide) rfl

private def m36 : Move := ⟨(7,5),(6,4),none⟩
private def v36 := ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","...B...Q","........","......k.",".....p..","ppp...pp","rn...bnr"] .white true false true false none
private def g36 : Game := ⟨v36,5,v35 :: g35.earlier⟩
private theorem legal36 : Legal v35 m36 := by decide
private theorem board36 : play v35 m36 = v36 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after36 : g35.next m36 = g36 := ChessGuardedLine.eqGame board36 (by decide) rfl

private def m37 : Move := ⟨(3,1),(1,0),none⟩
private def v37 := ChessGuardedLine.snap #["RNB.K.NR","PPP..P.P","...B...Q","........","......k.",".....p..","ppp...pp","rn...bnr"] .black true false true false none
private def g37 : Game := ⟨v37,6,v36 :: g36.earlier⟩
private theorem legal37 : Legal v36 m37 := by decide
private theorem board37 : play v36 m37 = v37 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem after37 : g36.next m37 = g37 := ChessGuardedLine.eqGame board37 (by decide) rfl

private theorem mate37 : Checkmate v37 := isMate (by decide) (by decide)
private theorem can37 : CanMate v37 := ⟨v37,.refl,mate37⟩
private theorem win37 : ChessMateHorizon.Within 0 g37 := .mate rfl mate37

private theorem can36 : CanMate v36 := step_mate legal37 board37 can37
private theorem win36 : ChessMateHorizon.Within 1 g36 := ChessMateHorizon.own rfl legal37 can36 (by decide) (by decide) (after37 ▸ win37)

private theorem can35 : CanMate v35 := step_mate legal36 board36 can36
private theorem win35 : ChessMateHorizon.Within 2 g35 := by
  apply ChessMateHorizon.reply rfl legal36 can35 (by decide) (by decide)
  intro x hx
  have listed : x ∈ ([m36] : List Move) := covers (by decide) hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact after36 ▸ win36

private theorem can34 : CanMate v34 := step_mate legal35 board35 can35
private theorem win34 : ChessMateHorizon.Within 3 g34 := ChessMateHorizon.own rfl legal35 can34 (by decide) (by decide) (after35 ▸ win35)

private theorem mate33 : Checkmate v33 := isMate (by decide) (by decide)
private theorem can33 : CanMate v33 := ⟨v33,.refl,mate33⟩
private theorem win33 : ChessMateHorizon.Within 0 g33 := .mate rfl mate33

private theorem can32 : CanMate v32 := step_mate legal33 board33 can33
private theorem win32 : ChessMateHorizon.Within 1 g32 := ChessMateHorizon.own rfl legal33 can32 (by decide) (by decide) (after33 ▸ win33)

private theorem can31 : CanMate v31 := step_mate legal32 board32 can32
private theorem win31 : ChessMateHorizon.Within 2 g31 := by
  apply ChessMateHorizon.reply rfl legal32 can31 (by decide) (by decide)
  intro x hx
  have listed : x ∈ ([m32] : List Move) := covers (by decide) hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact after32 ▸ win32

private theorem can30 : CanMate v30 := step_mate legal31 board31 can31
private theorem win30 : ChessMateHorizon.Within 3 g30 := ChessMateHorizon.own rfl legal31 can30 (by decide) (by decide) (after31 ▸ win31)

private theorem mate29 : Checkmate v29 := isMate (by decide) (by decide)
private theorem can29 : CanMate v29 := ⟨v29,.refl,mate29⟩
private theorem win29 : ChessMateHorizon.Within 0 g29 := .mate rfl mate29

private theorem can28 : CanMate v28 := step_mate legal29 board29 can29
private theorem win28 : ChessMateHorizon.Within 1 g28 := ChessMateHorizon.own rfl legal29 can28 (by decide) (by decide) (after29 ▸ win29)

private theorem mate27 : Checkmate v27 := isMate (by decide) (by decide)
private theorem can27 : CanMate v27 := ⟨v27,.refl,mate27⟩
private theorem win27 : ChessMateHorizon.Within 0 g27 := .mate rfl mate27

private theorem can26 : CanMate v26 := step_mate legal27 board27 can27
private theorem win26 : ChessMateHorizon.Within 1 g26 := ChessMateHorizon.own rfl legal27 can26 (by decide) (by decide) (after27 ▸ win27)

private theorem mate25 : Checkmate v25 := isMate (by decide) (by decide)
private theorem can25 : CanMate v25 := ⟨v25,.refl,mate25⟩
private theorem win25 : ChessMateHorizon.Within 0 g25 := .mate rfl mate25

private theorem can24 : CanMate v24 := step_mate legal25 board25 can25
private theorem win24 : ChessMateHorizon.Within 1 g24 := ChessMateHorizon.own rfl legal25 can24 (by decide) (by decide) (after25 ▸ win25)

private theorem mate23 : Checkmate v23 := isMate (by decide) (by decide)
private theorem can23 : CanMate v23 := ⟨v23,.refl,mate23⟩
private theorem win23 : ChessMateHorizon.Within 0 g23 := .mate rfl mate23

private theorem can22 : CanMate v22 := step_mate legal23 board23 can23
private theorem win22 : ChessMateHorizon.Within 1 g22 := ChessMateHorizon.own rfl legal23 can22 (by decide) (by decide) (after23 ▸ win23)

private theorem can21 : CanMate v21 := step_mate legal22 board22 can22
private theorem win21 : ChessMateHorizon.Within 2 g21 := by
  apply ChessMateHorizon.reply rfl legal22 can21 (by decide) (by decide)
  intro x hx
  have listed : x ∈ ([m22,m24,m26,m28] : List Move) := covers (by decide) hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact after22 ▸ win22
  · exact after24 ▸ win24
  · exact after26 ▸ win26
  · exact after28 ▸ win28

private theorem can20 : CanMate v20 := step_mate legal21 board21 can21
private theorem win20 : ChessMateHorizon.Within 3 g20 := ChessMateHorizon.own rfl legal21 can20 (by decide) (by decide) (after21 ▸ win21)

private theorem can19 : CanMate v19 := step_mate legal20 board20 can20
private theorem win19 : ChessMateHorizon.Within 4 g19 := by
  apply ChessMateHorizon.reply rfl legal20 can19 (by decide) (by decide)
  intro x hx
  have listed : x ∈ ([m20,m30,m34] : List Move) := covers (by decide) hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact after20 ▸ win20
  · exact after30 ▸ win30
  · exact after34 ▸ win34

private theorem can18 : CanMate v18 := step_mate legal19 board19 can19
private theorem win18 : ChessMateHorizon.Within 5 g18 := ChessMateHorizon.own rfl legal19 can18 (by decide) (by decide) (after19 ▸ win19)

private theorem can17 : CanMate v17 := step_mate legal18 board18 can18
private theorem win17 : ChessMateHorizon.Within 6 g17 := by
  apply ChessMateHorizon.reply rfl legal18 can17 (by decide) (by decide)
  intro x hx
  have listed : x ∈ ([m18] : List Move) := covers (by decide) hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact after18 ▸ win18

private theorem can16 : CanMate v16 := step_mate legal17 board17 can17
private theorem win16 : ChessMateHorizon.Within 7 g16 := ChessMateHorizon.own rfl legal17 can16 (by decide) (by decide) (after17 ▸ win17)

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

private theorem can9 : CanMate v9 := step_mate legal10 board10 can10
private theorem win9 : ChessMateHorizon.Within 2 g9 := by
  apply ChessMateHorizon.reply rfl legal10 can9 (by decide) (by decide)
  intro x hx
  have listed : x ∈ ([m10,m12,m14] : List Move) := covers (by decide) hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact after10 ▸ win10
  · exact after12 ▸ win12
  · exact after14 ▸ win14

private theorem can8 : CanMate v8 := step_mate legal9 board9 can9
private theorem win8 : ChessMateHorizon.Within 3 g8 := ChessMateHorizon.own rfl legal9 can8 (by decide) (by decide) (after9 ▸ win9)

private theorem can7 : CanMate v7 := step_mate legal8 board8 can8
private theorem win7 : ChessMateHorizon.Within 4 g7 := by
  apply ChessMateHorizon.reply rfl legal8 can7 (by decide) (by decide)
  intro x hx
  have listed : x ∈ ([m8] : List Move) := covers (by decide) hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact after8 ▸ win8

private theorem can6 : CanMate v6 := step_mate legal7 board7 can7
private theorem win6 : ChessMateHorizon.Within 5 g6 := ChessMateHorizon.own rfl legal7 can6 (by decide) (by decide) (after7 ▸ win7)

private theorem can5 : CanMate v5 := step_mate legal6 board6 can6
private theorem win5 : ChessMateHorizon.Within 6 g5 := by
  apply ChessMateHorizon.reply rfl legal6 can5 (by decide) (by decide)
  intro x hx
  have listed : x ∈ ([m6] : List Move) := covers (by decide) hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact after6 ▸ win6

private theorem can4 : CanMate v4 := step_mate legal5 board5 can5
private theorem win4 : ChessMateHorizon.Within 7 g4 := ChessMateHorizon.own rfl legal5 can4 (by decide) (by decide) (after5 ▸ win5)

private theorem can3 : CanMate v3 := step_mate legal4 board4 can4
private theorem win3 : ChessMateHorizon.Within 8 g3 := by
  apply ChessMateHorizon.reply rfl legal4 can3 (by decide) (by decide)
  intro x hx
  have listed : x ∈ ([m4,m16] : List Move) := covers (by decide) hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl
  · exact after4 ▸ win4
  · exact after16 ▸ win16

private theorem can2 : CanMate v2 := step_mate legal3 board3 can3
private theorem win2 : ChessMateHorizon.Within 9 g2 := ChessMateHorizon.own rfl legal3 can2 (by decide) (by decide) (after3 ▸ win3)

private theorem can1 : CanMate v1 := step_mate legal2 board2 can2
private theorem win1 : ChessMateHorizon.Within 10 g1 := by
  apply ChessMateHorizon.reply rfl legal2 can1 (by decide) (by decide)
  intro x hx
  have listed : x ∈ ([m2] : List Move) := covers (by decide) hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact after2 ▸ win2

private theorem can0 : CanMate v0 := step_mate legal1 board1 can1
private theorem win0 : ChessMateHorizon.Within 11 g0 := ChessMateHorizon.own rfl legal1 can0 (by decide) (by decide) (after1 ▸ win1)

theorem within_f7f6 : ChessMateHorizon.Within 11 (game.next f7f6) := after0 ▸ win0
theorem win_f7f6 : Wins (game.next f7f6) := within_f7f6.wins

#print axioms win_f7f6
end ChessFifthMoveF6
