import ChessE5Line

/-! Complete response coverage for the alternative of taking the a8 rook. -/
namespace ChessE5Rook
open OMA.S_wp_first_move_advantage_in_chess ChessCheckingMate ChessMoveDecisions ChessExecutable
open ChessFifthMoveBranches ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def takeRook : Move := ⟨(1,6),(0,7),none⟩

def FreeRook (g : Game) : Prop :=
  (∀ o, ¬ Ended g o) ∧ g.pos.board (1,6) = some ⟨.white,.queen⟩ ∧
  g.pos.board (0,7) = some ⟨.black,.rook⟩ ∧ Legal g.pos takeRook ∧
  (play g.pos takeRook).board (0,7) = some ⟨.white,.queen⟩ ∧
  ∀ reply, Legal (play g.pos takeRook) reply → reply.dst ≠ (0,7)


def reply_g8h6 : Move := ⟨(6,7),(7,5),none⟩
private def p_g8h6 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".......n","pQp.kppp","rn...b.r"] .white true false true false none
private def g_g8h6 : Game := ⟨p_g8h6,1,p13 :: g13.earlier⟩
private def help_g8h6 : List (Move × Position) := [
  (⟨(1,6),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".......n","p.Q.kppp","rn...b.r"] .black true false true false none),
  (⟨(4,6),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".......n","p.Q..ppp","rn..kb.r"] .white true false true false none),
  (⟨(5,0),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...",".......n","p.Q..ppp","rn..kb.r"] .black true false true false none),
  (⟨(1,7),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...",".......n","p.Qn.ppp","r...kb.r"] .white true false true false none),
  (⟨(2,6),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...",".......n","p..Q.ppp","r...kb.r"] .black true false true false none)]
private theorem free_g8h6 : FreeRook (g13.next reply_g8h6) := by
  have board : play p13 reply_g8h6 = p_g8h6 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_g8h6 = g_g8h6 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_g8h6 := matePath_sound (xs := help_g8h6) (by decide)
  have hm : Legal p_g8h6 takeRook := by decide
  refine ⟨live (g := g_g8h6) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_g8h6 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_g8f6 : Move := ⟨(6,7),(5,5),none⟩
private def p_g8f6 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".....n..","pQp.kppp","rn...b.r"] .white true false true false none
private def g_g8f6 : Game := ⟨p_g8f6,1,p13 :: g13.earlier⟩
private def help_g8f6 : List (Move × Position) := [
  (⟨(1,6),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".....n..","p.Q.kppp","rn...b.r"] .black true false true false none),
  (⟨(4,6),(4,5),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","....kn..","p.Q..ppp","rn...b.r"] .white true false true false none),
  (⟨(2,6),(1,5),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".Q..kn..","p....ppp","rn...b.r"] .black true false true false none),
  (⟨(4,5),(3,4),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","...kp...",".Q...n..","p....ppp","rn...b.r"] .white true false true false none),
  (⟨(5,0),(2,3),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","..B.....","...kp...",".Q...n..","p....ppp","rn...b.r"] .black true false true false none)]
private theorem free_g8f6 : FreeRook (g13.next reply_g8f6) := by
  have board : play p13 reply_g8f6 = p_g8f6 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_g8f6 = g_g8f6 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_g8f6 := matePath_sound (xs := help_g8f6) (by decide)
  have hm : Legal p_g8f6 takeRook := by decide
  refine ⟨live (g := g_g8f6) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_g8f6 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_b8d7 : Move := ⟨(1,7),(3,6),none⟩
private def p_b8d7 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","pQpnkppp","r....bnr"] .white true false true false none
private def g_b8d7 : Game := ⟨p_b8d7,1,p13 :: g13.earlier⟩
private def help_b8d7 : List (Move × Position) := [
  (⟨(1,6),(1,3),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........",".Q......","....p...","........","p.pnkppp","r....bnr"] .black true false true false none),
  (⟨(4,6),(4,5),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........",".Q......","....p...","....k...","p.pn.ppp","r....bnr"] .white true false true false none),
  (⟨(1,3),(1,5),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".Q..k...","p.pn.ppp","r....bnr"] .black true false true false none),
  (⟨(4,5),(3,4),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","...kp...",".Q......","p.pn.ppp","r....bnr"] .white true false true false none),
  (⟨(5,0),(2,3),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","..B.....","...kp...",".Q......","p.pn.ppp","r....bnr"] .black true false true false none)]
private theorem free_b8d7 : FreeRook (g13.next reply_b8d7) := by
  have board : play p13 reply_b8d7 = p_b8d7 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_b8d7 = g_b8d7 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_b8d7 := matePath_sound (xs := help_b8d7) (by decide)
  have hm : Legal p_b8d7 takeRook := by decide
  refine ⟨live (g := g_b8d7) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_b8d7 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_b8c6 : Move := ⟨(1,7),(2,5),none⟩
private def p_b8c6 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","..n.....","pQp.kppp","r....bnr"] .white true false true false none
private def g_b8c6 : Game := ⟨p_b8c6,1,p13 :: g13.earlier⟩
private def help_b8c6 : List (Move × Position) := [
  (⟨(1,6),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","..n.....","p.Q.kppp","r....bnr"] .black true false true false none),
  (⟨(4,6),(4,5),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","..n.k...","p.Q..ppp","r....bnr"] .white true false true false none),
  (⟨(2,6),(5,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","..n.k...","p....Qpp","r....bnr"] .black true false true false none),
  (⟨(4,5),(3,5),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","..nk....","p....Qpp","r....bnr"] .white true false true false none),
  (⟨(3,1),(4,3),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPP..P.P","........","....N...","....p...","..nk....","p....Qpp","r....bnr"] .black true false true false none)]
private theorem free_b8c6 : FreeRook (g13.next reply_b8c6) := by
  have board : play p13 reply_b8c6 = p_b8c6 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_b8c6 = g_b8c6 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_b8c6 := matePath_sound (xs := help_b8c6) (by decide)
  have hm : Legal p_b8c6 takeRook := by decide
  refine ⟨live (g := g_b8c6) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_b8c6 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_b8a6 : Move := ⟨(1,7),(0,5),none⟩
private def p_b8a6 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","n.......","pQp.kppp","r....bnr"] .white true false true false none
private def g_b8a6 : Game := ⟨p_b8a6,1,p13 :: g13.earlier⟩
private def help_b8a6 : List (Move × Position) := [
  (⟨(1,6),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","n.......","p.Q.kppp","r....bnr"] .black true false true false none),
  (⟨(4,6),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","n.......","p.Q..ppp","r...kbnr"] .white true false true false none),
  (⟨(5,0),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...","n.......","p.Q..ppp","r...kbnr"] .black true false true false none)]
private theorem free_b8a6 : FreeRook (g13.next reply_b8a6) := by
  have board : play p13 reply_b8a6 = p_b8a6 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_b8a6 = g_b8a6 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_b8a6 := matePath_sound (xs := help_b8a6) (by decide)
  have hm : Legal p_b8a6 takeRook := by decide
  refine ⟨live (g := g_b8a6) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_b8a6 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_e7e8 : Move := ⟨(4,6),(4,7),none⟩
private def p_e7e8 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","pQp..ppp","rn..kbnr"] .white true false true false none
private def g_e7e8 : Game := ⟨p_e7e8,1,p13 :: g13.earlier⟩
private def help_e7e8 : List (Move × Position) := [
  (⟨(1,6),(1,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","p.p..ppp","rQ..kbnr"] .black true false true false none),
  (⟨(4,7),(4,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","p.p.kppp","rQ...bnr"] .white true false true false none),
  (⟨(1,7),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","p.Q.kppp","r....bnr"] .black true false true false none),
  (⟨(4,6),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","p.Q..ppp","r...kbnr"] .white true false true false none),
  (⟨(5,0),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...","........","p.Q..ppp","r...kbnr"] .black true false true false none)]
private theorem free_e7e8 : FreeRook (g13.next reply_e7e8) := by
  have board : play p13 reply_e7e8 = p_e7e8 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_e7e8 = g_e7e8 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_e7e8 := matePath_sound (xs := help_e7e8) (by decide)
  have hm : Legal p_e7e8 takeRook := by decide
  refine ⟨live (g := g_e7e8) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_e7e8 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_e7d8 : Move := ⟨(4,6),(3,7),none⟩
private def p_e7d8 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","pQp..ppp","rn.k.bnr"] .white true false true false none
private def g_e7d8 : Game := ⟨p_e7d8,1,p13 :: g13.earlier⟩
private def help_e7d8 : List (Move × Position) := [
  (⟨(1,6),(1,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","p.p..ppp","rQ.k.bnr"] .black true false true false none),
  (⟨(3,7),(4,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","p.p.kppp","rQ...bnr"] .white true false true false none),
  (⟨(1,7),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","p.Q.kppp","r....bnr"] .black true false true false none),
  (⟨(4,6),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","p.Q..ppp","r...kbnr"] .white true false true false none),
  (⟨(5,0),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...","........","p.Q..ppp","r...kbnr"] .black true false true false none)]
private theorem free_e7d8 : FreeRook (g13.next reply_e7d8) := by
  have board : play p13 reply_e7d8 = p_e7d8 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_e7d8 = g_e7d8 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_e7d8 := matePath_sound (xs := help_e7d8) (by decide)
  have hm : Legal p_e7d8 takeRook := by decide
  refine ⟨live (g := g_e7d8) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_e7d8 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_e7d7 : Move := ⟨(4,6),(3,6),none⟩
private def p_e7d7 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","pQpk.ppp","rn...bnr"] .white true false true false none
private def g_e7d7 : Game := ⟨p_e7d7,1,p13 :: g13.earlier⟩
private def help_e7d7 : List (Move × Position) := [
  (⟨(1,6),(2,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","p.pk.ppp","rnQ..bnr"] .black true false true false none),
  (⟨(3,6),(2,5),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","..k.....","p.p..ppp","rnQ..bnr"] .white true false true false none),
  (⟨(2,7),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","..k.....","p.p..ppp","rn..Qbnr"] .black true false true false none),
  (⟨(2,5),(1,5),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".k......","p.p..ppp","rn..Qbnr"] .white true false true false none),
  (⟨(4,7),(1,4),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........",".Q..p...",".k......","p.p..ppp","rn...bnr"] .black true false true false none)]
private theorem free_e7d7 : FreeRook (g13.next reply_e7d7) := by
  have board : play p13 reply_e7d7 = p_e7d7 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_e7d7 = g_e7d7 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_e7d7 := matePath_sound (xs := help_e7d7) (by decide)
  have hm : Legal p_e7d7 takeRook := by decide
  refine ⟨live (g := g_e7d7) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_e7d7 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_e7f6 : Move := ⟨(4,6),(5,5),none⟩
private def p_e7f6 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".....k..","pQp..ppp","rn...bnr"] .white true false true false none
private def g_e7f6 : Game := ⟨p_e7f6,1,p13 :: g13.earlier⟩
private def help_e7f6 : List (Move × Position) := [
  (⟨(1,6),(2,5),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","..Q..k..","p.p..ppp","rn...bnr"] .black true false true false none),
  (⟨(5,5),(6,4),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p.k.","..Q.....","p.p..ppp","rn...bnr"] .white true false true false none),
  (⟨(2,5),(7,5),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p.k.",".......Q","p.p..ppp","rn...bnr"] .black true false true false none),
  (⟨(6,4),(5,4),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....pk..",".......Q","p.p..ppp","rn...bnr"] .white true false true false none),
  (⟨(5,0),(7,2),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P",".......B","........","....pk..",".......Q","p.p..ppp","rn...bnr"] .black true false true false none)]
private theorem free_e7f6 : FreeRook (g13.next reply_e7f6) := by
  have board : play p13 reply_e7f6 = p_e7f6 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_e7f6 = g_e7f6 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_e7f6 := matePath_sound (xs := help_e7f6) (by decide)
  have hm : Legal p_e7f6 takeRook := by decide
  refine ⟨live (g := g_e7f6) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_e7f6 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_e7e6 : Move := ⟨(4,6),(4,5),none⟩
private def p_e7e6 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","....k...","pQp..ppp","rn...bnr"] .white true false true false none
private def g_e7e6 : Game := ⟨p_e7e6,1,p13 :: g13.earlier⟩
private def help_e7e6 : List (Move × Position) := [
  (⟨(1,6),(1,5),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".Q..k...","p.p..ppp","rn...bnr"] .black true false true false none),
  (⟨(4,5),(3,4),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","...kp...",".Q......","p.p..ppp","rn...bnr"] .white true false true false none),
  (⟨(5,0),(2,3),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","..B.....","...kp...",".Q......","p.p..ppp","rn...bnr"] .black true false true false none)]
private theorem free_e7e6 : FreeRook (g13.next reply_e7e6) := by
  have board : play p13 reply_e7e6 = p_e7e6 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_e7e6 = g_e7e6 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_e7e6 := matePath_sound (xs := help_e7e6) (by decide)
  have hm : Legal p_e7e6 takeRook := by decide
  refine ⟨live (g := g_e7e6) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_e7e6 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_e7d6 : Move := ⟨(4,6),(3,5),none⟩
private def p_e7d6 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","...k....","pQp..ppp","rn...bnr"] .white true false true false none
private def g_e7d6 : Game := ⟨p_e7d6,1,p13 :: g13.earlier⟩
private def help_e7d6 : List (Move × Position) := [
  (⟨(1,6),(1,5),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".Q.k....","p.p..ppp","rn...bnr"] .black true false true false none),
  (⟨(3,5),(3,4),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","...kp...",".Q......","p.p..ppp","rn...bnr"] .white true false true false none),
  (⟨(5,0),(2,3),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","..B.....","...kp...",".Q......","p.p..ppp","rn...bnr"] .black true false true false none)]
private theorem free_e7d6 : FreeRook (g13.next reply_e7d6) := by
  have board : play p13 reply_e7d6 = p_e7d6 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_e7d6 = g_e7d6 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_e7d6 := matePath_sound (xs := help_e7d6) (by decide)
  have hm : Legal p_e7d6 takeRook := by decide
  refine ⟨live (g := g_e7d6) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_e7d6 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_h7h6 : Move := ⟨(7,6),(7,5),none⟩
private def p_h7h6 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".......p","pQp.kpp.","rn...bnr"] .white true false true false none
private def g_h7h6 : Game := ⟨p_h7h6,0,p13 :: g13.earlier⟩
private def help_h7h6 : List (Move × Position) := [
  (⟨(1,6),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".......p","p.Q.kpp.","rn...bnr"] .black true false true false none),
  (⟨(4,6),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".......p","p.Q..pp.","rn..kbnr"] .white true false true false none),
  (⟨(5,0),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...",".......p","p.Q..pp.","rn..kbnr"] .black true false true false none),
  (⟨(1,7),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...",".......p","p.Qn.pp.","r...kbnr"] .white true false true false none),
  (⟨(2,6),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...",".......p","p..Q.pp.","r...kbnr"] .black true false true false none)]
private theorem free_h7h6 : FreeRook (g13.next reply_h7h6) := by
  have board : play p13 reply_h7h6 = p_h7h6 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_h7h6 = g_h7h6 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_h7h6 := matePath_sound (xs := help_h7h6) (by decide)
  have hm : Legal p_h7h6 takeRook := by decide
  refine ⟨live (g := g_h7h6) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_h7h6 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_g7g6 : Move := ⟨(6,6),(6,5),none⟩
private def p_g7g6 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","......p.","pQp.kp.p","rn...bnr"] .white true false true false none
private def g_g7g6 : Game := ⟨p_g7g6,0,p13 :: g13.earlier⟩
private def help_g7g6 : List (Move × Position) := [
  (⟨(1,6),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","......p.","p.Q.kp.p","rn...bnr"] .black true false true false none),
  (⟨(4,6),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","......p.","p.Q..p.p","rn..kbnr"] .white true false true false none),
  (⟨(5,0),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...","......p.","p.Q..p.p","rn..kbnr"] .black true false true false none),
  (⟨(1,7),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...","......p.","p.Qn.p.p","r...kbnr"] .white true false true false none),
  (⟨(2,6),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...","......p.","p..Q.p.p","r...kbnr"] .black true false true false none)]
private theorem free_g7g6 : FreeRook (g13.next reply_g7g6) := by
  have board : play p13 reply_g7g6 = p_g7g6 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_g7g6 = g_g7g6 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_g7g6 := matePath_sound (xs := help_g7g6) (by decide)
  have hm : Legal p_g7g6 takeRook := by decide
  refine ⟨live (g := g_g7g6) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_g7g6 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_f7f6 : Move := ⟨(5,6),(5,5),none⟩
private def p_f7f6 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".....p..","pQp.k.pp","rn...bnr"] .white true false true false none
private def g_f7f6 : Game := ⟨p_f7f6,0,p13 :: g13.earlier⟩
private def help_f7f6 : List (Move × Position) := [
  (⟨(1,6),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".....p..","p.Q.k.pp","rn...bnr"] .black true false true false none),
  (⟨(4,6),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...",".....p..","p.Q...pp","rn..kbnr"] .white true false true false none),
  (⟨(5,0),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...",".....p..","p.Q...pp","rn..kbnr"] .black true false true false none),
  (⟨(1,7),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...",".....p..","p.Qn..pp","r...kbnr"] .white true false true false none),
  (⟨(2,6),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...",".....p..","p..Q..pp","r...kbnr"] .black true false true false none)]
private theorem free_f7f6 : FreeRook (g13.next reply_f7f6) := by
  have board : play p13 reply_f7f6 = p_f7f6 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_f7f6 = g_f7f6 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_f7f6 := matePath_sound (xs := help_f7f6) (by decide)
  have hm : Legal p_f7f6 takeRook := by decide
  refine ⟨live (g := g_f7f6) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_f7f6 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_a7a6 : Move := ⟨(0,6),(0,5),none⟩
private def p_a7a6 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","p.......",".Qp.kppp","rn...bnr"] .white true false true false none
private def g_a7a6 : Game := ⟨p_a7a6,0,p13 :: g13.earlier⟩
private def help_a7a6 : List (Move × Position) := [
  (⟨(1,6),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","p.......","..Q.kppp","rn...bnr"] .black true false true false none),
  (⟨(4,6),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","p.......","..Q..ppp","rn..kbnr"] .white true false true false none),
  (⟨(5,0),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...","p.......","..Q..ppp","rn..kbnr"] .black true false true false none),
  (⟨(1,7),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...","p.......","..Qn.ppp","r...kbnr"] .white true false true false none),
  (⟨(2,6),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p...","p.......","...Q.ppp","r...kbnr"] .black true false true false none)]
private theorem free_a7a6 : FreeRook (g13.next reply_a7a6) := by
  have board : play p13 reply_a7a6 = p_a7a6 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_a7a6 = g_a7a6 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_a7a6 := matePath_sound (xs := help_a7a6) (by decide)
  have hm : Legal p_a7a6 takeRook := by decide
  refine ⟨live (g := g_a7a6) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_a7a6 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_e5e4 : Move := ⟨(4,4),(4,3),none⟩
private def p_e5e4 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","....p...","........","........","pQp.kppp","rn...bnr"] .white true false true false none
private def g_e5e4 : Game := ⟨p_e5e4,0,p13 :: g13.earlier⟩
private def help_e5e4 : List (Move × Position) := [
  (⟨(1,6),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","....p...","........","........","p.Q.kppp","rn...bnr"] .black true false true false none),
  (⟨(4,6),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","....p...","........","........","p.Q..ppp","rn..kbnr"] .white true false true false none),
  (⟨(5,0),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","....p...",".B......","........","p.Q..ppp","rn..kbnr"] .black true false true false none),
  (⟨(1,7),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","....p...",".B......","........","p.Qn.ppp","r...kbnr"] .white true false true false none),
  (⟨(2,6),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","....p...",".B......","........","p..Q.ppp","r...kbnr"] .black true false true false none)]
private theorem free_e5e4 : FreeRook (g13.next reply_e5e4) := by
  have board : play p13 reply_e5e4 = p_e5e4 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_e5e4 = g_e5e4 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_e5e4 := matePath_sound (xs := help_e5e4) (by decide)
  have hm : Legal p_e5e4 takeRook := by decide
  refine ⟨live (g := g_e5e4) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_e5e4 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_h7h5 : Move := ⟨(7,6),(7,4),none⟩
private def p_h7h5 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p..p","........","pQp.kpp.","rn...bnr"] .white true false true false (some (7,5))
private def g_h7h5 : Game := ⟨p_h7h5,0,p13 :: g13.earlier⟩
private def help_h7h5 : List (Move × Position) := [
  (⟨(1,6),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p..p","........","p.Q.kpp.","rn...bnr"] .black true false true false none),
  (⟨(4,6),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p..p","........","p.Q..pp.","rn..kbnr"] .white true false true false none),
  (⟨(5,0),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p..p","........","p.Q..pp.","rn..kbnr"] .black true false true false none),
  (⟨(1,7),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p..p","........","p.Qn.pp.","r...kbnr"] .white true false true false none),
  (⟨(2,6),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p..p","........","p..Q.pp.","r...kbnr"] .black true false true false none)]
private theorem free_h7h5 : FreeRook (g13.next reply_h7h5) := by
  have board : play p13 reply_h7h5 = p_h7h5 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_h7h5 = g_h7h5 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_h7h5 := matePath_sound (xs := help_h7h5) (by decide)
  have hm : Legal p_h7h5 takeRook := by decide
  refine ⟨live (g := g_h7h5) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_h7h5 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_g7g5 : Move := ⟨(6,6),(6,4),none⟩
private def p_g7g5 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p.p.","........","pQp.kp.p","rn...bnr"] .white true false true false (some (6,5))
private def g_g7g5 : Game := ⟨p_g7g5,0,p13 :: g13.earlier⟩
private def help_g7g5 : List (Move × Position) := [
  (⟨(1,6),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p.p.","........","p.Q.kp.p","rn...bnr"] .black true false true false none),
  (⟨(4,6),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p.p.","........","p.Q..p.p","rn..kbnr"] .white true false true false none),
  (⟨(5,0),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p.p.","........","p.Q..p.p","rn..kbnr"] .black true false true false none),
  (⟨(1,7),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p.p.","........","p.Qn.p.p","r...kbnr"] .white true false true false none),
  (⟨(2,6),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..p.p.","........","p..Q.p.p","r...kbnr"] .black true false true false none)]
private theorem free_g7g5 : FreeRook (g13.next reply_g7g5) := by
  have board : play p13 reply_g7g5 = p_g7g5 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_g7g5 = g_g7g5 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_g7g5 := matePath_sound (xs := help_g7g5) (by decide)
  have hm : Legal p_g7g5 takeRook := by decide
  refine ⟨live (g := g_g7g5) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_g7g5 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_f7f5 : Move := ⟨(5,6),(5,4),none⟩
private def p_f7f5 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....pp..","........","pQp.k.pp","rn...bnr"] .white true false true false (some (5,5))
private def g_f7f5 : Game := ⟨p_f7f5,0,p13 :: g13.earlier⟩
private def help_f7f5 : List (Move × Position) := [
  (⟨(1,6),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....pp..","........","p.Q.k.pp","rn...bnr"] .black true false true false none),
  (⟨(4,6),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....pp..","........","p.Q...pp","rn..kbnr"] .white true false true false none),
  (⟨(5,0),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..pp..","........","p.Q...pp","rn..kbnr"] .black true false true false none),
  (⟨(1,7),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..pp..","........","p.Qn..pp","r...kbnr"] .white true false true false none),
  (⟨(2,6),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".B..pp..","........","p..Q..pp","r...kbnr"] .black true false true false none)]
private theorem free_f7f5 : FreeRook (g13.next reply_f7f5) := by
  have board : play p13 reply_f7f5 = p_f7f5 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_f7f5 = g_f7f5 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_f7f5 := matePath_sound (xs := help_f7f5) (by decide)
  have hm : Legal p_f7f5 takeRook := by decide
  refine ⟨live (g := g_f7f5) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_f7f5 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def reply_a7a5 : Move := ⟨(0,6),(0,4),none⟩
private def p_a7a5 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","p...p...","........",".Qp.kppp","rn...bnr"] .white true false true false (some (0,5))
private def g_a7a5 : Game := ⟨p_a7a5,0,p13 :: g13.earlier⟩
private def help_a7a5 : List (Move × Position) := [
  (⟨(1,6),(2,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","p...p...","........","..Q.kppp","rn...bnr"] .black true false true false none),
  (⟨(4,6),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","p...p...","........","..Q..ppp","rn..kbnr"] .white true false true false none),
  (⟨(5,0),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........","pB..p...","........","..Q..ppp","rn..kbnr"] .black true false true false none),
  (⟨(1,7),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........","pB..p...","........","..Qn.ppp","r...kbnr"] .white true false true false none),
  (⟨(2,6),(3,6),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........","pB..p...","........","...Q.ppp","r...kbnr"] .black true false true false none)]
private theorem free_a7a5 : FreeRook (g13.next reply_a7a5) := by
  have board : play p13 reply_a7a5 = p_a7a5 := by apply ChessGuardedLine.eqPosition <;> decide
  have step : g13.next reply_a7a5 = g_a7a5 := ChessGuardedLine.eqGame board (by decide) rfl
  rw [step]
  have can : CanMate p_a7a5 := matePath_sound (xs := help_a7a5) (by decide)
  have hm : Legal p_a7a5 takeRook := by decide
  refine ⟨live (g := g_a7a5) hm can (by decide) (by decide),by decide,by decide,hm,by decide,?_⟩
  have safe : ChessSparseCandidates.allLegal (play p_a7a5 takeRook) (fun a => decide (a.dst ≠ (0,7))) = true := by decide
  exact fun a ha => of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp safe a ha)

def replies : List Move := [reply_g8h6,reply_g8f6,reply_b8d7,reply_b8c6,reply_b8a6,reply_e7e8,reply_e7d8,reply_e7d7,reply_e7f6,reply_e7e6,reply_e7d6,reply_h7h6,reply_g7g6,reply_f7f6,reply_a7a6,reply_e5e4,reply_h7h5,reply_g7g5,reply_f7f5,reply_a7a5]
theorem twenty : replies.length = 20 ∧ replies.Nodup := by decide
theorem reply_iff (m : Move) : Legal p13 m ↔ m ∈ replies := by
  refine ⟨fun hm => covers (by decide) hm,fun mem => ?_⟩
  have h : replies.all (fun m => decide (Legal p13 m)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h _ mem)
theorem free_rook (m : Move) (hm : Legal p13 m) : FreeRook (g13.next m) := by
  have mem := (reply_iff m).mp hm
  simp only [replies,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact free_g8h6
  · exact free_g8f6
  · exact free_b8d7
  · exact free_b8c6
  · exact free_b8a6
  · exact free_e7e8
  · exact free_e7d8
  · exact free_e7d7
  · exact free_e7f6
  · exact free_e7e6
  · exact free_e7d6
  · exact free_h7h6
  · exact free_g7g6
  · exact free_f7f6
  · exact free_a7a6
  · exact free_e5e4
  · exact free_h7h5
  · exact free_g7g5
  · exact free_f7f5
  · exact free_a7a5

/-- Every sufficient continuation after actually taking the rook gives a White
strategy in the original 5...e5 subproblem. Both Black turns exclude draw claims. -/
theorem lift_after_capture (P : Outcome → Prop)
    (tail : ∀ m, Legal p13 m → Guarantees .white P ((g13.next m).next takeRook)) :
    Guarantees .white P (ChessFifthMoveBranches.game.next ChessFifthMoveBranches.e7e5) := by
  change Guarantees .white P (g9.next m10)
  rw [next10]
  apply Guarantees.move m11 live10 rfl legal11
  rw [next11]
  apply Guarantees.reply live11 (by decide) (fun h => (no_claim (g := g11) (by decide) (by decide) h).elim)
  intro k hk
  obtain rfl := only12 k hk
  rw [next12]
  apply Guarantees.move m13 live12 rfl legal13
  rw [next13]
  apply Guarantees.reply live13 (by decide) (fun h => (no_claim (g := g13) (by decide) (by decide) h).elim)
  intro m hm
  obtain ⟨active,_,_,legal,_,_⟩ := free_rook m hm
  exact .move takeRook active rfl legal (tail m hm)

#print axioms free_rook
#print axioms lift_after_capture
end ChessE5Rook
