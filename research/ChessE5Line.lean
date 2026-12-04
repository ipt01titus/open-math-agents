import ChessFourPlyPerpetual
import ChessFifthMoveFrontier

/-! A forcing draw on a reachable branch of the previously unresolved 5...e5 reply. -/
namespace ChessE5Line
open OMA.S_wp_first_move_advantage_in_chess ChessCheckingMate ChessMoveDecisions ChessExecutable
open ChessFifthMoveBranches ChessFourPlyPerpetual
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def matePath (p : Position) : List (Move × Position) → Bool
  | [] => decide (InCheck p.board p.turn) && ChessSparseCandidates.allLegal p (fun _ => false)
  | (m,q)::rest => decide (Legal p m) && ChessSafetyGraph.posEq (play p m) q && matePath q rest

theorem matePath_sound {p : Position} {xs : List (Move × Position)} (h : matePath p xs = true) :
    CanMate p := by
  induction xs generalizing p with
  | nil =>
    obtain ⟨check,empty⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨p,.refl,isMate (of_decide_eq_true check) empty⟩
  | cons a rest ih =>
    obtain ⟨m,q⟩ := a
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨legal,board⟩ := Bool.and_eq_true_iff.mp first
    exact step_mate (of_decide_eq_true legal) (ChessSafetyGraph.posEq_sound board) (ih tail)

abbrev p9 := ChessFifthMoveBranches.position
abbrev g9 := ChessFifthMoveBranches.game


/-- e5 -/
def m10 : Move := ⟨(4,6),(4,4),none⟩
def p10 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","......Q.","....p...","........","ppp..ppp","rn..kbnr"] .white true true true true (some (4,5))
theorem legal10 : Legal p9 m10 := by decide
theorem board10 : play p9 m10 = p10 := by apply ChessGuardedLine.eqPosition <;> decide
def g10 : Game := ⟨p10,0,p9 :: g9.earlier⟩
theorem next10 : g9.next m10 = g10 := ChessGuardedLine.eqGame board10 (by decide) rfl

/-- Qc8+ -/
def m11 : Move := ⟨(6,3),(2,7),none⟩
def p11 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","ppp..ppp","rnQ.kbnr"] .black true true true true none
theorem legal11 : Legal p10 m11 := by decide
theorem board11 : play p10 m11 = p11 := by apply ChessGuardedLine.eqPosition <;> decide
def g11 : Game := ⟨p11,1,p10 :: g10.earlier⟩
theorem next11 : g10.next m11 = g11 := ChessGuardedLine.eqGame board11 (by decide) rfl

/-- Ke7 -/
def m12 : Move := ⟨(4,7),(4,6),none⟩
def p12 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","ppp.kppp","rnQ..bnr"] .white true false true false none
theorem legal12 : Legal p11 m12 := by decide
theorem board12 : play p11 m12 = p12 := by apply ChessGuardedLine.eqPosition <;> decide
def g12 : Game := ⟨p12,2,p11 :: g11.earlier⟩
theorem next12 : g11.next m12 = g12 := ChessGuardedLine.eqGame board12 (by decide) rfl

/-- Qxb7 -/
def m13 : Move := ⟨(2,7),(1,6),none⟩
def p13 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","pQp.kppp","rn...bnr"] .black true false true false none
theorem legal13 : Legal p12 m13 := by decide
theorem board13 : play p12 m13 = p13 := by apply ChessGuardedLine.eqPosition <;> decide
def g13 : Game := ⟨p13,0,p12 :: g12.earlier⟩
theorem next13 : g12.next m13 = g13 := ChessGuardedLine.eqGame board13 (by decide) rfl

/-- Kd8 -/
def m14 : Move := ⟨(4,6),(3,7),none⟩
def p14 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","pQp..ppp","rn.k.bnr"] .white true false true false none
theorem legal14 : Legal p13 m14 := by decide
theorem board14 : play p13 m14 = p14 := by apply ChessGuardedLine.eqPosition <;> decide
def g14 : Game := ⟨p14,1,p13 :: g13.earlier⟩
theorem next14 : g13.next m14 = g14 := ChessGuardedLine.eqGame board14 (by decide) rfl

/-- Qb5 -/
def m15 : Move := ⟨(1,6),(1,4),none⟩
def p15 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........",".Q..p...","........","p.p..ppp","rn.k.bnr"] .black true false true false none
theorem legal15 : Legal p14 m15 := by decide
theorem board15 : play p14 m15 = p15 := by apply ChessGuardedLine.eqPosition <;> decide
def g15 : Game := ⟨p15,2,p14 :: g14.earlier⟩
theorem next15 : g14.next m15 = g15 := ChessGuardedLine.eqGame board15 (by decide) rfl

/-- Kc8 -/
def m16 : Move := ⟨(3,7),(2,7),none⟩
def p16 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........",".Q..p...","........","p.p..ppp","rnk..bnr"] .white true false true false none
theorem legal16 : Legal p15 m16 := by decide
theorem board16 : play p15 m16 = p16 := by apply ChessGuardedLine.eqPosition <;> decide
def g16 : Game := ⟨p16,3,p15 :: g15.earlier⟩
theorem next16 : g15.next m16 = g16 := ChessGuardedLine.eqGame board16 (by decide) rfl

/-- Qe8+ -/
def m17 : Move := ⟨(1,4),(4,7),none⟩
def p17 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","p.p..ppp","rnk.Qbnr"] .black true false true false none
theorem legal17 : Legal p16 m17 := by decide
theorem board17 : play p16 m17 = p17 := by apply ChessGuardedLine.eqPosition <;> decide

/-- Kb7 -/
def m18 : Move := ⟨(2,7),(1,6),none⟩
def p18 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","pkp..ppp","rn..Qbnr"] .white true false true false none
theorem legal18 : Legal p17 m18 := by decide
theorem board18 : play p17 m18 = p18 := by apply ChessGuardedLine.eqPosition <;> decide

/-- Qb5+ -/
def m19 : Move := ⟨(4,7),(1,4),none⟩
def p19 := ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........",".Q..p...","........","pkp..ppp","rn...bnr"] .black true false true false none
theorem legal19 : Legal p18 m19 := by decide
theorem board19 : play p18 m19 = p19 := by apply ChessGuardedLine.eqPosition <;> decide

def m20 : Move := ⟨(1,6),(2,7),none⟩
theorem legal20 : Legal p19 m20 := by decide
theorem board20 : play p19 m20 = p16 := by apply ChessGuardedLine.eqPosition <;> decide
theorem only12 (m : Move) (hm : Legal p11 m) : m = m12 := by
  have h := covers (ms := [m12]) (by decide) hm
  simpa using h
theorem only18 (m : Move) (hm : Legal p17 m) : m = m18 := by
  have h := covers (ms := [m18]) (by decide) hm
  simpa using h
theorem only20 (m : Move) (hm : Legal p19 m) : m = m20 := by
  have h := covers (ms := [m20]) (by decide) hm
  simpa using h

def cycle : Cycle .white where
  p := p16
  q := p17
  r := p18
  s := p19
  a := m17
  b := m18
  d := m19
  e := m20
  t₁ := by decide
  l₁ := legal17
  h₁ := board17
  t₂ := by decide
  l₂ := legal18
  h₂ := board18
  t₃ := by decide
  l₃ := legal19
  h₃ := board19
  t₄ := by decide
  l₄ := legal20
  h₄ := board20
  only₂ := only18
  only₄ := only20
theorem draw_eight_any_history {g : Game} (pos : g.pos = p16) : DrawWithin .white 8 g := cycle.drawWithinEight pos
theorem actual_forced_draw : Guarantees .white (fun o => o = .draw) g16 := (draw_eight_any_history rfl).sound
private def help16 : List (Move × Position) := [
  (⟨(1,4),(4,7),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","p.p..ppp","rnk.Qbnr"] .black true false true false none),
  (⟨(2,7),(1,6),none⟩, ChessGuardedLine.snap #["R.B.KBNR","PPPN.P.P","........","........","....p...","........","pkp..ppp","rn..Qbnr"] .white true false true false none),
  (⟨(5,0),(0,5),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........","....p...","B.......","pkp..ppp","rn..Qbnr"] .black true false true false none),
  (⟨(1,6),(1,5),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........","....p...","Bk......","p.p..ppp","rn..Qbnr"] .white true false true false none),
  (⟨(4,7),(1,4),none⟩, ChessGuardedLine.snap #["R.B.K.NR","PPPN.P.P","........","........",".Q..p...","Bk......","p.p..ppp","rn...bnr"] .black true false true false none)]
theorem can16 : CanMate p16 := matePath_sound (xs := help16) (by decide)
theorem can15 : CanMate p15 := step_mate legal16 board16 can16
theorem live15 : ∀ o, ¬ Ended g15 o := live (g := g15) legal16 can15 (by decide) (by decide)
theorem can14 : CanMate p14 := step_mate legal15 board15 can15
theorem live14 : ∀ o, ¬ Ended g14 o := live (g := g14) legal15 can14 (by decide) (by decide)
theorem can13 : CanMate p13 := step_mate legal14 board14 can14
theorem live13 : ∀ o, ¬ Ended g13 o := live (g := g13) legal14 can13 (by decide) (by decide)
theorem can12 : CanMate p12 := step_mate legal13 board13 can13
theorem live12 : ∀ o, ¬ Ended g12 o := live (g := g12) legal13 can12 (by decide) (by decide)
theorem can11 : CanMate p11 := step_mate legal12 board12 can12
theorem live11 : ∀ o, ¬ Ended g11 o := live (g := g11) legal12 can11 (by decide) (by decide)
theorem can10 : CanMate p10 := step_mate legal11 board11 can11
theorem live10 : ∀ o, ¬ Ended g10 o := live (g := g10) legal11 can10 (by decide) (by decide)
theorem can9 : CanMate p9 := step_mate legal10 board10 can10
theorem live9 : ∀ o, ¬ Ended g9 o := live (g := g9) legal10 can9 (by decide) (by decide)
theorem live16 : ∀ o, ¬ Ended g16 o := live (g := g16) legal17 can16 (by decide) (by decide)
theorem reached : ChessPawnRoomLine.Played initial 16 g16 := by
  apply ChessGuardedLine.joinPlay (i := 9) (j := 7) ChessFifthMoveFrontier.real_game
  apply ChessPawnRoomLine.Played.move m10 live9 legal10
  rw [next10]
  apply ChessPawnRoomLine.Played.move m11 live10 legal11
  rw [next11]
  apply ChessPawnRoomLine.Played.move m12 live11 legal12
  rw [next12]
  apply ChessPawnRoomLine.Played.move m13 live12 legal13
  rw [next13]
  apply ChessPawnRoomLine.Played.move m14 live13 legal14
  rw [next14]
  apply ChessPawnRoomLine.Played.move m15 live14 legal15
  rw [next15]
  apply ChessPawnRoomLine.Played.move m16 live15 legal16
  rw [next16]
  exact .stop _
#print axioms reached
#print axioms actual_forced_draw
#print axioms draw_eight_any_history
end ChessE5Line
