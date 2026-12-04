import ChessPawnRoomFrontier

/-! A legal continuation from 26.a4 via 26...fxg5 27.fxg5 to a guarded
three-pair fortress. A cooperative checkmate beyond it shows that every
move of the line occurs before the automatic dead-position draw. -/
namespace ChessGuardedLine
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def piece : Char → Option Piece
  | 'P' => some ⟨.white,.pawn⟩
  | 'N' => some ⟨.white,.knight⟩
  | 'B' => some ⟨.white,.bishop⟩
  | 'R' => some ⟨.white,.rook⟩
  | 'Q' => some ⟨.white,.queen⟩
  | 'K' => some ⟨.white,.king⟩
  | 'p' => some ⟨.black,.pawn⟩
  | 'n' => some ⟨.black,.knight⟩
  | 'b' => some ⟨.black,.bishop⟩
  | 'r' => some ⟨.black,.rook⟩
  | 'q' => some ⟨.black,.queen⟩
  | 'k' => some ⟨.black,.king⟩
  | _ => none

def snap (rows : Array String) (c : Color) (ws bs wl bl : Bool) (ep : Option Square) : Position where
  board := fun s => piece ((rows[s.2.val]!).toList[s.1.val]!)
  turn := c
  castleShort := fun t => if t = .white then ws else bs
  castleLong := fun t => if t = .white then wl else bl
  enPassant := ep

theorem eqPosition {p q : Position} (board : ∀ s, p.board s = q.board s)
    (turn : p.turn = q.turn) (ws : p.castleShort .white = q.castleShort .white)
    (bs : p.castleShort .black = q.castleShort .black)
    (wl : p.castleLong .white = q.castleLong .white) (bl : p.castleLong .black = q.castleLong .black)
    (ep : p.enPassant = q.enPassant) : p = q := by
  have b := funext board
  have sh : p.castleShort = q.castleShort := funext (fun c => by cases c <;> assumption)
  have lo : p.castleLong = q.castleLong := funext (fun c => by cases c <;> assumption)
  cases p; cases q; congr

private def keyAgrees (p : Position) (a b : Square) (q : Position) : Bool :=
  decide (p.turn = q.turn ∧ p.board a = q.board a ∧ p.board b = q.board b)

theorem few_visits (g : Game) (a b : Square)
    (low : ((g.pos :: g.earlier).filter (keyAgrees g.pos a b)).length < 5) : ¬ Repeated 5 g := by
  rintro ⟨l,sub,ln,same⟩
  have yes : l.filter (keyAgrees g.pos a b) = l := by
    apply List.filter_eq_self.mpr
    intro q hq
    have eq := same q hq
    simp [keyAgrees, eq.1, eq.2.1]
  have count := (sub.filter (keyAgrees g.pos a b)).length_le
  rw [yes,ln] at count
  omega

theorem live_of {g : Game} {m : Move} (hm : Legal g.pos m) (nd : ¬ Dead g.pos)
    (rep : ¬ Repeated 5 g) (clock : g.clock < 150) : ∀ o, ¬ Ended g o := by
  rintro o (⟨mate,_⟩ | ⟨_,_,st|d|r|limit⟩)
  · exact mate.2 ⟨_,hm⟩
  · exact st.2 ⟨_,hm⟩
  · exact nd d
  · exact rep r
  · omega

theorem eqGame {g h : Game} (pos : g.pos = h.pos) (clock : g.clock = h.clock)
    (past : g.earlier = h.earlier) : g = h := by cases g; cases h; congr


private theorem splitPlay {g z : Game} (i j : Nat) (h : Played g (i + j) z) :
    ∃ a, Played g i a ∧ Played a j z := by
  induction i generalizing g with
  | zero => exact ⟨g,.stop _,by simpa using h⟩
  | succ i ih =>
    rw [Nat.succ_add] at h
    cases h with
    | move m live legal rest =>
      obtain ⟨a,p,q⟩ := ih rest
      exact ⟨a,.move m live legal p,q⟩

theorem joinPlay {a b d : Game} {i j : Nat} (p : Played a i b) (q : Played b j d) :
    Played a (i+j) d := by
  induction p with
  | stop => simpa using q
  | move m live legal _ ih => rw [Nat.succ_add]; exact .move m live legal (ih q)

private theorem traceTail {g z : Game} {n : Nat} (h : Played g n z) :
    (z.pos :: z.earlier).drop n = g.pos :: g.earlier := by
  induction h with
  | stop => rfl
  | move _ _ _ _ ih => rw [← List.tail_drop]; exact congrArg List.tail ih

def q1 := snap #["....KBN.","........","..P.....","P....P.P","p.p...pp","........","........","....k..."] .white false false false false none
def stepMove1 : Move := ⟨(5,5),(6,4),none⟩
private theorem legal1 : Legal p51 stepMove1 := by decide
private theorem board1 : play p51 stepMove1 = q1 := by apply eqPosition <;> decide

def q2 := snap #["....KBN.","........","..P.....","P......P","p.p...Pp","........","........","....k..."] .black false false false false none
def stepMove2 : Move := ⟨(5,3),(6,4),none⟩
private theorem legal2 : Legal q1 stepMove2 := by decide
private theorem board2 : play q1 stepMove2 = q2 := by apply eqPosition <;> decide

def q3 := snap #["....KBN.","........","..P.....","P......P","p.p...Pp","........","........",".....k.."] .white false false false false none
def stepMove3 : Move := ⟨(4,7),(5,7),none⟩
private theorem legal3 : Legal q2 stepMove3 := by decide
private theorem board3 : play q2 stepMove3 = q3 := by apply eqPosition <;> decide

def q4 := snap #["....KB..","........","..P....N","P......P","p.p...Pp","........","........",".....k.."] .black false false false false none
def stepMove4 : Move := ⟨(6,0),(7,2),none⟩
private theorem legal4 : Legal q3 stepMove4 := by decide
private theorem board4 : play q3 stepMove4 = q4 := by apply eqPosition <;> decide

def q5 := snap #["....KB..","........","..P....N","P......P","p.p...Pp","........","........","......k."] .white false false false false none
def stepMove5 : Move := ⟨(5,7),(6,7),none⟩
private theorem legal5 : Legal q4 stepMove5 := by decide
private theorem board5 : play q4 stepMove5 = q5 := by apply eqPosition <;> decide

def q6 := snap #["....K...","........","..P....N","P......P","pBp...Pp","........","........","......k."] .black false false false false none
def stepMove6 : Move := ⟨(5,0),(1,4),none⟩
private theorem legal6 : Legal q5 stepMove6 := by decide
private theorem board6 : play q5 stepMove6 = q6 := by apply eqPosition <;> decide

def q7 := snap #["....K...","........","..P....N","P......P","pBp...Pp","........","........",".......k"] .white false false false false none
def stepMove7 : Move := ⟨(6,7),(7,7),none⟩
private theorem legal7 : Legal q6 stepMove7 := by decide
private theorem board7 : play q6 stepMove7 = q7 := by apply eqPosition <;> decide

def q8 := snap #["........",".....K..","..P....N","P......P","pBp...Pp","........","........",".......k"] .black false false false false none
def stepMove8 : Move := ⟨(4,0),(5,1),none⟩
private theorem legal8 : Legal q7 stepMove8 := by decide
private theorem board8 : play q7 stepMove8 = q8 := by apply eqPosition <;> decide

def q9 := snap #["........",".....K..","..P....N","P......P","pBp...Pp","........","........","......k."] .white false false false false none
def stepMove9 : Move := ⟨(7,7),(6,7),none⟩
private theorem legal9 : Legal q8 stepMove9 := by decide
private theorem board9 : play q8 stepMove9 = q9 := by apply eqPosition <;> decide

def q10 := snap #["........","........","..P...KN","P......P","pBp...Pp","........","........","......k."] .black false false false false none
def stepMove10 : Move := ⟨(5,1),(6,2),none⟩
private theorem legal10 : Legal q9 stepMove10 := by decide
private theorem board10 : play q9 stepMove10 = q10 := by apply eqPosition <;> decide

def q11 := snap #["........","........","..P...KN","P......P","pBp...Pp","........","........",".......k"] .white false false false false none
def stepMove11 : Move := ⟨(6,7),(7,7),none⟩
private theorem legal11 : Legal q10 stepMove11 := by decide
private theorem board11 : play q10 stepMove11 = q11 := by apply eqPosition <;> decide

def q12 := snap #["........","........","......KN","P.P....P","pBp...Pp","........","........",".......k"] .black false false false false none
def stepMove12 : Move := ⟨(2,2),(2,3),none⟩
private theorem legal12 : Legal q11 stepMove12 := by decide
private theorem board12 : play q11 stepMove12 = q12 := by apply eqPosition <;> decide

def q13 := snap #["........","........","......KN","P.P....P","pBp...Pp","........","......k.","........"] .white false false false false none
def stepMove13 : Move := ⟨(7,7),(6,6),none⟩
private theorem legal13 : Legal q12 stepMove13 := by decide
private theorem board13 : play q12 stepMove13 = q13 := by apply eqPosition <;> decide

def q14 := snap #["........","........","......KN","P.P....P","p.p...Pp","........","......k.","....B..."] .black false false false false none
def stepMove14 : Move := ⟨(1,4),(4,7),none⟩
private theorem legal14 : Legal q13 stepMove14 := by decide
private theorem board14 : play q13 stepMove14 = q14 := by apply eqPosition <;> decide

def q15 := snap #["........","........","......KN","P.P....P","p.p...Pp","........",".......k","....B..."] .white false false false false none
def stepMove15 : Move := ⟨(6,6),(7,6),none⟩
private theorem legal15 : Legal q14 stepMove15 := by decide
private theorem board15 : play q14 stepMove15 = q15 := by apply eqPosition <;> decide

def q16 := snap #["........","........","......KN","P.P....P","p.p....p","......P.",".......k","....B..."] .black false false false false none
def stepMove16 : Move := ⟨(6,4),(6,5),none⟩
private theorem legal16 : Legal q15 stepMove16 := by decide
private theorem board16 : play q15 stepMove16 = q16 := by apply eqPosition <;> decide

def q17 := snap #["........","........","......KN","P.P....P","p.p....p","......P.","........","....B..k"] .white false false false false none
def stepMove17 : Move := ⟨(7,6),(7,7),none⟩
private theorem legal17 : Legal q16 stepMove17 := by decide
private theorem board17 : play q16 stepMove17 = q17 := by apply eqPosition <;> decide

def q18 := snap #["........","........","......KN","P.P....P","p.p....p","........","......P.","....B..k"] .black false false false false none
def stepMove18 : Move := ⟨(6,5),(6,6),none⟩
private theorem legal18 : Legal q17 stepMove18 := by decide
private theorem board18 : play q17 stepMove18 = q18 := by apply eqPosition <;> decide

def q19 := snap #["........","........","......KN","P.P....P","p.p....p","........","......Pk","....B..."] .white false false false false none
def stepMove19 : Move := ⟨(7,7),(7,6),none⟩
private theorem legal19 : Legal q18 stepMove19 := by decide
private theorem board19 : play q18 stepMove19 = q19 := by apply eqPosition <;> decide

def q20 := snap #["........","........","......KN","P.P....P","p.p....p","........",".......k","....B.Q."] .black false false false false none
def stepMove20 : Move := ⟨(6,6),(6,7),(some .queen)⟩
private theorem legal20 : Legal q19 stepMove20 := by decide
private theorem board20 : play q19 stepMove20 = q20 := by apply eqPosition <;> decide

def q21 := snap #["........","........","......KN","P.P....P","p.p....p",".......k","........","....B.Q."] .white false false false false none
def stepMove21 : Move := ⟨(7,6),(7,5),none⟩
private theorem legal21 : Legal q20 stepMove21 := by decide
private theorem board21 : play q20 stepMove21 = q21 := by apply eqPosition <;> decide

def q22 := snap #["........","........","......KN","P.P....P","p.p....p",".......k","........","....B..Q"] .black false false false false none
def stepMove22 : Move := ⟨(6,7),(7,7),none⟩
private theorem legal22 : Legal q21 stepMove22 := by decide
private theorem board22 : play q21 stepMove22 = q22 := by apply eqPosition <;> decide

/-- The guarded position after the twelve-ply diversion. -/
abbrev fortress := q12

theorem terminal_mate : Checkmate q22 := by
  let := ChessExecutable.mateDec q22
  decide

private theorem alive21 : ¬ Dead q21 := fun d =>
  d ⟨q22,.single ⟨_,legal22,board22⟩,terminal_mate⟩
private theorem alive20 : ¬ Dead q20 := fun d => alive21 (board21 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal21)
private theorem alive19 : ¬ Dead q19 := fun d => alive20 (board20 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal20)
private theorem alive18 : ¬ Dead q18 := fun d => alive19 (board19 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal19)
private theorem alive17 : ¬ Dead q17 := fun d => alive18 (board18 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal18)
private theorem alive16 : ¬ Dead q16 := fun d => alive17 (board17 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal17)
private theorem alive15 : ¬ Dead q15 := fun d => alive16 (board16 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal16)
private theorem alive14 : ¬ Dead q14 := fun d => alive15 (board15 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal15)
private theorem alive13 : ¬ Dead q13 := fun d => alive14 (board14 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal14)
private theorem alive12 : ¬ Dead q12 := fun d => alive13 (board13 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal13)
private theorem alive11 : ¬ Dead q11 := fun d => alive12 (board12 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal12)
private theorem alive10 : ¬ Dead q10 := fun d => alive11 (board11 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal11)
private theorem alive9 : ¬ Dead q9 := fun d => alive10 (board10 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal10)
private theorem alive8 : ¬ Dead q8 := fun d => alive9 (board9 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal9)
private theorem alive7 : ¬ Dead q7 := fun d => alive8 (board8 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal8)
private theorem alive6 : ¬ Dead q6 := fun d => alive7 (board7 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal7)
private theorem alive5 : ¬ Dead q5 := fun d => alive6 (board6 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal6)
private theorem alive4 : ¬ Dead q4 := fun d => alive5 (board5 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal5)
private theorem alive3 : ¬ Dead q3 := fun d => alive4 (board4 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal4)
private theorem alive2 : ¬ Dead q2 := fun d => alive3 (board3 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal3)
private theorem alive1 : ¬ Dead q1 := fun d => alive2 (board2 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal2)

theorem nondead : ¬ Dead fortress := alive12

def z1 : Game := ⟨q1,0,p51 :: g51.earlier⟩
private theorem advance1 : g51.next stepMove1 = z1 := eqGame board1 (by decide) rfl
def z2 : Game := ⟨q2,0,q1 :: z1.earlier⟩
private theorem advance2 : z1.next stepMove2 = z2 := eqGame board2 (by decide) rfl
private theorem live1 : ∀ o, ¬ Ended z1 o := live_of legal2 alive1 (few_visits _ (0,0) (0,3) (by decide)) (by decide)
def z3 : Game := ⟨q3,1,q2 :: z2.earlier⟩
private theorem advance3 : z2.next stepMove3 = z3 := eqGame board3 (by decide) rfl
private theorem live2 : ∀ o, ¬ Ended z2 o := live_of legal3 alive2 (few_visits _ (0,0) (6,4) (by decide)) (by decide)
def z4 : Game := ⟨q4,2,q3 :: z3.earlier⟩
private theorem advance4 : z3.next stepMove4 = z4 := eqGame board4 (by decide) rfl
private theorem live3 : ∀ o, ¬ Ended z3 o := live_of legal4 alive3 (few_visits _ (0,0) (6,4) (by decide)) (by decide)
def z5 : Game := ⟨q5,3,q4 :: z4.earlier⟩
private theorem advance5 : z4.next stepMove5 = z5 := eqGame board5 (by decide) rfl
private theorem live4 : ∀ o, ¬ Ended z4 o := live_of legal5 alive4 (few_visits _ (0,0) (7,2) (by decide)) (by decide)
def z6 : Game := ⟨q6,4,q5 :: z5.earlier⟩
private theorem advance6 : z5.next stepMove6 = z6 := eqGame board6 (by decide) rfl
private theorem live5 : ∀ o, ¬ Ended z5 o := live_of legal6 alive5 (few_visits _ (0,0) (7,2) (by decide)) (by decide)
def z7 : Game := ⟨q7,5,q6 :: z6.earlier⟩
private theorem advance7 : z6.next stepMove7 = z7 := eqGame board7 (by decide) rfl
private theorem live6 : ∀ o, ¬ Ended z6 o := live_of legal7 alive6 (few_visits _ (0,0) (5,0) (by decide)) (by decide)
def z8 : Game := ⟨q8,6,q7 :: z7.earlier⟩
private theorem advance8 : z7.next stepMove8 = z8 := eqGame board8 (by decide) rfl
private theorem live7 : ∀ o, ¬ Ended z7 o := live_of legal8 alive7 (few_visits _ (0,0) (5,0) (by decide)) (by decide)
def z9 : Game := ⟨q9,7,q8 :: z8.earlier⟩
private theorem advance9 : z8.next stepMove9 = z9 := eqGame board9 (by decide) rfl
private theorem live8 : ∀ o, ¬ Ended z8 o := live_of legal9 alive8 (few_visits _ (0,0) (4,0) (by decide)) (by decide)
def z10 : Game := ⟨q10,8,q9 :: z9.earlier⟩
private theorem advance10 : z9.next stepMove10 = z10 := eqGame board10 (by decide) rfl
private theorem live9 : ∀ o, ¬ Ended z9 o := live_of legal10 alive9 (few_visits _ (0,0) (4,0) (by decide)) (by decide)
def z11 : Game := ⟨q11,9,q10 :: z10.earlier⟩
private theorem advance11 : z10.next stepMove11 = z11 := eqGame board11 (by decide) rfl
private theorem live10 : ∀ o, ¬ Ended z10 o := live_of legal11 alive10 (few_visits _ (0,0) (6,2) (by decide)) (by decide)
def z12 : Game := ⟨q12,0,q11 :: z11.earlier⟩
private theorem advance12 : z11.next stepMove12 = z12 := eqGame board12 (by decide) rfl
private theorem live11 : ∀ o, ¬ Ended z11 o := live_of legal12 alive11 (few_visits _ (0,0) (6,2) (by decide)) (by decide)

/-- The full game state, with the fifty-one plies preceding 26...fxg5. -/
abbrev game := z12

private theorem toFortress : Played z1 11 game := by
  apply Played.move stepMove2 live1 legal2
  rw [advance2]
  apply Played.move stepMove3 live2 legal3
  rw [advance3]
  apply Played.move stepMove4 live3 legal4
  rw [advance4]
  apply Played.move stepMove5 live4 legal5
  rw [advance5]
  apply Played.move stepMove6 live5 legal6
  rw [advance6]
  apply Played.move stepMove7 live6 legal7
  rw [advance7]
  apply Played.move stepMove8 live7 legal8
  rw [advance8]
  apply Played.move stepMove9 live8 legal9
  rw [advance9]
  apply Played.move stepMove10 live9 legal10
  rw [advance10]
  apply Played.move stepMove11 live10 legal11
  rw [advance11]
  apply Played.move stepMove12 live11 legal12
  rw [advance12]
  exact .stop _

/-- All eleven subsequent plies are legal after 26...fxg5 with its real history. -/
theorem after_capture : Played (g51.next ChessPawnRoomEntry.earlyCapture) 11 game := by
  change Played (g51.next stepMove1) 11 game
  rw [advance1]
  exact toFortress

/-- The actual game through the first Black capture on g5. -/
theorem initial_capture : Played initial 52 z1 := by
  obtain ⟨x,pre,old⟩ := splitPlay 51 4 ChessPawnRoomLine.actual_play
  have trace := traceTail old
  change p51 :: g51.earlier = x.pos :: x.earlier at trace
  have pe : x.pos = p51 := (List.cons.inj trace).1.symm
  have he : x.earlier = g51.earlier := (List.cons.inj trace).2.symm
  have legal : Legal x.pos stepMove1 := pe ▸ legal1
  have reset : (x.next stepMove1).clock = 0 := by
    change (if _ then 0 else x.clock + 1) = 0
    rw [pe,if_pos (by decide)]
  have afterMove : x.next stepMove1 = z1 := by
    refine eqGame ?_ reset ?_
    · change play x.pos stepMove1 = q1
      rw [pe,board1]
    · change x.pos :: x.earlier = p51 :: g51.earlier
      rw [pe,he]
  have live : ∀ o, ¬ Ended x o := by cases old with | move _ live _ _ => exact live
  have post : Played x 1 z1 := .move stepMove1 live legal (afterMove ▸ .stop _)
  exact joinPlay pre post

/-- The true common prefix of the two guarded fortress lines. -/
theorem initial_recapture : Played initial 53 z2 := by
  have p : Played z1 1 z2 := .move stepMove2 live1 legal2 (advance2 ▸ .stop _)
  exact joinPlay initial_capture p

/-- The alternative play from the standard initial game reaches the fortress on ply 63. -/
theorem actual_play : Played initial 63 game := joinPlay initial_capture toFortress

#print axioms initial_recapture
#print axioms actual_play
#print axioms after_capture
#print axioms terminal_mate
#print axioms nondead
end ChessGuardedLine
