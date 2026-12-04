import ChessGuardedLine

/-! After 26...fxg5 27.fxg5 c4 the c-pawns remain on c3/c4. This legal
continuation from the standard starting game reaches the corresponding
guarded position on ply 63. A cooperative mate proves it is nondead. -/
namespace ChessGuardedMixedLine
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def q3 := ChessGuardedLine.snap #["....KBN.","........","..P.....","P.p....P","p.....Pp","........","........","....k..."] .white false false false false none
def stepMove3 : Move := ⟨(2,4),(2,3),none⟩
private theorem legal3 : Legal ChessGuardedLine.q2 stepMove3 := by decide
private theorem board3 : play ChessGuardedLine.q2 stepMove3 = q3 := by apply ChessGuardedLine.eqPosition <;> decide

def q4 := ChessGuardedLine.snap #["....KB..","....N...","..P.....","P.p....P","p.....Pp","........","........","....k..."] .black false false false false none
def stepMove4 : Move := ⟨(6,0),(4,1),none⟩
private theorem legal4 : Legal q3 stepMove4 := by decide
private theorem board4 : play q3 stepMove4 = q4 := by apply ChessGuardedLine.eqPosition <;> decide

def q5 := ChessGuardedLine.snap #["....KB..","....N...","..P.....","P.p....P","p.....Pp","........","........",".....k.."] .white false false false false none
def stepMove5 : Move := ⟨(4,7),(5,7),none⟩
private theorem legal5 : Legal q4 stepMove5 := by decide
private theorem board5 : play q4 stepMove5 = q5 := by apply ChessGuardedLine.eqPosition <;> decide

def q6 := ChessGuardedLine.snap #[".....B..","....NK..","..P.....","P.p....P","p.....Pp","........","........",".....k.."] .black false false false false none
def stepMove6 : Move := ⟨(4,0),(5,1),none⟩
private theorem legal6 : Legal q5 stepMove6 := by decide
private theorem board6 : play q5 stepMove6 = q6 := by apply ChessGuardedLine.eqPosition <;> decide

def q7 := ChessGuardedLine.snap #[".....B..","....NK..","..P.....","P.p....P","p.....Pp","........","........","......k."] .white false false false false none
def stepMove7 : Move := ⟨(5,7),(6,7),none⟩
private theorem legal7 : Legal q6 stepMove7 := by decide
private theorem board7 : play q6 stepMove7 = q7 := by apply ChessGuardedLine.eqPosition <;> decide

def q8 := ChessGuardedLine.snap #["........","....NK..","..P....B","P.p....P","p.....Pp","........","........","......k."] .black false false false false none
def stepMove8 : Move := ⟨(5,0),(7,2),none⟩
private theorem legal8 : Legal q7 stepMove8 := by decide
private theorem board8 : play q7 stepMove8 = q8 := by apply ChessGuardedLine.eqPosition <;> decide

def q9 := ChessGuardedLine.snap #["........","....NK..","..P....B","P.p....P","p.....Pp","........",".......k","........"] .white false false false false none
def stepMove9 : Move := ⟨(6,7),(7,6),none⟩
private theorem legal9 : Legal q8 stepMove9 := by decide
private theorem board9 : play q8 stepMove9 = q9 := by apply ChessGuardedLine.eqPosition <;> decide

def q10 := ChessGuardedLine.snap #["........","....NK..","..P.....","P.p....P","p.....Pp","........","...B...k","........"] .black false false false false none
def stepMove10 : Move := ⟨(7,2),(3,6),none⟩
private theorem legal10 : Legal q9 stepMove10 := by decide
private theorem board10 : play q9 stepMove10 = q10 := by apply ChessGuardedLine.eqPosition <;> decide

def q11 := ChessGuardedLine.snap #["........","....NK..","..P.....","P.p....P","p.....Pp","........","...B....",".......k"] .white false false false false none
def stepMove11 : Move := ⟨(7,6),(7,7),none⟩
private theorem legal11 : Legal q10 stepMove11 := by decide
private theorem board11 : play q10 stepMove11 = q11 := by apply ChessGuardedLine.eqPosition <;> decide

def q12 := ChessGuardedLine.snap #["........","....NK..","..P.....","P.p....P","pB....Pp","........","........",".......k"] .black false false false false none
def stepMove12 : Move := ⟨(3,6),(1,4),none⟩
private theorem legal12 : Legal q11 stepMove12 := by decide
private theorem board12 : play q11 stepMove12 = q12 := by apply ChessGuardedLine.eqPosition <;> decide

def q13 := ChessGuardedLine.snap #["........","....NK..","..P.....","P.p....P","pB....Pp","........",".......k","........"] .white false false false false none
def stepMove13 : Move := ⟨(7,7),(7,6),none⟩
private theorem legal13 : Legal q12 stepMove13 := by decide
private theorem board13 : play q12 stepMove13 = q13 := by apply ChessGuardedLine.eqPosition <;> decide

def q14 := ChessGuardedLine.snap #["........",".....K..","..P.....","P.pN...P","pB....Pp","........",".......k","........"] .black false false false false none
def stepMove14 : Move := ⟨(4,1),(3,3),none⟩
private theorem legal14 : Legal q13 stepMove14 := by decide
private theorem board14 : play q13 stepMove14 = q14 := by apply ChessGuardedLine.eqPosition <;> decide

def q15 := ChessGuardedLine.snap #["........",".....K..","..P.....","P.pN...P","pB....Pp","......k.","........","........"] .white false false false false none
def stepMove15 : Move := ⟨(7,6),(6,5),none⟩
private theorem legal15 : Legal q14 stepMove15 := by decide
private theorem board15 : play q14 stepMove15 = q15 := by apply ChessGuardedLine.eqPosition <;> decide

def q16 := ChessGuardedLine.snap #["........",".....K..","..P.....","P.pN...P","p.....Pp","......k.","........","....B..."] .black false false false false none
def stepMove16 : Move := ⟨(1,4),(4,7),none⟩
private theorem legal16 : Legal q15 stepMove16 := by decide
private theorem board16 : play q15 stepMove16 = q16 := by apply ChessGuardedLine.eqPosition <;> decide

def q17 := ChessGuardedLine.snap #["........",".....K..","..P.....","P.pN...P","p.....Pp","........",".......k","....B..."] .white false false false false none
def stepMove17 : Move := ⟨(6,5),(7,6),none⟩
private theorem legal17 : Legal q16 stepMove17 := by decide
private theorem board17 : play q16 stepMove17 = q17 := by apply ChessGuardedLine.eqPosition <;> decide

def q18 := ChessGuardedLine.snap #["........",".....K..","..P.....","P.pN...P","p......p","......P.",".......k","....B..."] .black false false false false none
def stepMove18 : Move := ⟨(6,4),(6,5),none⟩
private theorem legal18 : Legal q17 stepMove18 := by decide
private theorem board18 : play q17 stepMove18 = q18 := by apply ChessGuardedLine.eqPosition <;> decide

def q19 := ChessGuardedLine.snap #["........",".....K..","..P.....","P.pN...P","p......p","......Pk","........","....B..."] .white false false false false none
def stepMove19 : Move := ⟨(7,6),(7,5),none⟩
private theorem legal19 : Legal q18 stepMove19 := by decide
private theorem board19 : play q18 stepMove19 = q19 := by apply ChessGuardedLine.eqPosition <;> decide

def q20 := ChessGuardedLine.snap #["........",".....K..","..P.....","P.p....P","p....N.p","......Pk","........","....B..."] .black false false false false none
def stepMove20 : Move := ⟨(3,3),(5,4),none⟩
private theorem legal20 : Legal q19 stepMove20 := by decide
private theorem board20 : play q19 stepMove20 = q20 := by apply ChessGuardedLine.eqPosition <;> decide

/-- The guarded c3/c4 position reached on ply 63. -/
abbrev fortress := q12

theorem terminal_mate : Checkmate q20 := by
  let := ChessExecutable.mateDec q20
  decide

private theorem alive19 : ¬ Dead q19 := fun d =>
  d ⟨q20,.single ⟨_,legal20,board20⟩,terminal_mate⟩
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
private theorem alive2 : ¬ Dead ChessGuardedLine.q2 := fun d => alive3 (board3 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal3)

theorem nondead : ¬ Dead fortress := alive12

def z3 : Game := ⟨q3,0,ChessGuardedLine.q2 :: ChessGuardedLine.z2.earlier⟩
private theorem advance3 : ChessGuardedLine.z2.next stepMove3 = z3 := ChessGuardedLine.eqGame board3 (by decide) rfl
private theorem live2 : ∀ o, ¬ Ended ChessGuardedLine.z2 o := ChessGuardedLine.live_of legal3 alive2 (ChessGuardedLine.few_visits _ (0,0) (6,4) (by decide)) (by decide)
def z4 : Game := ⟨q4,1,q3 :: z3.earlier⟩
private theorem advance4 : z3.next stepMove4 = z4 := ChessGuardedLine.eqGame board4 (by decide) rfl
private theorem live3 : ∀ o, ¬ Ended z3 o := ChessGuardedLine.live_of legal4 alive3 (ChessGuardedLine.few_visits _ (0,0) (2,3) (by decide)) (by decide)
def z5 : Game := ⟨q5,2,q4 :: z4.earlier⟩
private theorem advance5 : z4.next stepMove5 = z5 := ChessGuardedLine.eqGame board5 (by decide) rfl
private theorem live4 : ∀ o, ¬ Ended z4 o := ChessGuardedLine.live_of legal5 alive4 (ChessGuardedLine.few_visits _ (0,0) (4,1) (by decide)) (by decide)
def z6 : Game := ⟨q6,3,q5 :: z5.earlier⟩
private theorem advance6 : z5.next stepMove6 = z6 := ChessGuardedLine.eqGame board6 (by decide) rfl
private theorem live5 : ∀ o, ¬ Ended z5 o := ChessGuardedLine.live_of legal6 alive5 (ChessGuardedLine.few_visits _ (0,0) (4,1) (by decide)) (by decide)
def z7 : Game := ⟨q7,4,q6 :: z6.earlier⟩
private theorem advance7 : z6.next stepMove7 = z7 := ChessGuardedLine.eqGame board7 (by decide) rfl
private theorem live6 : ∀ o, ¬ Ended z6 o := ChessGuardedLine.live_of legal7 alive6 (ChessGuardedLine.few_visits _ (0,0) (4,0) (by decide)) (by decide)
def z8 : Game := ⟨q8,5,q7 :: z7.earlier⟩
private theorem advance8 : z7.next stepMove8 = z8 := ChessGuardedLine.eqGame board8 (by decide) rfl
private theorem live7 : ∀ o, ¬ Ended z7 o := ChessGuardedLine.live_of legal8 alive7 (ChessGuardedLine.few_visits _ (0,0) (4,0) (by decide)) (by decide)
def z9 : Game := ⟨q9,6,q8 :: z8.earlier⟩
private theorem advance9 : z8.next stepMove9 = z9 := ChessGuardedLine.eqGame board9 (by decide) rfl
private theorem live8 : ∀ o, ¬ Ended z8 o := ChessGuardedLine.live_of legal9 alive8 (ChessGuardedLine.few_visits _ (0,0) (5,0) (by decide)) (by decide)
def z10 : Game := ⟨q10,7,q9 :: z9.earlier⟩
private theorem advance10 : z9.next stepMove10 = z10 := ChessGuardedLine.eqGame board10 (by decide) rfl
private theorem live9 : ∀ o, ¬ Ended z9 o := ChessGuardedLine.live_of legal10 alive9 (ChessGuardedLine.few_visits _ (0,0) (5,0) (by decide)) (by decide)
def z11 : Game := ⟨q11,8,q10 :: z10.earlier⟩
private theorem advance11 : z10.next stepMove11 = z11 := ChessGuardedLine.eqGame board11 (by decide) rfl
private theorem live10 : ∀ o, ¬ Ended z10 o := ChessGuardedLine.live_of legal11 alive10 (ChessGuardedLine.few_visits _ (0,0) (3,6) (by decide)) (by decide)
def z12 : Game := ⟨q12,9,q11 :: z11.earlier⟩
private theorem advance12 : z11.next stepMove12 = z12 := ChessGuardedLine.eqGame board12 (by decide) rfl
private theorem live11 : ∀ o, ¬ Ended z11 o := ChessGuardedLine.live_of legal12 alive11 (ChessGuardedLine.few_visits _ (0,0) (3,6) (by decide)) (by decide)

/-- The fortress with its actual full play history and draw clock. -/
abbrev game := z12

/-- The mixed pawn-rank continuation after the recapture on g5. -/
theorem after_recapture : Played ChessGuardedLine.z2 10 game := by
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

theorem actual_play : Played initial 63 game :=
  ChessGuardedLine.joinPlay ChessGuardedLine.initial_recapture after_recapture

#print axioms after_recapture
#print axioms actual_play
#print axioms terminal_mate
#print axioms nondead
end ChessGuardedMixedLine
