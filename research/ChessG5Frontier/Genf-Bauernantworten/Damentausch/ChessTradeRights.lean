import ChessGenevaTransfer
import ChessFiniteFrontier

namespace ChessTrade
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
set_option maxRecDepth 18000
set_option maxHeartbeats 24000000

/-- An auxiliary board without Black's rights. We only lift specific replies. -/
def strip (p : Position) : Position :=
  { p with castleShort := fun c => if c = .white then p.castleShort c else false,
           castleLong := fun c => if c = .white then p.castleLong c else false }

theorem strip_play (p : Position) (m : Move) : strip (play p m) = play (strip p) m := by
  cases p
  simp only [strip,play,Position.mk.injEq]
  simp [funext_iff]
  constructor <;> intro c <;> cases c <;> simp

theorem normalKing (p : Position) (m : Move) (src : m.src = (4,7)) :
    play p m = play (strip p) m := by
  rw [← strip_play]
  have sh : (play p m).castleShort .black = false := by simp [play,src,homeRank]
  have lo : (play p m).castleLong .black = false := by simp [play,src,homeRank]
  generalize play p m = q at *
  cases q
  simp only [strip,Position.mk.injEq]
  simp [funext_iff]
  constructor <;> intro c <;> cases c <;> simp_all

theorem whiteMove {p : Position} (t : p.turn = .white) (m : Move) :
    Legal p m ↔ Legal (strip p) m := by
  simp only [Legal,PseudoLegal,PawnMove,CastleShort,CastleLong,play,strip,t,if_true]

theorem blackMove {p : Position} (t : p.turn = .black) (m : Move)
    (l : Legal (strip p) m) : Legal p m := by
  obtain ⟨⟨pc,src,col,dst,kind⟩,free⟩ := l
  refine ⟨⟨pc,src,col,dst,?_⟩,free⟩
  split at kind
  · rename_i h
    rw [if_pos h]; exact kind
  · rename_i h
    rw [if_neg h]
    refine ⟨kind.1,?_⟩
    rcases kind.2 with reaches | ⟨_,castle⟩
    · exact .inl reaches
    · simp [CastleShort,CastleLong,strip,t] at castle

def kd : Move := ⟨(4,7),(3,7),none⟩
def kf : Move := ⟨(4,7),(5,6),none⟩
def pawn : Move := ⟨(5,6),(5,5),none⟩
def bishop : Move := ⟨(2,0),(6,4),none⟩
def takes : Move := ⟨(6,4),(5,5),none⟩
def special (w x : Move) : Bool := decide ((w = ⟨(3,1),(3,2),none⟩ ∨
   w = ⟨(3,1),(3,3),none⟩) ∧ x = bishop)
def lastMove (y : Move) := if y = takes then kf else kd

structure Row where
  white : Move
  aux : Position

def six (r : Row) (x : Move) : Bool :=
  let p := play r.aux x
  if special r.white x then
    decide (Legal p pawn) && allLegal p (fun m => decide (m.src ≠ ((4,7) : Square))) &&
    allLegal (play p pawn) (fun y => decide (Legal (play (play p pawn) y) (lastMove y)))
  else decide (Legal p kd)

def testRow (r : Row) : Bool :=
  decide (r.aux.turn = .white) && allLegal r.aux (six r)

def rewind (b : Move) : Move := ⟨(4,6),b.src,none⟩

def first (p : Position) (b : Move) (r : Row) : Bool :=
  decide (Legal p r.white) && decide (Legal (play p r.white) (rewind b)) &&
    ChessSafetyGraph.posEq (strip (play (play p r.white) (rewind b))) r.aux

def testFirst (p : Position) (b : Move) (rows : List Row) : Bool :=
  allLegal p (fun w => rows.any (fun r => decide (r.white = w))) &&
  rows.all (first p b)

#print axioms strip_play
#print axioms normalKing
#print axioms whiteMove
#print axioms blackMove
end ChessTrade
