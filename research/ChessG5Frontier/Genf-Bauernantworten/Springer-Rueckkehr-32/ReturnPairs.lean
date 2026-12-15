import ReturnRank

/-! Reverse a fast reply and a two-step White pawn advance.
    No equality of the raw en-passant squares is assumed. -/
namespace ChessReturnTempo
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
open ChessRankSwap ChessClockRows ChessExecutable

set_option maxHeartbeats 240000000
set_option maxRecDepth 32000

def single (f : Fin 8) : Move := ⟨(f,1),(f,2),none⟩
def finishPawn (f : Fin 8) : Move := ⟨(f,2),(f,3),none⟩
def doubleReply (f : Fin 8) : Move := ⟨(f,6),(f,4),none⟩
def openings := wp ++ wn

def fast (f : Fin 8) (u : Move) := (initial.next u).next (doubleReply f)
def slow (f : Fin 8) (u : Move) := (initial.next (single f)).next (mv u)
def completed (f : Fin 8) (u : Move) := (slow f u).next (finishPawn f)

def noEP (p : Position) : Bool :=
  match p.enPassant with
  | none => true
  | some dst => allLegal p fun m => !decide (m.dst = dst ∧ p.board m.src = some ⟨p.turn,.pawn⟩)

theorem noEP_spec {p : Position} (ok : noEP p = true) (s : Square) : ¬ EnPassantPossible p s := by
  rintro ⟨ep,m,leg,dst,pawn⟩
  simp only [noEP,ep] at ok
  have contra := (allLegal_spec ..).mp ok m leg
  simp [dst,pawn] at contra

def matchTest (p q : Position) : Bool :=
  (decide (p.turn = q.turn ∧
    p.castleShort .white = q.castleShort .white ∧ p.castleShort .black = q.castleShort .black ∧
    p.castleLong .white = q.castleLong .white ∧ p.castleLong .black = q.castleLong .black) &&
    squares.all (fun s => decide (p.board s = q.board s))) &&
  (noEP p && noEP q)

theorem matchTest_spec {p q : Position} (ok : matchTest p q = true) : Same p q := by
  obtain ⟨info,ep⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨flags,board⟩ := Bool.and_eq_true_iff.mp info
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ep
  obtain ⟨t,sw,sb,lw,lb⟩ := of_decide_eq_true flags
  have total : ∀ s : Square, s ∈ squares := by decide
  exact ⟨funext (fun z => of_decide_eq_true (List.all_eq_true.mp board z (total z))),
    t,(by funext c; cases c; exact sw; exact sb),(by funext c; cases c; exact lw; exact lb),fun z => iff_of_false (noEP_spec a z) (noEP_spec b z)⟩

def good (f : Fin 8) (u : Move) : Bool :=
  decide (Legal initial.pos (single f) ∧ Legal (first u) (doubleReply f) ∧
    Legal (first (single f)) (mv u) ∧ Legal (slow f u).pos (finishPawn f) ∧
    nextClock (first u) (doubleReply f) 0 = 0 ∧
    nextClock (slow f u).pos (finishPawn f) (nextClock (first (single f)) (mv u) 0) = 0 ∧
    (completed f u).clock = 0 ∧ distinctEarlier (completed f u)) &&
  matchTest (pos (fast f u).pos) (completed f u).pos

theorem ok : ∀ f : Fin 8, openings.all (good f) = true := by decide +kernel

theorem pair (f : Fin 8) {u : Move} (l : Legal initial.pos u) :
    Legal initial.pos (single f) ∧ Legal (first u) (doubleReply f) ∧
    Legal (first (single f)) (mv u) ∧ Legal (slow f u).pos (finishPawn f) ∧
    nextClock (first u) (doubleReply f) 0 = 0 ∧
    nextClock (slow f u).pos (finishPawn f) (nextClock (first (single f)) (mv u) 0) = 0 ∧
    (completed f u).clock = 0 ∧ distinctEarlier (completed f u) ∧
    Same (pos (fast f u).pos) (completed f u).pos := by
  have mem := (exactList_spec verified.1 _).mp l
  obtain ⟨facts,eq⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (ok f) u mem)
  obtain ⟨a,b,c,d,e,z,t,h⟩ := of_decide_eq_true facts
  exact ⟨a,b,c,d,e,z,t,h,matchTest_spec eq⟩

local instance : DecidableEq Move := fun m n => by
  cases m; cases n
  exact decidable_of_iff _ (iff_of_eq (Move.mk.injEq ..)).symm

theorem count : openings.length = 20 ∧ openings.Nodup ∧
    ((List.finRange 8).map single).Nodup := by decide +kernel

#print axioms pair
#print axioms count
end ChessReturnTempo
