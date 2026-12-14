import ChessTradeRows
namespace ChessTrade
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates ChessGenevaCover
set_option maxRecDepth 22000
set_option maxHeartbeats 120000000

def kingTake : Move := ⟨(4,7),(4,6),none⟩
def bishopTake : Move := ⟨(5,7),(4,6),none⟩
def knightTake : Move := ⟨(6,7),(4,6),none⟩
def d3 : Move := ⟨(3,1),(3,2),none⟩
def marker (p : Position) := (p.castleShort .black, p.board (5,7))

def flag (r : Move) (p : Position) : Bool :=
  if r = kingTake then !p.castleShort .black
  else if r = knightTake then
    p.castleShort .black || decide (p.board (5,7) = some ⟨.black,.bishop⟩)
  else p.castleShort .black || decide (p.board (5,7) ≠ some ⟨.black,.bishop⟩)

/-- Quantify over *arbitrary* replies, including moves by other men. -/
def barrierTest (r : Move) (p : Position) : Bool :=
  decide (Legal p d3) && allLegal (play p d3) fun m =>
    let q := play (play p d3) m
    !decide (Legal (play p d3) m) || (flag r q && decide (Legal q bishop) && allLegal (play q bishop) (fun z => flag r (play (play q bishop) z)))

def After (r : Move) (p : Position) :=
  ∃ m, Legal (play (trade.next r).pos d3) m ∧
    let q := play (play (trade.next r).pos d3) m
    (p = q ∨ ∃ z, Legal (play q bishop) z ∧ p = play (play q bishop) z)

theorem forcedFlag {r : Move} {p : Position} (cert : barrierTest r (trade.next r).pos = true)
    (h : After r p) : flag r p = true := by
  obtain ⟨m,lm,hp⟩ := h
  have a := (allLegal_spec ..).mp (Bool.and_eq_true_iff.mp cert).2 m lm
  simp only [lm,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true] at a
  rcases hp with rfl | ⟨z,lz,rfl⟩
  · exact a.1.1
  · exact (allLegal_spec ..).mp a.2 z lz
end ChessTrade
