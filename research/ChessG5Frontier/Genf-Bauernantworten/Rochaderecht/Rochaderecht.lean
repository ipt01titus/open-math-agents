import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ByContra
import Mathlib.Logic.Relation

/-!
## Castling rights in full-length chess
Research by @ipt01titus, Apache-2.0. No result for the initial position is asserted.
Rules by @chalu72 from lefttosolve2/open-math-agents, statements/wp-first-move-advantage-in-chess.lean.
Only the imports are narrowed and the open target omitted. The definitions through initial are unchanged.
The dependency sections come from the earlier ChessG5Frontier/Bauernketten-und-Spielwert/Belege.zip
in this fork (commit 36bae914246f03fe138f1ea74d3c89814d2a0597).
Only the definitions and proofs needed here are included. New work starts at section Corner.
Lean 4.33.1 with mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

/-! ### Rules -/
/-!
# Outcome of perfectly played chess

Source: https://en.wikipedia.org/wiki/first-move_advantage_in_chess
Credit: @chalu72

The source asks for the outcome of a game of chess in which both players play perfectly: a win
for White, a win for Black, or a draw. It reports that the view that such a game should end in a
draw prevails, and that chess has not been solved. `main` states this prevailing answer: from the
initial position each player can guarantee at least a draw. By determinacy of finite games its
negation says that one of the players can force a win.

The source names no rulebook; the standard reading is the FIDE Laws of Chess (articles 3, 5 and 9),
which are formalized here in full:

* moves of all pieces, castling, en passant, promotion; a move may not leave the own king in check;
* checkmate wins; stalemate and a dead position (no checkmate reachable by legal moves) are draws;
* the game is drawn automatically when the same position has appeared five times, or after 75 moves
  by each player without a pawn move or a capture (150 half-moves); checkmate takes precedence;
* the player having the move may claim a draw when the same position has appeared three times or
  50 moves by each player were made without a pawn move or a capture (100 half-moves), or when a
  legal move of that player would bring this about.

Positions are the same (article 9.2.3) when the same player has the move, pieces of the same kind
and colour occupy the same squares and the possible moves are the same: same castling rights and
same possible en passant captures.

Resignation, draws by agreement and the clock are left out: they need the consent or the fault of
a player and do not change what a player can guarantee.

Squares are pairs (file, rank) with (0, 0) = a1, (4, 0) = e1 and (7, 7) = h8.
-/

namespace OMA.S_wp_first_move_advantage_in_chess

inductive Color where
  | white
  | black
  deriving DecidableEq

def Color.other : Color → Color
  | .white => .black
  | .black => .white

inductive Kind where
  | king
  | queen
  | rook
  | bishop
  | knight
  | pawn
  deriving DecidableEq

structure Piece where
  color : Color
  kind : Kind
  deriving DecidableEq

abbrev Square := Fin 8 × Fin 8

abbrev Board := Square → Option Piece

def fileOf (s : Square) : ℤ := (s.1.val : ℤ)

def rankOf (s : Square) : ℤ := (s.2.val : ℤ)

def fileDist (a c : Square) : ℕ := (fileOf a - fileOf c).natAbs

def rankDist (a c : Square) : ℕ := (rankOf a - rankOf c).natAbs

/-- The rank on which the pieces of a colour start. -/
def homeRank : Color → Fin 8
  | .white => 0
  | .black => 7

/-- The rank on which the pawns of a colour start. -/
def pawnRank : Color → Fin 8
  | .white => 1
  | .black => 6

/-- The rank a pawn of this colour passes over when it advances two squares. -/
def passedRank : Color → Fin 8
  | .white => 2
  | .black => 5

/-- The rank on which a pawn of this colour is promoted. -/
def lastRank : Color → Fin 8
  | .white => 7
  | .black => 0

/-- The direction in which the pawns of a colour advance. -/
def forward : Color → ℤ
  | .white => 1
  | .black => -1

/-- `m` lies strictly between `a` and `c` on a common rank, file or diagonal. -/
def Between (a m c : Square) : Prop :=
  ∃ dx dy k n : ℤ, dx.natAbs ≤ 1 ∧ dy.natAbs ≤ 1 ∧ 0 < k ∧ k < n ∧
    fileOf m = fileOf a + k * dx ∧ rankOf m = rankOf a + k * dy ∧
    fileOf c = fileOf a + n * dx ∧ rankOf c = rankOf a + n * dy

/-- No piece stands strictly between `a` and `c`. -/
def Clear (b : Board) (a c : Square) : Prop := ∀ m, Between a m c → b m = none

def RookLine (a c : Square) : Prop := a ≠ c ∧ (fileOf a = fileOf c ∨ rankOf a = rankOf c)

def BishopLine (a c : Square) : Prop := a ≠ c ∧ fileDist a c = rankDist a c

def KnightJump (a c : Square) : Prop :=
  (fileDist a c = 1 ∧ rankDist a c = 2) ∨ (fileDist a c = 2 ∧ rankDist a c = 1)

def KingStep (a c : Square) : Prop := a ≠ c ∧ fileDist a c ≤ 1 ∧ rankDist a c ≤ 1

/-- `c` is diagonally in front of `a`, on an adjacent file, for a pawn of colour `col`. -/
def PawnDiagonal (col : Color) (a c : Square) : Prop :=
  fileDist a c = 1 ∧ rankOf c = rankOf a + forward col

/-- The piece `pc` standing on `a` attacks the square `c` (articles 3.1 to 3.8). A piece attacks
a square even when it is pinned. For king, queen, rook, bishop and knight these are also the
squares the piece may move to, castling aside. -/
def Reaches (b : Board) (pc : Piece) (a c : Square) : Prop :=
  match pc.kind with
  | .king => KingStep a c
  | .queen => (RookLine a c ∨ BishopLine a c) ∧ Clear b a c
  | .rook => RookLine a c ∧ Clear b a c
  | .bishop => BishopLine a c ∧ Clear b a c
  | .knight => KnightJump a c
  | .pawn => PawnDiagonal pc.color a c

/-- The square `c` is attacked by a piece of colour `attacker`. -/
def Attacked (b : Board) (attacker : Color) (c : Square) : Prop :=
  ∃ a pc, b a = some pc ∧ pc.color = attacker ∧ Reaches b pc a c

/-- The king of colour `col` is in check. -/
def InCheck (b : Board) (col : Color) : Prop :=
  ∃ k, b k = some ⟨col, .king⟩ ∧ Attacked b col.other k

/-- A position: the board, the player having the move, the castling rights of each colour (the
king and the rook of that side have not moved) and, right after a pawn advanced two squares, the
square it passed over. -/
structure Position where
  board : Board
  turn : Color
  castleShort : Color → Bool
  castleLong : Color → Bool
  enPassant : Option Square

/-- A move: origin, destination and, for a pawn reaching the last rank, the new piece. Castling
is the move of the king by two squares; capturing en passant is the diagonal move of the pawn. -/
structure Move where
  src : Square
  dst : Square
  promotion : Option Kind

/-- Pawn moves (article 3.7): one square forward, two squares forward from the starting rank,
capture diagonally forward, capture en passant; promotion exactly on the last rank. -/
def PawnMove (p : Position) (m : Move) : Prop :=
  ((fileOf m.dst = fileOf m.src ∧ rankOf m.dst = rankOf m.src + forward p.turn ∧
      p.board m.dst = none) ∨
    (fileOf m.dst = fileOf m.src ∧ m.src.2 = pawnRank p.turn ∧
      rankOf m.dst = rankOf m.src + 2 * forward p.turn ∧
      p.board m.dst = none ∧ p.board (m.src.1, passedRank p.turn) = none) ∨
    (PawnDiagonal p.turn m.src m.dst ∧
      ((∃ q, p.board m.dst = some q ∧ q.color = p.turn.other) ∨ p.enPassant = some m.dst))) ∧
  (if m.dst.2 = lastRank p.turn then
      m.promotion = some .queen ∨ m.promotion = some .rook ∨
        m.promotion = some .bishop ∨ m.promotion = some .knight
    else m.promotion = none)

/-- Castling on the king's side (article 3.8.2). -/
def CastleShort (p : Position) (m : Move) : Prop :=
  m.src = (4, homeRank p.turn) ∧ m.dst = (6, homeRank p.turn) ∧ p.castleShort p.turn = true ∧
  p.board (4, homeRank p.turn) = some ⟨p.turn, .king⟩ ∧
  p.board (7, homeRank p.turn) = some ⟨p.turn, .rook⟩ ∧
  p.board (5, homeRank p.turn) = none ∧ p.board (6, homeRank p.turn) = none ∧
  ¬ Attacked p.board p.turn.other (4, homeRank p.turn) ∧
  ¬ Attacked p.board p.turn.other (5, homeRank p.turn) ∧
  ¬ Attacked p.board p.turn.other (6, homeRank p.turn)

/-- Castling on the queen's side (article 3.8.2). -/
def CastleLong (p : Position) (m : Move) : Prop :=
  m.src = (4, homeRank p.turn) ∧ m.dst = (2, homeRank p.turn) ∧ p.castleLong p.turn = true ∧
  p.board (4, homeRank p.turn) = some ⟨p.turn, .king⟩ ∧
  p.board (0, homeRank p.turn) = some ⟨p.turn, .rook⟩ ∧
  p.board (1, homeRank p.turn) = none ∧ p.board (2, homeRank p.turn) = none ∧
  p.board (3, homeRank p.turn) = none ∧
  ¬ Attacked p.board p.turn.other (4, homeRank p.turn) ∧
  ¬ Attacked p.board p.turn.other (3, homeRank p.turn) ∧
  ¬ Attacked p.board p.turn.other (2, homeRank p.turn)

/-- The move obeys the rules of movement; the safety of the own king is not yet considered. -/
def PseudoLegal (p : Position) (m : Move) : Prop :=
  ∃ pc, p.board m.src = some pc ∧ pc.color = p.turn ∧
    (∀ q, p.board m.dst = some q → q.color ≠ p.turn) ∧
    (if pc.kind = .pawn then PawnMove p m
      else m.promotion = none ∧
        (Reaches p.board pc m.src m.dst ∨
          (pc.kind = .king ∧ (CastleShort p m ∨ CastleLong p m))))

/-- The position after a move. -/
def play (p : Position) (m : Move) : Position where
  board :=
    let moved : Option Piece := (p.board m.src).map fun pc =>
      match m.promotion with
      | some k => ⟨pc.color, k⟩
      | none => pc
    let b1 : Board := Function.update (Function.update p.board m.src none) m.dst moved
    -- en passant: a pawn moves diagonally to an empty square, the pawn beside it is removed
    let b2 : Board :=
      if p.board m.src = some ⟨p.turn, .pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
        Function.update b1 (m.dst.1, m.src.2) none
      else b1
    -- castling: the rook is put on the square the king has crossed
    if p.board m.src = some ⟨p.turn, .king⟩ ∧ m.src = (4, homeRank p.turn) ∧
        m.dst = (6, homeRank p.turn) then
      Function.update (Function.update b2 (7, homeRank p.turn) none) (5, homeRank p.turn)
        (some ⟨p.turn, .rook⟩)
    else if p.board m.src = some ⟨p.turn, .king⟩ ∧ m.src = (4, homeRank p.turn) ∧
        m.dst = (2, homeRank p.turn) then
      Function.update (Function.update b2 (0, homeRank p.turn) none) (3, homeRank p.turn)
        (some ⟨p.turn, .rook⟩)
    else b2
  turn := p.turn.other
  castleShort := fun col =>
    p.castleShort col && decide (m.src ≠ (4, homeRank col) ∧ m.src ≠ (7, homeRank col) ∧
      m.dst ≠ (7, homeRank col))
  castleLong := fun col =>
    p.castleLong col && decide (m.src ≠ (4, homeRank col) ∧ m.src ≠ (0, homeRank col) ∧
      m.dst ≠ (0, homeRank col))
  enPassant :=
    if p.board m.src = some ⟨p.turn, .pawn⟩ ∧ m.src.2 = pawnRank p.turn ∧
        rankDist m.src m.dst = 2 then
      some (m.src.1, passedRank p.turn)
    else none

/-- A legal move: it obeys the rules of movement and does not leave the own king in check. -/
def Legal (p : Position) (m : Move) : Prop :=
  PseudoLegal p m ∧ ¬ InCheck (play p m).board p.turn

def Checkmate (p : Position) : Prop := InCheck p.board p.turn ∧ ¬ ∃ m, Legal p m

def Stalemate (p : Position) : Prop := ¬ InCheck p.board p.turn ∧ ¬ ∃ m, Legal p m

/-- `q` arises from `p` by one legal move. -/
def Next (p q : Position) : Prop := ∃ m, Legal p m ∧ play p m = q

/-- Dead position (article 5.2.2): no series of legal moves leads to a checkmate. -/
def Dead (p : Position) : Prop := ¬ ∃ q, Relation.ReflTransGen Next p q ∧ Checkmate q

/-- The pawn that has just advanced two squares can be captured en passant on `s`. -/
def EnPassantPossible (p : Position) (s : Square) : Prop :=
  p.enPassant = some s ∧
    ∃ m, Legal p m ∧ m.dst = s ∧ p.board m.src = some ⟨p.turn, .pawn⟩

/-- The same position in the sense of article 9.2.3. -/
def Same (p q : Position) : Prop :=
  p.board = q.board ∧ p.turn = q.turn ∧ p.castleShort = q.castleShort ∧
  p.castleLong = q.castleLong ∧ ∀ s, EnPassantPossible p s ↔ EnPassantPossible q s

/-- A game in progress: the current position, the number of half-moves made since the last pawn
move or capture, and the earlier positions, the most recent first. -/
structure Game where
  pos : Position
  clock : ℕ
  earlier : List Position

/-- The game after a move of the player having the move. -/
def Game.next (g : Game) (m : Move) : Game where
  pos := play g.pos m
  clock :=
    if g.pos.board m.src = some ⟨g.pos.turn, .pawn⟩ ∨ g.pos.board m.dst ≠ none then 0
    else g.clock + 1
  earlier := g.pos :: g.earlier

/-- The current position has appeared at least `n` times in the game, itself included. -/
def Repeated (n : ℕ) (g : Game) : Prop :=
  ∃ l : List Position, l.Sublist (g.pos :: g.earlier) ∧ l.length = n ∧ ∀ q ∈ l, Same g.pos q

inductive Outcome where
  | whiteWins
  | blackWins
  | draw

def winOf : Color → Outcome
  | .white => .whiteWins
  | .black => .blackWins

/-- The game is over with outcome `o`: checkmate (article 5.1.1), or else stalemate, dead position
(5.2), fivefold repetition or the 75-move rule (9.6). -/
def Ended (g : Game) (o : Outcome) : Prop :=
  (Checkmate g.pos ∧ o = winOf g.pos.turn.other) ∨
  (¬ Checkmate g.pos ∧ o = .draw ∧
    (Stalemate g.pos ∨ Dead g.pos ∨ Repeated 5 g ∨ 150 ≤ g.clock))

/-- The player having the move may claim a draw (articles 9.2 and 9.3): threefold repetition or
the 50-move rule holds already, or will hold after a legal move of that player. -/
def CanClaimDraw (g : Game) : Prop :=
  Repeated 3 g ∨ 100 ≤ g.clock ∨
    ∃ m, Legal g.pos m ∧ (Repeated 3 (g.next m) ∨ 100 ≤ (g.next m).clock)

/-- Player `c` has a strategy from `g` such that every game played according to it ends, with an
outcome satisfying `goal`, whatever the opponent does. -/
inductive Guarantees (c : Color) (goal : Outcome → Prop) : Game → Prop where
  | ended {g : Game} {o : Outcome} : Ended g o → goal o → Guarantees c goal g
  | claim {g : Game} : (∀ o, ¬ Ended g o) → g.pos.turn = c → CanClaimDraw g → goal .draw →
      Guarantees c goal g
  | move {g : Game} (m : Move) : (∀ o, ¬ Ended g o) → g.pos.turn = c → Legal g.pos m →
      Guarantees c goal (g.next m) → Guarantees c goal g
  | reply {g : Game} : (∀ o, ¬ Ended g o) → g.pos.turn ≠ c → (CanClaimDraw g → goal .draw) →
      (∀ m, Legal g.pos m → Guarantees c goal (g.next m)) → Guarantees c goal g

/-- The pieces on the first and the last rank, from the a-file to the h-file. -/
def backRank (file : Fin 8) : Kind :=
  match file.val with
  | 0 => .rook
  | 1 => .knight
  | 2 => .bishop
  | 3 => .queen
  | 4 => .king
  | 5 => .bishop
  | 6 => .knight
  | _ => .rook

def initialBoard : Board := fun s =>
  if s.2 = 0 then some ⟨.white, backRank s.1⟩
  else if s.2 = 1 then some ⟨.white, .pawn⟩
  else if s.2 = 6 then some ⟨.black, .pawn⟩
  else if s.2 = 7 then some ⟨.black, backRank s.1⟩
  else none

/-- The start of a game: the initial position, White to move, all castling rights. -/
def initial : Game where
  pos :=
    { board := initialBoard
      turn := .white
      castleShort := fun _ => true
      castleLong := fun _ => true
      enPassant := none }
  clock := 0
  earlier := []

end OMA.S_wp_first_move_advantage_in_chess

/-! ### ChessHistorySearch -/
namespace ChessMoveDecisions
open OMA.S_wp_first_move_advantage_in_chess

private def strictly (x y z : ℤ) := (x < y ∧ y < z) ∨ (z < y ∧ y < x)

private def middle (a m c : Square) : Prop :=
  (fileOf a = fileOf c ∧ fileOf m = fileOf a ∧ strictly (rankOf a) (rankOf m) (rankOf c)) ∨
  (strictly (fileOf a) (fileOf m) (fileOf c) ∧
    ((rankOf m = rankOf a ∧ rankOf c = rankOf a) ∨
    (rankOf m - rankOf a = fileOf m - fileOf a ∧ rankOf c - rankOf a = fileOf c - fileOf a) ∨
    (rankOf m - rankOf a = fileOf a - fileOf m ∧ rankOf c - rankOf a = fileOf a - fileOf c))) ∨
  (fileOf a = fileOf c ∧ rankOf a = rankOf c ∧ fileOf m = fileOf a ∧ rankOf m = rankOf a)

private theorem middle_iff (a m c : Square) : middle a m c ↔ Between a m c := by
  constructor
  · intro h
    rcases h with ⟨_, _, hi | hi⟩ | ⟨lo | lo, flat | up | down⟩ | same
    · exact ⟨0, 1, rankOf m - rankOf a, rankOf c - rankOf a, by simp_all⟩
    · exact ⟨0, -1, rankOf a - rankOf m, rankOf a - rankOf c, by simp_all⟩
    · exact ⟨1, 0, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all⟩
    · exact ⟨1, 1, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all; omega⟩
    · exact ⟨1, -1, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all; omega⟩
    · exact ⟨-1, 0, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all⟩
    · exact ⟨-1, -1, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all; omega⟩
    · exact ⟨-1, 1, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all; omega⟩
    · exact ⟨0, 0, 1, 2, by simp_all⟩
  · rintro ⟨dx, dy, k, n, hx, hy, hk, hkn, hm, hr, hc, hcr⟩
    have X : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
    have Y : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
    rcases X with rfl | rfl | rfl <;> rcases Y with rfl | rfl | rfl <;>
      simp only [Int.mul_neg, mul_one, mul_zero, add_zero] at * <;>
      unfold middle strictly <;> omega

instance (a m c : Square) : Decidable (Between a m c) := by
  let : Decidable (middle a m c) := by unfold middle strictly; infer_instance
  exact decidable_of_iff _ (middle_iff a m c)
instance (b : Board) (a c : Square) : Decidable (Clear b a c) := by unfold Clear; infer_instance
instance (b : Board) (pc : Piece) (a c : Square) : Decidable (Reaches b pc a c) := by
  cases pc with
  | mk color kind =>
    cases kind <;> simp only [Reaches, KingStep, RookLine, BishopLine, KnightJump, PawnDiagonal] <;> infer_instance

private def existsPiece (s : Option Piece) (P : Piece → Prop) [DecidablePred P] :
    Decidable (∃ q, s = some q ∧ P q) := by
  cases s with
  | none => exact isFalse (by simp)
  | some q => exact decidable_of_iff (P q) (by simp)
private def allPiece (s : Option Piece) (P : Piece → Prop) [DecidablePred P] :
    Decidable (∀ q, s = some q → P q) := by
  cases s with
  | none => exact isTrue (by simp)
  | some q => exact decidable_of_iff (P q) (by simp)

instance (b : Board) (col : Color) (c : Square) : Decidable (Attacked b col c) := by
  unfold Attacked
  let : DecidablePred (fun a => ∃ pc, b a = some pc ∧ pc.color = col ∧ Reaches b pc a c) :=
    fun a => existsPiece (b a) _
  infer_instance
instance (b : Board) (col : Color) : Decidable (InCheck b col) := by unfold InCheck; infer_instance
instance (p : Position) (m : Move) : Decidable (PawnMove p m) := by
  let : Decidable (∃ q, p.board m.dst = some q ∧ q.color = p.turn.other) :=
    existsPiece (p.board m.dst) _
  unfold PawnMove PawnDiagonal
  infer_instance
instance (p : Position) (m : Move) : Decidable (CastleShort p m) := by unfold CastleShort; infer_instance
instance (p : Position) (m : Move) : Decidable (CastleLong p m) := by unfold CastleLong; infer_instance
instance (p : Position) (m : Move) : Decidable (PseudoLegal p m) := by
  let : Decidable (∀ q, p.board m.dst = some q → q.color ≠ p.turn) := allPiece (p.board m.dst) _
  unfold PseudoLegal
  exact existsPiece (p.board m.src) _
instance (p : Position) (m : Move) : Decidable (Legal p m) := by unfold Legal; infer_instance

end ChessMoveDecisions

/-! Exact transport of strategies between histories, counting only positions
which can still be reached by legal moves from the current position. -/
namespace ChessReachableHistory
open OMA.S_wp_first_move_advantage_in_chess
open scoped Classical
abbrev Reach := Relation.ReflTransGen Next

noncomputable def visits (p : Position) (l : List Position) : ℕ := by
  classical
  exact (l.filter (fun q => decide (Same p q))).length

theorem visits_cons (p q : Position) (l : List Position) :
    visits p (q :: l) = (if Same p q then 1 else 0) + visits p l := by
  classical
  by_cases h : Same p q <;> simp [visits, h, Nat.add_comm]

theorem repeated_count (g : Game) (n : ℕ) :
    Repeated n g ↔ n ≤ visits g.pos (g.pos :: g.earlier) := by
  classical
  let f := fun q => decide (Same g.pos q)
  change _ ↔ n ≤ ((g.pos :: g.earlier).filter f).length
  constructor
  · rintro ⟨l, hs, hl, hall⟩
    have hf : l.filter f = l := List.filter_eq_self.mpr (by simpa [f] using hall)
    have h := (hs.filter f).length_le
    rwa [hf, hl] at h
  · intro hn
    let l := (g.pos :: g.earlier).filter f
    refine ⟨l.take n, (List.take_sublist ..).trans List.filter_sublist, ?_, ?_⟩
    · exact List.length_take_of_le hn
    · intro q hq
      have hmem : q ∈ l := (List.take_sublist ..).subset hq
      exact of_decide_eq_true (List.mem_filter.mp hmem).2

structure Agrees (g h : Game) : Prop where
  pos : g.pos = h.pos
  clock : g.clock = h.clock
  seen : ∀ p, Reach g.pos p → visits p g.earlier = visits p h.earlier

theorem Agrees.symm {g h : Game} (a : Agrees g h) : Agrees h g :=
  ⟨a.pos.symm, a.clock.symm, fun p hp => (a.seen p (a.pos ▸ hp)).symm⟩

theorem Agrees.next {g h : Game} (a : Agrees g h) (m : Move) (hm : Legal g.pos m) :
    Agrees (g.next m) (h.next m) := by
  refine ⟨by simp [Game.next, a.pos], by simp [Game.next, a.pos, a.clock], ?_⟩
  intro p hp
  have hh : Reach g.pos p := hp.head ⟨m, hm, rfl⟩
  simp only [Game.next, visits_cons, a.seen p hh, a.pos]

theorem Agrees.repeated {g h : Game} (a : Agrees g h) (n : ℕ) :
    Repeated n g ↔ Repeated n h := by
  have he := a.seen g.pos .refl
  simp only [repeated_count, visits_cons, ← a.pos, he]

theorem Agrees.ended {g h : Game} (a : Agrees g h) (o : Outcome) :
    Ended g o ↔ Ended h o := by
  simp only [Ended, a.pos, a.clock, a.repeated]

theorem Agrees.claimForward {g h : Game} (a : Agrees g h) :
    CanClaimDraw g → CanClaimDraw h := by
  rintro (hr | hc | ⟨m, hm, hv⟩)
  · exact Or.inl ((a.repeated 3).mp hr)
  · exact Or.inr (Or.inl (a.clock ▸ hc))
  · have b := a.next m hm
    exact Or.inr (Or.inr ⟨m, a.pos ▸ hm, hv.imp (b.repeated 3).mp (fun hc => b.clock ▸ hc)⟩)

theorem transport {c : Color} {P : Outcome → Prop} {g : Game} (hg : Guarantees c P g) :
    ∀ {h}, Agrees g h → Guarantees c P h := by
  induction hg with
  | ended he ho => exact fun a => .ended ((a.ended _).mp he) ho
  | claim live turn claim goal =>
    intro h a
    exact .claim (fun o ho => live o ((a.ended o).mpr ho)) (a.pos ▸ turn) (a.claimForward claim) goal
  | move m live turn legal _ ih =>
    intro h a
    exact .move m (fun o ho => live o ((a.ended o).mpr ho)) (a.pos ▸ turn)
      (a.pos ▸ legal) (ih (a.next m legal))
  | reply live turn draw _ ih =>
    intro h a
    apply Guarantees.reply (fun o ho => live o ((a.ended o).mpr ho)) (a.pos ▸ turn)
      (fun hc => draw (a.symm.claimForward hc))
    intro m hm
    have hl := a.pos.symm ▸ hm
    exact ih m hl (a.next m hl)

theorem Agrees.guarantees {g h : Game} (a : Agrees g h) (c : Color) (P : Outcome → Prop) :
    Guarantees c P g ↔ Guarantees c P h :=
  ⟨fun hg => transport hg a, fun hh => transport hh a.symm⟩

theorem erase_history (g : Game)
    (never : ∀ p, Reach g.pos p → ∀ q ∈ g.earlier, ¬ Same p q) :
    Agrees g {g with earlier := []} := by
  classical
  refine ⟨rfl, rfl, ?_⟩
  intro p hp
  simpa [visits, List.filter_eq_nil_iff] using never p hp

end ChessReachableHistory

namespace ChessPawnHistory
open OMA.S_wp_first_move_advantage_in_chess ChessReachableHistory

def advance (c : Color) (s : Square) : ℤ :=
  match c with
  | .white => rankOf s
  | .black => 7 - rankOf s

private theorem update_pawn {b : Board} {c : Color} {t s : Square} {v : Option Piece}
    (hv : v ≠ some ⟨c,.pawn⟩)
    (h : Function.update b s v t = some ⟨c,.pawn⟩) : b t = some ⟨c,.pawn⟩ := by
  by_cases e : t = s <;> simp_all

private theorem play_pawn_source {p : Position} {m : Move} {c : Color} {t : Square}
    (h : (play p m).board t = some ⟨c,.pawn⟩) :
    (t ≠ m.src ∧ p.board t = some ⟨c,.pawn⟩) ∨
    (t = m.dst ∧ (p.board m.src).map (fun pc => match m.promotion with
      | some k => (⟨pc.color,k⟩ : Piece) | none => pc) = some ⟨c,.pawn⟩) := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  have hb : b₂ t = some ⟨c,.pawn⟩ := by
    change (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) t = _ at h
    split at h
    · exact update_pawn (by simp) (update_pawn (by simp) h)
    · split at h
      · exact update_pawn (by simp) (update_pawn (by simp) h)
      · exact h
  have hb₁ : b₁ t = some ⟨c,.pawn⟩ := by
    dsimp only [b₂] at hb
    split at hb
    · exact update_pawn (by simp) hb
    · exact hb
  by_cases ed : t = m.dst
  · exact Or.inr ⟨ed, by change moved = _; simpa only [b₁, ed, Function.update_self] using hb₁⟩
  · have hh : Function.update p.board m.src none t = some ⟨c,.pawn⟩ := by
      simpa only [b₁, Function.update_of_ne ed] using hb₁
    by_cases es : t = m.src
    · simp [es] at hh
    · exact Or.inl ⟨es, by simpa only [Function.update_of_ne es] using hh⟩

private theorem pawn_advanced {p : Position} {m : Move} (hm : PawnMove p m) :
    advance p.turn m.src < advance p.turn m.dst := by
  rcases hm.1 with a|a|a
  · have h := a.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have h := a.2.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have h := a.1.2
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega

private theorem no_pawn_promotion {p : Position} {m : Move} (hm : PseudoLegal p m) :
    m.promotion ≠ some .pawn := by
  obtain ⟨pc, _, _, _, how⟩ := hm
  split at how
  · have h := how.2
    split at h <;> simp_all
    rcases h with h | h | h | h <;> simp_all
  · simp [how.1]

/-- Every surviving pawn either already stood here or arrived from a strictly
earlier rank in its own direction. This covers promotion, en passant and castling. -/
theorem pawn_trace {p : Position} {m : Move} {c : Color} {t : Square}
    (hl : Legal p m) (h : (play p m).board t = some ⟨c,.pawn⟩) :
    (t ≠ m.src ∧ p.board t = some ⟨c,.pawn⟩) ∨
      (t = m.dst ∧ p.board m.src = some ⟨c,.pawn⟩ ∧ advance c m.src < advance c t) := by
  rcases play_pawn_source h with ho | ⟨rfl, moved⟩
  · exact Or.inl ho
  have no := no_pawn_promotion hl.1
  obtain ⟨pc, hs, turn, _, how⟩ := hl.1
  cases pr : m.promotion with
  | some k =>
    simp [hs, pr] at moved
    obtain ⟨_, rfl⟩ := moved
    exact (no pr).elim
  | none =>
    have eq : pc = ⟨c,.pawn⟩ := by simpa [hs, pr] using moved
    subst pc
    have mp : PawnMove p m := by simpa using how
    change c = p.turn at turn
    exact Or.inr ⟨rfl, hs, turn.symm ▸ pawn_advanced mp⟩

theorem pawn_origin {p : Position} {m : Move} {c : Color} {t : Square}
    (hl : Legal p m) (h : (play p m).board t = some ⟨c,.pawn⟩) :
    p.board t = some ⟨c,.pawn⟩ ∨
      ∃ s, p.board s = some ⟨c,.pawn⟩ ∧ advance c s < advance c t := by
  rcases pawn_trace hl h with ⟨_, old⟩ | ⟨_, src, adv⟩
  · exact Or.inl old
  · exact Or.inr ⟨_,src,adv⟩

def BackClear (c : Color) (p : Position) : Prop :=
  ∀ s, advance c s = 0 → p.board s ≠ some ⟨c,.pawn⟩

theorem advance_nonnegative (c : Color) (s : Square) : 0 ≤ advance c s := by
  have := s.2.isLt
  cases c <;> dsimp [advance, rankOf] <;> omega

theorem back_preserved {p q : Position} {c : Color} (step : Next p q) (hb : BackClear c p) :
    BackClear c q := by
  obtain ⟨m, hm, rfl⟩ := step
  intro t ht hout
  rcases pawn_origin hm hout with old | ⟨s, _, hlt⟩
  · exact hb _ ht old
  · have := advance_nonnegative c s
    omega

/-- After a pawn has left its starting square, a pawn of that colour can
never occupy that square again in any continuation with no pawns on its back rank. -/
theorem vacancy_persists {p q : Position} {c : Color} {t : Square}
    (start : advance c t = 1) (valid : BackClear c p)
    (empty : p.board t ≠ some ⟨c,.pawn⟩) (path : Reach p q) :
    BackClear c q ∧ q.board t ≠ some ⟨c,.pawn⟩ := by
  induction path with
  | refl => exact ⟨valid, empty⟩
  | tail _ step ih =>
    refine ⟨back_preserved step ih.1, ?_⟩
    obtain ⟨m, hm, rfl⟩ := step
    intro h
    rcases pawn_origin hm h with old | ⟨s,hs,hlt⟩
    · exact ih.2 old
    · have := advance_nonnegative c s
      exact ih.1 s (by omega) hs

end ChessPawnHistory

namespace ChessIrreversible
open OMA.S_wp_first_move_advantage_in_chess ChessReachableHistory ChessPawnHistory
open Finset

/-- A pawn contributes eight on its back rank, one on the promotion rank, and
zero once captured or promoted. All square weights are positive. -/
def squareWeight (c : Color) (p : Position) (s : Square) : ℤ :=
  if p.board s = some ⟨c,.pawn⟩ then 8 - advance c s else 0
def pawnWeight (c : Color) (p : Position) : ℤ := ∑ s, squareWeight c p s

private theorem positiveWeight (c : Color) (s : Square) : 0 < 8 - advance c s := by
  have := s.2.isLt
  cases c <;> dsimp [advance, rankOf] <;> omega
private theorem nonnegative (c : Color) (p : Position) (s : Square) : 0 ≤ squareWeight c p s := by
  unfold squareWeight
  split <;> first | exact (positiveWeight _ _).le | rfl

private theorem separate {p : Position} {m : Move} (hm : Legal p m) : m.src ≠ m.dst := by
  obtain ⟨pc, hs, turn, dst, _⟩ := hm.1
  intro eq
  exact dst pc (eq ▸ hs) turn

private theorem pairSum (f : Square → ℤ) {s d : Square} (hd : s ≠ d) :
    (∑ x, f x) = (∑ x ∈ (univ.erase s).erase d, f x) + f d + f s := by
  rw [((univ.erase s).sum_erase_add f (mem_erase.mpr ⟨hd.symm, mem_univ _⟩)),
      univ.sum_erase_add f (mem_univ _)]

private theorem outside {p : Position} {m : Move} {c : Color} (hm : Legal p m)
    (s : Square) (sd : s ≠ m.dst) : squareWeight c (play p m) s ≤ squareWeight c p s := by
  by_cases hp : (play p m).board s = some ⟨c,.pawn⟩
  · rcases pawn_trace hm hp with ⟨_, old⟩ | ⟨eq, _⟩
    · simp [squareWeight, hp, old]
    · exact (sd eq).elim
  · simpa [squareWeight, hp] using nonnegative c p s

theorem pawn_weight_strict {p : Position} {m : Move} {c : Color}
    (hm : Legal p m) (src : p.board m.src = some ⟨c,.pawn⟩) :
    pawnWeight c (play p m) < pawnWeight c p := by
  have sep := separate hm
  have srcgone : (play p m).board m.src ≠ some ⟨c,.pawn⟩ := by
    intro hp
    rcases pawn_trace hm hp with ⟨bad,_⟩ | ⟨bad,_⟩
    · exact bad rfl
    · exact sep bad
  have pair : squareWeight c (play p m) m.dst + squareWeight c (play p m) m.src <
      squareWeight c p m.dst + squareWeight c p m.src := by
    have d := nonnegative c p m.dst
    by_cases h : (play p m).board m.dst = some ⟨c,.pawn⟩
    · obtain ⟨pc, hpc, turn, dst, _⟩ := hm.1
      rw [src] at hpc
      cases hpc
      have impossible : p.board m.dst ≠ some ⟨c,.pawn⟩ := fun old => dst _ old turn
      rcases pawn_trace hm h with ⟨_,old⟩ | ⟨_,_,lt⟩
      · exact (impossible old).elim
      · simp only [squareWeight, h, srcgone, impossible, src, if_false, if_true] at *
        omega
    · have hpos := positiveWeight c m.src
      simp only [squareWeight, h, srcgone, src, if_false, if_true] at *
      omega
  have rest : (∑ s ∈ (univ.erase m.src).erase m.dst, squareWeight c (play p m) s) ≤
      ∑ s ∈ (univ.erase m.src).erase m.dst, squareWeight c p s :=
    sum_le_sum (fun s hs => outside hm s (mem_erase.mp hs).1)
  unfold pawnWeight
  rw [pairSum _ sep, pairSum (squareWeight c p) sep]
  omega

theorem pawn_weight_le {p : Position} {m : Move} (hm : Legal p m) (c : Color) :
    pawnWeight c (play p m) ≤ pawnWeight c p := by
  by_cases src : p.board m.src = some ⟨c,.pawn⟩
  · exact (pawn_weight_strict hm src).le
  apply sum_le_sum
  intro s _
  by_cases h : (play p m).board s = some ⟨c,.pawn⟩
  · rcases pawn_trace hm h with ⟨_,old⟩ | ⟨_,bad,_⟩
    · simp [squareWeight, h, old]
    · exact (src bad).elim
  · simpa [squareWeight, h] using nonnegative c p s

theorem along_path {p q : Position} (path : Reach p q) (c : Color) :
    pawnWeight c q ≤ pawnWeight c p := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨m, hm, rfl⟩ := step
    exact (pawn_weight_le hm c).trans ih

def Past (g : Game) : Prop := ∀ p ∈ g.earlier, Reach p g.pos
theorem initial_past : Past initial := by simp [Past, initial]
theorem past_next {g : Game} (past : Past g) {m : Move} (hm : Legal g.pos m) : Past (g.next m) := by
  intro p hp
  have step : Next g.pos (g.next m).pos := ⟨_,hm,rfl⟩
  rcases List.mem_cons.mp hp with rfl | old
  · exact .single step
  · exact (past _ old).tail step

/-- After any legal pawn move in a game with genuine history, the complete
earlier history can be discarded for every future strategy question. -/
theorem forget_pawn_move {g : Game} (past : Past g) {m : Move} {c : Color}
    (hm : Legal g.pos m) (src : g.pos.board m.src = some ⟨c,.pawn⟩) :
    Agrees (g.next m) {(g.next m) with earlier := []} := by
  apply erase_history
  intro p path q mem same
  have future := along_path path c
  have strict := pawn_weight_strict hm src
  have old : pawnWeight c g.pos ≤ pawnWeight c q := by
    rcases List.mem_cons.mp mem with rfl | before
    · rfl
    · exact along_path (past _ before) c
  have eq : pawnWeight c p = pawnWeight c q := by
    simp only [pawnWeight, squareWeight, same.1]
  change pawnWeight c p ≤ pawnWeight c (play g.pos m) at future
  omega

end ChessIrreversible

namespace ChessCaptureHistory
open OMA.S_wp_first_move_advantage_in_chess ChessReachableHistory ChessIrreversible
open Finset

def occupied : Option Piece → ℤ
  | none => 0
  | some _ => 1
def material (b : Board) : ℤ := ∑ s, occupied (b s)

theorem occ_nonnegative (v : Option Piece) : 0 ≤ occupied v := by cases v <;> simp [occupied]
theorem occ_pos {v : Option Piece} (h : v ≠ none) : occupied v = 1 := by cases v <;> simp_all [occupied]
theorem material_update (b : Board) (s : Square) (v : Option Piece) :
    material (Function.update b s v) = material b + occupied v - occupied (b s) := by
  let f := fun t => occupied (Function.update b s v t)
  let k := fun t => occupied (b t)
  have he : (∑ t ∈ univ.erase s, f t) = ∑ t ∈ univ.erase s, k t := by
    apply sum_congr rfl
    intro t ht
    simp [f,k,Function.update_of_ne (mem_erase.mp ht).1]
  have h₁ := univ.sum_erase_add f (mem_univ s)
  have h₂ := univ.sum_erase_add k (mem_univ s)
  change (∑ t, f t) = (∑ t, k t) + _ - _
  have hf : f s = occupied v := by simp [f]
  have hk : k s = occupied (b s) := rfl
  omega

private theorem rook_shift (b : Board) (a t : Square) (c : Color)
    (h : b a = some ⟨c,.rook⟩) :
    material (Function.update (Function.update b a none) t (some ⟨c,.rook⟩)) ≤ material b := by
  rw [material_update, material_update, h]
  have := occ_nonnegative (Function.update b a none t)
  simp only [occupied] at *
  omega

theorem short_rook {p : Position} {m : Move} (hm : Legal p m)
    (k : p.board m.src = some ⟨p.turn,.king⟩)
    (s : m.src = (4, homeRank p.turn)) (t : m.dst = (6, homeRank p.turn)) :
    p.board (7,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [k] at hs
  cases hs
  simp only [reduceCtorEq, if_false, Reaches, true_and] at how
  rcases how.2 with step | (castle | castle)
  · have := step.2.1
    norm_num [s,t,fileDist,fileOf] at this
  · exact castle.2.2.2.2.1
  · have := castle.2.1
    simp [t] at this

theorem long_rook {p : Position} {m : Move} (hm : Legal p m)
    (k : p.board m.src = some ⟨p.turn,.king⟩)
    (s : m.src = (4, homeRank p.turn)) (t : m.dst = (2, homeRank p.turn)) :
    p.board (0,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [k] at hs
  cases hs
  simp only [reduceCtorEq, if_false, Reaches, true_and] at how
  rcases how.2 with step | (castle | castle)
  · have := step.2.1
    norm_num [s,t,fileDist,fileOf] at this
  · have := castle.2.1
    simp [t] at this
  · exact castle.2.2.2.2.1

theorem material_move {p : Position} {m : Move} (hm : Legal p m) :
    material (play p m).board ≤ material p.board - occupied (p.board m.dst) := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc, hs, turn, dst, _⟩ := hm.1
  have sep : m.dst ≠ m.src := fun eq => dst pc (eq.symm ▸ hs) turn
  have base : material b₁ = material p.board - occupied (p.board m.dst) := by
    dsimp only [b₁]
    rw [material_update, material_update, Function.update_of_ne sep, hs]
    simp [moved, hs, occupied]
  have ep : material b₂ ≤ material b₁ := by
    dsimp only [b₂]
    split
    · rw [material_update]
      have := occ_nonnegative (b₁ (m.dst.1,m.src.2))
      simp only [occupied] at *
      omega
    · rfl
  rw [← base]
  apply le_trans _ ep
  change material (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) ≤ _
  split
  · rename_i h
    obtain ⟨hk, hsrc, hdst⟩ := h
    apply rook_shift
    have old := short_rook hm hk hsrc hdst
    have epOff : b₂ = b₁ := by simp [b₂, hk]
    simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
  · split
    · rename_i h
      obtain ⟨hk,hsrc,hdst⟩ := h
      apply rook_shift
      have old := long_rook hm hk hsrc hdst
      have epOff : b₂ = b₁ := by simp [b₂, hk]
      simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
    · rfl

theorem material_path {p q : Position} (path : Reach p q) : material q.board ≤ material p.board := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨m, hm, rfl⟩ := step
    have a := material_move hm
    exact (le_trans a (sub_le_self _ (occ_nonnegative _))).trans ih

theorem forget_capture {g : Game} (past : Past g) {m : Move}
    (hm : Legal g.pos m) (capt : g.pos.board m.dst ≠ none) :
    Agrees (g.next m) {(g.next m) with earlier := []} := by
  apply erase_history
  intro p path q mem same
  have future := material_path path
  have drop := material_move hm
  rw [occ_pos capt] at drop
  have old : material g.pos.board ≤ material q.board := by
    rcases List.mem_cons.mp mem with rfl | before
    · rfl
    · exact material_path (past _ before)
  change material p.board ≤ material (play g.pos m).board at future
  rw [same.1] at future
  omega

end ChessCaptureHistory

namespace ChessFiniteHorizon
open OMA.S_wp_first_move_advantage_in_chess ChessIrreversible ChessPawnHistory ChessCaptureHistory

/-- Each unit upper-bounds one future pawn move or capture. -/
def budget (p : Position) : ℤ := pawnWeight .white p + pawnWeight .black p + material p.board
def horizon (g : Game) : ℕ := 150 * (budget g.pos).toNat + (150 - g.clock)

private theorem pawn_nonnegative (c : Color) (p : Position) : 0 ≤ pawnWeight c p := by
  apply Finset.sum_nonneg
  intro s _
  have := s.2.isLt
  unfold squareWeight
  split
  · cases c <;> dsimp [advance, rankOf] <;> omega
  · rfl

theorem budget_nonnegative (p : Position) : 0 ≤ budget p := by
  have a := pawn_nonnegative .white p
  have b := pawn_nonnegative .black p
  have d : 0 ≤ material p.board := Finset.sum_nonneg (fun _ _ => occ_nonnegative _)
  unfold budget
  omega

theorem budget_le {p : Position} {m : Move} (hm : Legal p m) : budget (play p m) ≤ budget p := by
  have w := pawn_weight_le hm .white
  have b := pawn_weight_le hm .black
  have d := material_move hm
  have e := occ_nonnegative (p.board m.dst)
  unfold budget
  omega

theorem reset_strict {p : Position} {m : Move} (hm : Legal p m)
    (reset : p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none) :
    budget (play p m) < budget p := by
  have w := pawn_weight_le hm .white
  have b := pawn_weight_le hm .black
  have d := material_move hm
  have e := occ_nonnegative (p.board m.dst)
  unfold budget
  rcases reset with pawn | capt
  · have s := pawn_weight_strict hm pawn
    cases t : p.turn <;> rw [t] at s <;> omega
  · rw [occ_pos capt] at d
    omega

theorem budget_initial : budget initial.pos = 144 := by decide
theorem horizon_initial : horizon initial = 21750 := by rw [horizon, budget_initial]; decide

theorem horizon_decreases {g : Game} (live : ∀ o, ¬ Ended g o) {m : Move} (hm : Legal g.pos m) :
    horizon (g.next m) < horizon g := by
  have nmate : ¬ Checkmate g.pos := fun h => live _ (Or.inl ⟨h,rfl⟩)
  have hc : g.clock < 150 := by
    by_contra! h
    exact live .draw (Or.inr ⟨nmate,rfl,Or.inr (Or.inr (Or.inr h))⟩)
  have w := budget_le hm
  have low := budget_nonnegative (play g.pos m)
  simp only [horizon, Game.next]
  split
  · rename_i reset
    have := reset_strict hm reset
    omega
  · omega

/-- A legal history reaches a forced ending in at most this many plies,
even if nobody uses optional draw claims. -/
inductive Prefix : Game → ℕ → Prop where
  | stop (g) : Prefix g 0
  | step {g n} (m : Move) : (∀ o, ¬ Ended g o) → Legal g.pos m → Prefix (g.next m) n → Prefix g (n+1)

theorem bound {g : Game} {n : ℕ} (p : Prefix g n) : n ≤ horizon g := by
  induction p with
  | stop => exact Nat.zero_le _
  | step _ live hm _ ih =>
    have := horizon_decreases live hm
    omega

theorem initial_bound {n : ℕ} (p : Prefix initial n) : n ≤ 21750 := horizon_initial ▸ bound p

end ChessFiniteHorizon

namespace ChessBoundedSearch
open OMA.S_wp_first_move_advantage_in_chess ChessFiniteHorizon

def Active (g : Game) : Prop :=
  ¬ Checkmate g.pos ∧ ¬ Stalemate g.pos ∧ ¬ Repeated 5 g ∧ g.clock < 150

/-- A bounded non-loss test. Horizon zero leaves all outcomes open.
Dead positions need no reachability oracle inside the search. -/
def Held (c : Color) : ℕ → Game → Prop
  | 0, _ => True
  | n+1, g => (Checkmate g.pos → g.pos.turn ≠ c) ∧ (Active g →
      if g.pos.turn = c then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ Held c n (g.next m)
      else ∀ m, Legal g.pos m → Held c n (g.next m))

def nonloss (c : Color) (o : Outcome) : Prop := o ≠ winOf c.other

private theorem draw_ok (c : Color) : nonloss c .draw := by cases c <;> simp [nonloss, winOf, Color.other]
private theorem mate_ok {c t : Color} : nonloss c (winOf t.other) ↔ t ≠ c := by
  cases t <;> cases c <;> simp [nonloss, winOf, Color.other]

private theorem dead_no_mate {p : Position} (h : Dead p) : ¬ Checkmate p :=
  fun mate => h ⟨p,.refl,mate⟩
private theorem dead_after {p : Position} {m : Move} (h : Dead p) (hm : Legal p m) :
    Dead (play p m) := by
  rintro ⟨q, path, mate⟩
  exact h ⟨q,path.head ⟨m,hm,rfl⟩,mate⟩

private theorem active_move {g : Game} (ha : Active g) : ∃ m, Legal g.pos m := by
  by_contra absent
  by_cases check : InCheck g.pos.board g.pos.turn
  · exact ha.1 ⟨check,absent⟩
  · exact ha.2.1 ⟨check,absent⟩

theorem dead_held (c : Color) (n : ℕ) {g : Game} (hd : Dead g.pos) : Held c n g := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun hm => (dead_no_mate hd hm).elim, ?_⟩
    intro active
    split
    · obtain ⟨m,hm⟩ := active_move active
      exact Or.inr ⟨m,hm,ih (dead_after hd hm)⟩
    · exact fun _ hm => ih (dead_after hd hm)

theorem ended_held (c : Color) (n : ℕ) {g : Game} {o : Outcome} (he : Ended g o)
    (ok : nonloss c o) : Held c n g := by
  cases n with
  | zero => trivial
  | succ n =>
    rcases he with ⟨hm,rfl⟩ | ⟨nm,rfl,draw⟩
    · exact ⟨fun _ => mate_ok.mp ok, fun a => (a.1 hm).elim⟩
    · rcases draw with st | dead | rep | clock
      · exact ⟨fun h => (nm h).elim, fun a => (a.2.1 st).elim⟩
      · exact dead_held c _ dead
      · exact ⟨fun h => (nm h).elim, fun a => (a.2.2.1 rep).elim⟩
      · exact ⟨fun h => (nm h).elim, fun a => (Nat.not_lt_of_ge clock a.2.2.2).elim⟩

private theorem active_of_live {g : Game} (live : ∀ o, ¬ Ended g o) : Active g := by
  have nm : ¬ Checkmate g.pos := fun h => live _ (Or.inl ⟨h,rfl⟩)
  have noDraw : ¬(Stalemate g.pos ∨ Dead g.pos ∨ Repeated 5 g ∨ 150 ≤ g.clock) :=
    fun h => live .draw (Or.inr ⟨nm,rfl,h⟩)
  exact ⟨nm,fun h => noDraw (.inl h),fun h => noDraw (.inr (.inr (.inl h))),
    Nat.lt_of_not_ge (fun h => noDraw (.inr (.inr (.inr h))))⟩

theorem necessary (c : Color) (n : ℕ) {g : Game} (hg : Guarantees c (nonloss c) g) : Held c n g := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    cases hg with
    | ended he ok => exact ended_held c _ he ok
    | claim live turn claim _ =>
      exact ⟨fun hm => ((active_of_live live).1 hm).elim, fun _ => if_pos turn ▸ Or.inl claim⟩
    | move m live turn hm child =>
      refine ⟨fun h => ((active_of_live live).1 h).elim, fun _ => ?_⟩
      rw [if_pos turn]
      exact Or.inr ⟨m,hm,ih child⟩
    | reply live turn _ all =>
      refine ⟨fun h => ((active_of_live live).1 h).elim, fun _ => ?_⟩
      rw [if_neg turn]
      exact fun m hm => ih (all m hm)

theorem sufficient (c : Color) (n : ℕ) {g : Game} (enough : horizon g < n) (hold : Held c n g) :
    Guarantees c (nonloss c) g := by
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    obtain ⟨safe,step⟩ := hold
    by_cases done : ∃ o, Ended g o
    · obtain ⟨o,he⟩ := done
      apply Guarantees.ended he
      rcases he with ⟨hm,rfl⟩ | ⟨_,rfl,_⟩
      · exact mate_ok.mpr (safe hm)
      · exact draw_ok c
    · have live : ∀ o, ¬ Ended g o := fun o ho => done ⟨o,ho⟩
      have act := step (active_of_live live)
      split at act
      · rename_i turn
        rcases act with claim | ⟨m,hm,child⟩
        · exact .claim live turn claim (draw_ok c)
        · exact .move m live turn hm (ih (by have := horizon_decreases live hm; omega) child)
      · rename_i turn
        exact .reply live turn (fun _ => draw_ok c)
          (fun m hm => ih (by have := horizon_decreases live hm; omega) (act m hm))

theorem exact_at (c : Color) (g : Game) :
    Guarantees c (nonloss c) g ↔ Held c (horizon g + 1) g :=
  ⟨necessary c _,sufficient c _ (by omega)⟩

end ChessBoundedSearch
namespace ChessExecutable
open OMA.S_wp_first_move_advantage_in_chess
def squares : List Square := (List.finRange 8).flatMap (fun i => (List.finRange 8).map (fun j => (i,j)))
end ChessExecutable

/-! ### ChessClockAttack -/
/-! Finite forcing trees that end in checkmate of the designated defender.
They respect the 50/75 move rules. Their state carries no repetition history. -/
namespace ChessClockAttack
open OMA.S_wp_first_move_advantage_in_chess ChessFiniteHorizon

def nextClock (p : Position) (m : Move) (k : Nat) : Nat :=
  if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then 0 else k+1

theorem next_mono (p : Position) (m : Move) {a b : Nat} (h : a ≤ b) :
    nextClock p m a ≤ nextClock p m b := by unfold nextClock; split <;> omega

inductive Attack (c : Color) : Position → Nat → Prop where
  | mate {p k} (turn : p.turn = c) (mat : Checkmate p) : Attack c p k
  | own {p k} (m : Move) (turn : p.turn ≠ c) (clk : k < 150) (hm : Legal p m)
      (child : Attack c (play p m) (nextClock p m k)) : Attack c p k
  | reply {p k} (turn : p.turn = c) (haveMove : ∃ m, Legal p m) (clk : k < 100)
      (early : ∀ m, Legal p m → nextClock p m k < 100)
      (children : ∀ m, Legal p m → Attack c (play p m) (nextClock p m k)) : Attack c p k

theorem Attack.mono {c p k} (a : Attack c p k) : ∀ j ≤ k, Attack c p j := by
  induction a with
  | mate t mat => exact fun _ _ => .mate t mat
  | own m t lim hm _ ih => exact fun _ le => .own m t (by omega) hm (ih _ (next_mono _ _ le))
  | reply t has lim soon _ ih =>
    exact fun _ le => .reply t has (by omega)
      (fun m hm => lt_of_le_of_lt (next_mono _ _ le) (soon m hm))
      (fun m hm => ih m hm _ (next_mono _ _ le))

theorem Attack.canMate {c p k} (a : Attack c p k) : ¬ Dead p := by
  classical
  unfold Dead
  rw [not_not]
  induction a with
  | mate t mat => exact ⟨_,.refl,mat⟩
  | own m t lim hm _ ih =>
    obtain ⟨q,path,mat⟩ := ih
    exact ⟨q,path.head ⟨m,hm,rfl⟩,mat⟩
  | reply t has lim soon _ ih =>
    obtain ⟨m,hm⟩ := has
    obtain ⟨q,path,mat⟩ := ih m hm
    exact ⟨q,path.head ⟨m,hm,rfl⟩,mat⟩

noncomputable def credit (c : Color) (p : Position) : Nat := by
  classical
  exact Nat.findGreatest (Attack c p) 150

theorem credit_le (c : Color) (p : Position) : credit c p ≤ 150 := by
  classical
  exact Nat.findGreatest_le (P := Attack c p) 150

theorem le_credit {c p k} (a : Attack c p k) (under : k ≤ 150) : k ≤ credit c p := by
  classical
  exact Nat.le_findGreatest under a

theorem at_credit {c p k} (a : Attack c p k) : Attack c p (credit c p) := by
  classical
  exact Nat.findGreatest_spec (P := Attack c p) (m := 0) (by decide : 0 ≤ 150) (a.mono 0 (Nat.zero_le _))

noncomputable def rank (c : Color) (p : Position) := 151 * (budget p).toNat + (150 - credit c p)

theorem descent {c : Color} {p : Position} {m : Move} (hm : Legal p m)
    (under : credit c p < 150) (child : Attack c (play p m) (nextClock p m (credit c p))) :
    rank c (play p m) < rank c p ∧ nextClock p m (credit c p) ≤ credit c (play p m) := by
  have maxNext : nextClock p m (credit c p) ≤ 150 := by unfold nextClock; split <;> omega
  have more := le_credit child maxNext
  refine ⟨?_,more⟩
  have low := budget_nonnegative (play p m)
  have old := budget_nonnegative p
  have resource := budget_le hm
  have bound := credit_le c p
  have nextBound := credit_le c (play p m)
  unfold rank
  unfold nextClock at more
  split at more
  · rename_i reset
    have := reset_strict hm reset
    omega
  · omega

end ChessClockAttack

/-! ### ChessSameMoves -/
/-! The position equivalence used for repetition has identical legal moves.
Ineffective en-passant metadata is erased after the next move in either state. -/
namespace ChessSameMoves
open OMA.S_wp_first_move_advantage_in_chess

private theorem replace_eq {p q : Position} (h : Same p q) :
    {p with enPassant := q.enPassant} = q := by
  obtain ⟨board,turn,short,long,_⟩ := h
  cases p; cases q; congr

private theorem symmetric {p q : Position} (h : Same p q) : Same q p :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.1.symm,fun s => (h.2.2.2.2 s).symm⟩

/-- The rules compute the successor from the board, mover and castling rights.
The old en-passant field affects legality but never the computed successor. -/
theorem play_eq {p q : Position} (h : Same p q) (m : Move) : play p m = play q m := by
  calc play p m = play {p with enPassant := q.enPassant} m := rfl
       _ = play q m := congrArg (fun r => play r m) (replace_eq h)

private theorem legal_forward {p q : Position} (h : Same p q) {m : Move} (hm : Legal p m) :
    Legal q m := by
  have transfer (marker : p.enPassant = some m.dst)
      (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) : q.enPassant = some m.dst :=
    ((h.2.2.2.2 m.dst).mp ⟨marker,m,hm,rfl,pawn⟩).1
  rw [← replace_eq h]
  refine ⟨?_,hm.2⟩
  obtain ⟨pc,src,col,dst,how⟩ := hm.1
  refine ⟨pc,src,col,dst,?_⟩
  by_cases k : pc.kind = .pawn
  · rw [if_pos k] at how ⊢
    obtain ⟨step,promotion⟩ := how
    refine ⟨?_,promotion⟩
    rcases step with straight | double | ⟨diagonal,capture | marker⟩
    · exact .inl straight
    · exact .inr (.inl double)
    · exact .inr (.inr ⟨diagonal,.inl capture⟩)
    · have piece : pc = ⟨p.turn,.pawn⟩ := by cases pc; congr
      exact .inr (.inr ⟨diagonal,.inr (transfer marker (piece ▸ src))⟩)
  · rw [if_neg k] at how ⊢
    exact how

/-- Repetition-equivalent boards have indistinguishable future moves, including
en-passant captures that would expose the mover's king. -/
theorem moves {p q : Position} (h : Same p q) (m : Move) :
    (Legal p m ↔ Legal q m) ∧ play p m = play q m :=
  ⟨⟨legal_forward h,legal_forward (symmetric h)⟩,play_eq h m⟩

end ChessSameMoves

/-! ### ChessClockSame -/
/-! Equivalent positions for the repetition rule support the same
history-independent forcing trees at every clock value. -/
namespace ChessClockSame
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack

private theorem flip {p q : Position} (h : Same p q) : Same q p :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.1.symm,fun s => (h.2.2.2.2 s).symm⟩

private theorem available {p q : Position} (h : Same p q) :
    (∃ m, Legal p m) ↔ ∃ m, Legal q m :=
  exists_congr (fun m => (ChessSameMoves.moves h m).1)

theorem checkmate_iff {p q : Position} (h : Same p q) : Checkmate p ↔ Checkmate q := by
  unfold Checkmate
  rw [h.1,h.2.1,available h]

theorem stalemate_iff {p q : Position} (h : Same p q) : Stalemate p ↔ Stalemate q := by
  unfold Stalemate
  rw [h.1,h.2.1,available h]

theorem clock_eq {p q : Position} (h : Same p q) (m : Move) (k : Nat) :
    nextClock p m k = nextClock q m k := by simp only [nextClock,h.1,h.2.1]

private theorem forward {p q : Position} (h : Same p q) {c : Color} {k : Nat}
    (a : Attack c p k) : Attack c q k := by
  cases a with
  | mate turn mat => exact .mate (h.2.1.symm.trans turn) ((checkmate_iff h).mp mat)
  | own m turn clk legal sub =>
    refine .own m (fun t => turn (h.2.1.trans t)) clk ((ChessSameMoves.moves h m).1.mp legal) ?_
    rwa [← ChessSameMoves.play_eq h m, ← clock_eq h]
  | reply turn has clk early all =>
    refine .reply (h.2.1.symm.trans turn) ((available h).mp has) clk ?_ ?_
    · intro m leg
      rw [← clock_eq h]
      exact early m ((ChessSameMoves.moves h m).1.mpr leg)
    · intro m leg
      rw [← ChessSameMoves.play_eq h m, ← clock_eq h]
      exact all m ((ChessSameMoves.moves h m).1.mpr leg)

theorem attack_iff {p q : Position} {c : Color} {k : Nat} (h : Same p q) :
    Attack c p k ↔ Attack c q k := ⟨forward h,forward (flip h)⟩

theorem credit_eq {p q : Position} {c : Color} (h : Same p q) : credit c p = credit c q := by
  classical
  have pred : Attack c p = Attack c q := funext (fun _ => propext (attack_iff h))
  unfold credit
  rw [pred]

theorem rank_eq {p q : Position} {c : Color} (h : Same p q) : rank c p = rank c q := by
  have header : {p with enPassant := q.enPassant} = q := by
    obtain ⟨board,turn,short,long,_⟩ := h
    cases p; cases q; congr
  have budget : ChessFiniteHorizon.budget p = ChessFiniteHorizon.budget q := by
    calc ChessFiniteHorizon.budget p = ChessFiniteHorizon.budget {p with enPassant := q.enPassant} := rfl
         _ = _ := congrArg ChessFiniteHorizon.budget header
  rw [rank,rank,budget,credit_eq h]

end ChessClockSame

/-! ### ChessClockDefense -/
/-! If the history-free clock game has no forced mating attack, the defender
has a non-loss strategy in the full game, including its actual repetition history.
Terminal mate precedes every automatic or optional draw. -/
namespace ChessClockDefense
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessClockAttack

private theorem draw_ok (c : Color) : nonloss c .draw := by
  cases c <;> simp [nonloss,winOf,Color.other]

private theorem can_move {g : Game} (live : ∀ o, ¬ Ended g o) : ∃ m, Legal g.pos m := by
  by_contra absent
  by_cases ck : InCheck g.pos.board g.pos.turn
  · exact live _ (Or.inl ⟨⟨ck,absent⟩,rfl⟩)
  · have nm : ¬ Checkmate g.pos := fun h => ck h.1
    exact live .draw (Or.inr ⟨nm,rfl,Or.inl ⟨ck,absent⟩⟩)

private theorem before_automatic {g : Game} (live : ∀ o, ¬ Ended g o) : g.clock < 150 := by
  have nm : ¬ Checkmate g.pos := fun h => live _ (Or.inl ⟨h,rfl⟩)
  exact Nat.lt_of_not_ge (fun late => live .draw
    (Or.inr ⟨nm,rfl,Or.inr (Or.inr (Or.inr late))⟩))

/-- The nonexistence of a clock-only attack suffices for FIDE non-loss,
independently of the earlier-position list. -/
theorem safe_of_not_attack (c : Color) (g : Game) (no : ¬ Attack c g.pos g.clock) :
    Guarantees c (nonloss c) g := by
  induction g using (measure ChessFiniteHorizon.horizon).wf.induction with
  | h g ih =>
    by_cases terminal : ∃ o, Ended g o
    · obtain ⟨o,he⟩ := terminal
      apply Guarantees.ended he
      rcases he with ⟨mate,rfl⟩ | ⟨_,rfl,_⟩
      · have turn : g.pos.turn ≠ c := fun ht => no (.mate ht mate)
        cases ht : g.pos.turn <;> cases c <;> simp_all [nonloss,winOf,Color.other]
      · exact draw_ok c
    · have live : ∀ o, ¬ Ended g o := fun o he => terminal ⟨o,he⟩
      by_cases turn : g.pos.turn = c
      · by_cases claim : CanClaimDraw g
        · exact .claim live turn claim (draw_ok c)
        · have clock : g.clock < 100 := Nat.lt_of_not_ge (fun hc => claim (Or.inr (Or.inl hc)))
          have early (m : Move) (hm : Legal g.pos m) : nextClock g.pos m g.clock < 100 :=
            Nat.lt_of_not_ge (fun hc => claim (Or.inr (Or.inr ⟨m,hm,Or.inr hc⟩)))
          have choice : ∃ m, Legal g.pos m ∧ ¬ Attack c (g.next m).pos (g.next m).clock := by
            by_contra all
            apply no (.reply turn (can_move live) clock early ?_)
            intro m hm
            exact Classical.byContradiction (fun absent => all ⟨m,hm,absent⟩)
          obtain ⟨m,hm,child⟩ := choice
          exact .move m live turn hm
            (ih _ (ChessFiniteHorizon.horizon_decreases live hm) child)
      · apply Guarantees.reply live turn (fun _ => draw_ok c)
        intro m hm
        apply ih _ (ChessFiniteHorizon.horizon_decreases live hm)
        exact fun child => no (.own m turn (before_automatic live) hm child)

/-- Two completed plays of the same official game cannot have distinct outcomes. -/
private theorem ended_unique {g : Game} {o p : Outcome} (a : Ended g o) (b : Ended g p) : o = p := by
  rcases a with ⟨hm,rfl⟩ | ⟨hn,rfl,_⟩
  · rcases b with ⟨_,rfl⟩ | ⟨hn,_,_⟩
    · rfl
    · exact (hn hm).elim
  · rcases b with ⟨hm,_⟩ | ⟨_,rfl,_⟩
    · exact (hn hm).elim
    · rfl

private theorem at_end {c : Color} {P : Outcome → Prop} {g : Game} {o : Outcome}
    (h : Guarantees c P g) (ho : Ended g o) : P o := by
  cases h with
  | ended he good => exact ended_unique he ho ▸ good
  | claim live _ _ _ => exact (live o ho).elim
  | move _ live _ _ _ => exact (live o ho).elim
  | reply live _ _ _ => exact (live o ho).elim

/-- Playing independently specified strategies against each other gives an outcome
satisfying both predicates, including the case where a player claims a draw. -/
theorem compatible {c : Color} {P Q : Outcome → Prop} {g : Game} :
    Guarantees c P g → Guarantees c.other Q g → ∃ o, P o ∧ Q o := by
  intro h
  induction h with
  | ended he good =>
    intro opponent
    exact ⟨_,good,at_end opponent he⟩
  | claim live turn claim good =>
    intro opponent
    cases opponent with
    | ended he _ => exact (live _ he).elim
    | claim _ ht _ _ => cases c <;> simp_all [Color.other]
    | move _ _ ht _ _ => cases c <;> simp_all [Color.other]
    | reply _ _ claim_ok _ => exact ⟨.draw,good,claim_ok claim⟩
  | move m live turn hm _ ih =>
    intro opponent
    cases opponent with
    | ended he _ => exact (live _ he).elim
    | claim _ ht _ _ => cases c <;> simp_all [Color.other]
    | move _ _ ht _ _ => cases c <;> simp_all [Color.other]
    | reply _ _ _ replies => exact ih (replies m hm)
  | @reply g live turn claim_ok _ ih =>
    intro opponent
    cases opponent with
    | ended he _ => exact (live _ he).elim
    | claim _ _ claim good => exact ⟨.draw,claim_ok claim,good⟩
    | move m _ _ hm child => exact ih m hm child
    | reply _ ht _ _ => cases who : g.pos.turn <;> cases c <;> simp_all [Color.other]

theorem loss_incompatible {c : Color} {g : Game}
    (loss : Guarantees c.other (fun o => o = winOf c.other) g) :
    ¬ Guarantees c (nonloss c) g := by
  intro safe
  obtain ⟨_,different,same⟩ := compatible safe loss
  exact different same

theorem attack_of_forced_loss {c : Color} {g : Game}
    (loss : Guarantees c.other (fun o => o = winOf c.other) g) : Attack c g.pos g.clock := by
  by_contra absent
  exact loss_incompatible loss (safe_of_not_attack c g absent)

end ChessClockDefense

/-! ### ChessClockRepetition -/
/-! A repetition-free forced attack can be played under the complete game rules.
Choose an attacking move for the largest quiet clock still admitting a forced
mate. A quiet continuation raises this clock credit. A pawn move or capture
strictly decreases the positional resource. The resulting rank separates all
later positions from the actual earlier positions, including a draw claim
announced by naming a legal move. -/
namespace ChessClockRepetition
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessReachableHistory

def Separated (c : Color) (g : Game) := ∀ p ∈ g.earlier, rank c g.pos < rank c p

theorem Separated.extend {c : Color} {g : Game} (s : Separated c g) {m : Move}
    (lt : rank c (play g.pos m) < rank c g.pos) : Separated c (g.next m) := by
  intro p h
  rcases List.mem_cons.mp h with rfl | mem
  · exact lt
  · exact lt.trans (s _ mem)

theorem Separated.no_repeat {c : Color} {g : Game} (s : Separated c g) {n : Nat}
    (two : 1 < n) : ¬ Repeated n g := by
  classical
  have empty : visits g.pos g.earlier = 0 := by
    unfold visits
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    have ne : ¬Same g.pos q := by
      intro eq
      exact (Nat.ne_of_lt (s q hq)) (ChessClockSame.rank_eq (c := c) eq)
    simp [ne]
  rw [repeated_count,visits_cons,empty]
  split <;> omega

private theorem live {c : Color} {g : Game} (sep : Separated c g) (nondead : ¬ Dead g.pos)
    (has : ∃ m,Legal g.pos m) (early : g.clock < 150) : ∀ o, ¬ Ended g o := by
  rintro o (⟨mate,_⟩ | ⟨_,_,st|d|five|limit⟩)
  · exact mate.2 has
  · exact st.2 has
  · exact nondead d
  · exact sep.no_repeat (by decide) five
  · omega

/-- On histories compatible with the decreasing positional rank, the opponent
of the defender can force a genuine win, with all FIDE draw rules in force. -/
theorem wins (c : Color) (g : Game) (a : Attack c g.pos g.clock)
    (fits : g.clock ≤ credit c g.pos) (past : Separated c g) :
    Guarantees c.other (fun o => o = winOf c.other) g := by
  generalize he : rank c g.pos = r
  induction r using Nat.strong_induction_on generalizing g with
  | h r ih =>
    have step {m : Move} (hm : Legal g.pos m) (under : credit c g.pos < 150)
        (ch : Attack c (play g.pos m) (nextClock g.pos m (credit c g.pos))) :
        Guarantees c.other (fun o => o = winOf c.other) (g.next m) ∧ ¬ Repeated 3 (g.next m) := by
      obtain ⟨lower,nextLimit⟩ := descent hm under ch
      have sep := past.extend (m := m) lower
      have le := next_mono g.pos m fits
      have win := ih (rank c (play g.pos m)) (he ▸ lower) (g.next m)
        (ch.mono _ le) (le.trans nextLimit) sep rfl
      exact ⟨win,sep.no_repeat (by decide)⟩
    cases at_credit a with
    | mate t mate =>
      exact .ended (.inl ⟨mate,by rw [t]⟩) rfl
    | own m turn clk hm child =>
      have t : g.pos.turn = c.other := by cases h : g.pos.turn <;> cases c <;> simp_all [Color.other]
      exact .move m (live past a.canMate ⟨m,hm⟩ (by omega)) t hm (step hm clk child).1
    | reply t has clk early children =>
      have t' : g.pos.turn ≠ c.other := by rw [t]; cases c <;> decide
      have cont (m : Move) (hm : Legal g.pos m) := step hm (by omega) (children m hm)
      apply Guarantees.reply (live past a.canMate has (by omega)) t' _ (fun m hm => (cont m hm).1)
      rintro (repNow | clock | ⟨m,hm,rep|limit⟩)
      · exact (past.no_repeat (by decide) repNow).elim
      · omega
      · exact ((cont m hm).2 rep).elim
      · have nc := lt_of_le_of_lt (next_mono g.pos m fits) (early m hm)
        change 100 ≤ nextClock g.pos m g.clock at limit
        omega

theorem fresh_win (c : Color) (p : Position) (a : Attack c p 0) :
    Guarantees c.other (fun o => o = winOf c.other) (⟨p,0,[]⟩ : Game) :=
  wins c _ a (Nat.zero_le _) (by intro q mem; cases mem)

end ChessClockRepetition

/-! ### ChessClockRoot -/
/-! Exact elimination of position repetitions for the outcome of a fresh
position. Both the defender and a mating opponent retain their complete draw
rights in the official guarantee on the left. -/
namespace ChessClockRoot
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessClockAttack

theorem fresh (c : Color) (p : Position) (k : Nat) :
    Guarantees c (nonloss c) (⟨p,k,[]⟩ : Game) ↔ ¬ Attack c p k := by
  constructor
  · intro safe attack
    apply ChessClockDefense.loss_incompatible (g := (⟨p,k,[]⟩ : Game)) _ safe
    by_cases small : k ≤ 150
    · exact ChessClockRepetition.wins c _ attack (le_credit attack small) (by intro q mem; cases mem)
    · cases attack with
      | mate t mate => exact .ended (.inl ⟨mate,by change winOf c.other = winOf p.turn.other; rw [t]⟩) rfl
      | own _ _ limit _ _ => omega
      | reply _ _ limit _ _ => omega
  · exact ChessClockDefense.safe_of_not_attack c (⟨p,k,[]⟩ : Game)

end ChessClockRoot

/-! ### ChessSingleVisits -/
namespace ChessRestart
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch
abbrev Safe (c : Color) (g : Game) := Guarantees c (nonloss c) g
end ChessRestart
namespace ChessSingleVisits
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessReachableHistory ChessExecutable

/-- Only legal future positions at ranks still available to the decreasing mating strategy matter. -/
def Sparse (c : Color) (g : Game) := ∀ p, Reach g.pos p → rank c p ≤ rank c g.pos → visits p g.earlier ≤ 1

theorem Sparse.extend {c : Color} {g : Game} (s : Sparse c g) {m : Move} (hm : Legal g.pos m)
    (lt : rank c (play g.pos m) < rank c g.pos) : Sparse c (g.next m) := by
  intro p reach low
  have bound : rank c p < rank c g.pos := lt_of_le_of_lt low lt
  have different : ¬ Same p g.pos := fun e => (Nat.ne_of_lt bound) (ChessClockSame.rank_eq (c := c) e)
  change visits p (g.pos::g.earlier) ≤ 1
  rw [visits_cons,if_neg different,zero_add]
  exact s p (reach.head ⟨m,hm,rfl⟩) bound.le

theorem Sparse.no_repeat {c : Color} {g : Game} (s : Sparse c g) {n : Nat}
    (three : 2 < n) : ¬ Repeated n g := by
  have once := s g.pos .refl (Nat.le_refl _)
  rw [repeated_count,visits_cons]
  split <;> omega
private theorem live {c : Color} {g : Game} (sep : Sparse c g) (nondead : ¬ Dead g.pos)
    (has : ∃ m,Legal g.pos m) (early : g.clock < 150) : ∀ o, ¬ Ended g o := by
  rintro o (⟨mate,_⟩ | ⟨_,_,st|d|five|limit⟩)
  · exact mate.2 has
  · exact st.2 has
  · exact nondead d
  · exact sep.no_repeat (by decide) five
  · omega

/-- If the relevant earlier positions have each occurred at most once, the opponent
of the defender can force a genuine win, with all FIDE draw rules in force. -/
theorem wins (c : Color) (g : Game) (a : Attack c g.pos g.clock)
    (fits : g.clock ≤ credit c g.pos) (past : Sparse c g) :
    Guarantees c.other (fun o => o = winOf c.other) g := by
  generalize he : rank c g.pos = r
  induction r using Nat.strong_induction_on generalizing g with
  | h r ih =>
    have step {m : Move} (hm : Legal g.pos m) (under : credit c g.pos < 150)
        (ch : Attack c (play g.pos m) (nextClock g.pos m (credit c g.pos))) :
        Guarantees c.other (fun o => o = winOf c.other) (g.next m) ∧ ¬ Repeated 3 (g.next m) := by
      obtain ⟨lower,nextLimit⟩ := descent hm under ch
      have sep := past.extend hm lower
      have le := next_mono g.pos m fits
      have win := ih (rank c (play g.pos m)) (he ▸ lower) (g.next m)
        (ch.mono _ le) (le.trans nextLimit) sep rfl
      exact ⟨win,sep.no_repeat (by decide)⟩
    cases at_credit a with
    | mate t mate =>
      exact .ended (.inl ⟨mate,by rw [t]⟩) rfl
    | own m turn clk hm child =>
      have t : g.pos.turn = c.other := by cases h : g.pos.turn <;> cases c <;> simp_all [Color.other]
      exact .move m (live past a.canMate ⟨m,hm⟩ (by omega)) t hm (step hm clk child).1
    | reply t has clk early children =>
      have t' : g.pos.turn ≠ c.other := by rw [t]; cases c <;> decide
      have cont (m : Move) (hm : Legal g.pos m) := step hm (by omega) (children m hm)
      apply Guarantees.reply (live past a.canMate has (by omega)) t' _ (fun m hm => (cont m hm).1)
      rintro (repNow | clock | ⟨m,hm,rep|limit⟩)
      · exact (past.no_repeat (by decide) repNow).elim
      · omega
      · exact ((cont m hm).2 rep).elim
      · have nc := lt_of_le_of_lt (next_mono g.pos m fits) (early m hm)
        change 100 ≤ nextClock g.pos m g.clock at limit
        omega

private def tag (p : Position) := (squares.map p.board, p.turn)

private theorem tag_eq {p q : Position} (h : Same p q) : tag p = tag q := by
  simp [tag,h.1,h.2.1]

private theorem visits_le_one {xs : List Position} (distinct : (xs.map tag).Nodup) (p : Position) :
    visits p xs ≤ 1 := by
  classical
  unfold visits
  let ys := xs.filter (fun q => @decide (Same p q) (Classical.propDecidable _))
  have sub : ys.Sublist xs := List.filter_sublist
  have nodup : (ys.map tag).Nodup := distinct.sublist (sub.map tag)
  have same : ∀ q ∈ ys, tag q = tag p := fun q h => (tag_eq (@of_decide_eq_true (Same p q) (Classical.propDecidable _) (List.mem_filter.mp h).2)).symm
  change ys.length ≤ 1
  cases e : ys with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b rest =>
      have ab : tag a = tag b := (same a (by simp [e])).trans (same b (by simp [e])).symm
      rw [e] at nodup
      simp [ab] at nodup


/-- Exact nonloss at the original quiet clock, including announced repetition claims. -/
theorem outcome (c : Color) (g : Game) (s : Sparse c g) :
    ChessRestart.Safe c g ↔ ¬ Attack c g.pos g.clock := by
  constructor
  · intro safe attack
    apply ChessClockDefense.loss_incompatible _ safe
    by_cases small : g.clock ≤ 150
    · exact wins c g attack (le_credit attack small) s
    · cases attack with
      | mate t mate => exact .ended (.inl ⟨mate,by rw [t]⟩) rfl
      | own _ _ limit _ _ => omega
      | reply _ _ limit _ _ => omega
  · exact ChessClockDefense.safe_of_not_attack c g

theorem forget (c : Color) (g : Game) (s : Sparse c g) :
    ChessRestart.Safe c g ↔ ChessRestart.Safe c ⟨g.pos,g.clock,[]⟩ :=
  (outcome c g s).trans (ChessClockRoot.fresh c g.pos g.clock).symm

def distinctEarlier (g : Game) := (g.earlier.map tag).Nodup
instance (g : Game) : Decidable (distinctEarlier g) := by unfold distinctEarlier; infer_instance

theorem of_distinct (c : Color) {g : Game} (h : distinctEarlier g) : Sparse c g :=
  fun p _ _ => visits_le_one h p

theorem at_same_clock {g h : Game} (c : Color) (a : distinctEarlier g) (b : distinctEarlier h)
    (same : Same g.pos h.pos) (clk : g.clock = h.clock) :
    ChessRestart.Safe c g ↔ ChessRestart.Safe c h := by
  rw [outcome c g (of_distinct c a),outcome c h (of_distinct c b),clk]
  exact not_congr (ChessClockSame.attack_iff same)

end ChessSingleVisits

/-! ### ChessSparseCandidates -/
/-! Compact enumeration of opponent replies for endgame certificates. Movement
geometry bounds the possible destinations of kings and pawns before king safety
is considered. A listed reply needs no legality test for universal coverage. -/
namespace ChessSparseCandidates
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions
set_option maxRecDepth 8192

private def offset (s : Square) (d : Fin 8 × Fin 8) : Square := (s.1 + d.1,s.2 + d.2)

private def kingSteps : List Square := [(7,7),(7,0),(7,1),(0,7),(0,1),(1,7),(1,0),(1,1)]
private def pawnSteps (c : Color) : List Square :=
  match c with
  | .white => [(0,1),(0,2),(1,1),(7,1)]
  | .black => [(0,7),(0,6),(1,7),(7,7)]

private def pawnGeom (c : Color) (s t : Square) : Prop :=
  (fileOf t = fileOf s ∧ (rankOf t = rankOf s + forward c ∨ rankOf t = rankOf s + 2 * forward c)) ∨
    PawnDiagonal c s t

private instance (c : Color) (s t : Square) : Decidable (pawnGeom c s t) := by
  unfold pawnGeom PawnDiagonal
  infer_instance

private instance (s t : Square) : Decidable (KingStep s t) := by unfold KingStep; infer_instance

set_option maxHeartbeats 3200000 in
private theorem king_members : ∀ s t : Square, KingStep s t → t ∈ kingSteps.map (offset s) := by decide

set_option maxHeartbeats 3200000 in
private theorem pawn_members : ∀ (c : Color) (s t : Square), pawnGeom c s t →
    t ∈ (pawnSteps c).map (offset s) := by
  intro c
  cases c <;> decide

private theorem squares_mem : ∀ s : Square, s ∈ squares := by decide

private def destinations (p : Position) (pc : Piece) (s : Square) : List Square :=
  match pc.kind with
  | .pawn => (pawnSteps p.turn).map (offset s)
  | .king => kingSteps.map (offset s) ++
      (if p.castleShort p.turn then [(6,homeRank p.turn)] else []) ++
      (if p.castleLong p.turn then [(2,homeRank p.turn)] else [])
  | _ => squares

private theorem destination_mem {p : Position} {m : Move} {pc : Piece}
    (hs : p.board m.src = some pc) (h : Legal p m) : m.dst ∈ destinations p pc m.src := by
  obtain ⟨q,hq,_,_,how⟩ := h.1
  cases hs.symm.trans hq
  cases k : pc.kind with
  | pawn =>
    rw [if_pos k] at how
    have geom : pawnGeom p.turn m.src m.dst := by
      rcases how.1 with h | h | h
      · exact .inl ⟨h.1,.inl h.2.1⟩
      · exact .inl ⟨h.1,.inr h.2.2.1⟩
      · exact .inr h.1
    simpa [destinations,k] using pawn_members _ _ _ geom
  | king =>
    rw [if_neg (by simp [k])] at how
    simp only [destinations,k,List.mem_append]
    rcases how.2 with normal | ⟨_,sh|lo⟩
    · exact .inl (.inl (king_members _ _ (by simpa [Reaches,k] using normal)))
    · exact .inl (.inr (by simp [sh.2.2.1,sh.2.1]))
    · exact .inr (by simp [lo.2.2.1,lo.2.1])
  | _ => simpa [destinations,k] using squares_mem m.dst

private def promotions (p : Position) (pc : Piece) (t : Square) : List (Option Kind) :=
  if pc.kind = .pawn ∧ t.2 = lastRank p.turn then
    [some .queen, some .rook, some .bishop, some .knight] else [none]

private theorem promotion_mem {p : Position} {m : Move} {pc : Piece}
    (hs : p.board m.src = some pc) (h : Legal p m) : m.promotion ∈ promotions p pc m.dst := by
  obtain ⟨q,hq,_,_,how⟩ := h.1
  cases hs.symm.trans hq
  by_cases k : pc.kind = .pawn
  · rw [if_pos k] at how
    by_cases last : m.dst.2 = lastRank p.turn
    · have hp := how.2
      rw [if_pos last] at hp
      simpa [promotions,k,last] using hp
    · have hp := how.2
      rw [if_neg last] at hp
      simpa [promotions,k,last] using hp
  · rw [if_neg k] at how
    simp [promotions,k,how.1]

def candidates (p : Position) : List Move := squares.flatMap fun s =>
  match p.board s with
  | none => []
  | some pc => if pc.color = p.turn then (destinations p pc s).flatMap fun t =>
      (promotions p pc t).map fun pr => ⟨s,t,pr⟩
    else []

theorem covers {p : Position} {m : Move} (hm : Legal p m) : m ∈ candidates p := by
  obtain ⟨pc,hs,t,_,_⟩ := hm.1
  apply List.mem_flatMap.mpr
  refine ⟨m.src,squares_mem _,?_⟩
  simp only [hs,t,if_true]
  apply List.mem_flatMap.mpr
  exact ⟨m.dst,destination_mem hs hm,List.mem_map.mpr ⟨m.promotion,promotion_mem hs hm,rfl⟩⟩

def allLegal (p : Position) (test : Move → Bool) : Bool :=
  (candidates p).all fun m => test m || !decide (Legal p m)

theorem allLegal_spec (p : Position) (test : Move → Bool) :
    allLegal p test = true ↔ ∀ m, Legal p m → test m = true := by
  simp only [allLegal,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · intro all m hm
    exact (all m (covers hm)).resolve_right (not_not.mpr hm)
  · intro all m _
    by_cases hm : Legal p m
    · exact .inl (all m hm)
    · exact .inr hm

end ChessSparseCandidates

/-! ### ChessOutcomeDuality -/
namespace ChessOutcomeDuality
open OMA.S_wp_first_move_advantage_in_chess ChessFiniteHorizon ChessBoundedSearch

private theorem different (c : Color) : c ≠ c.other := by cases c <;> decide
private theorem opposite {c d : Color} (h : d ≠ c) : d = c.other := by
  cases c <;> cases d <;> simp_all [Color.other]

private theorem unique_end {g : Game} {a b : Outcome} (left : Ended g a) (right : Ended g b) : a = b := by
  rcases left with ⟨mate,rfl⟩ | ⟨no,rfl,_⟩ <;> rcases right with ⟨mate',rfl⟩ | ⟨no',rfl,_⟩ <;> simp_all

private theorem at_end {g : Game} {o : Outcome} (ended : Ended g o) (c : Color) (P : Outcome → Prop) :
    Guarantees c P g ↔ P o := by
  constructor
  · intro h
    cases h with
    | ended finish goal => exact unique_end finish ended ▸ goal
    | claim live _ _ _ => exact (live _ ended).elim
    | move _ live _ _ _ => exact (live _ ended).elim
    | reply live _ _ _ => exact (live _ ended).elim
  · exact .ended ended

/-- Duality for any terminal objective, with claimable and automatic draws kept distinct. -/
theorem dual (c : Color) (P : Outcome → Prop) (g : Game) :
    Guarantees c.other (fun o => ¬ P o) g ↔ ¬ Guarantees c P g := by
  classical
  by_cases done : ∃ o, Ended g o
  · obtain ⟨o,fin⟩ := done
    rw [at_end fin,at_end fin]
  have live : ∀ o, ¬ Ended g o := fun o ho => done ⟨o,ho⟩
  have recurse (m : Move) (l : Legal g.pos m) :
      Guarantees c.other (fun o => ¬ P o) (g.next m) ↔ ¬ Guarantees c P (g.next m) :=
    dual c P (g.next m)
  by_cases turn : g.pos.turn = c
  · have opponent : g.pos.turn ≠ c.other := turn ▸ different c
    have left : Guarantees c P g ↔ (CanClaimDraw g ∧ P .draw) ∨ ∃ m, Legal g.pos m ∧ Guarantees c P (g.next m) := by
      constructor
      · intro h
        cases h with
        | ended fin _ => exact (live _ fin).elim
        | claim _ _ ok goal => exact Or.inl ⟨ok,goal⟩
        | move m _ _ ok child => exact Or.inr ⟨m,ok,child⟩
        | reply _ ne _ _ => exact (ne turn).elim
      · rintro (⟨claim,d⟩ | ⟨m,l,h⟩)
        · exact .claim live turn claim d
        · exact .move m live turn l h
    rw [left]
    constructor
    · intro other
      cases other with
      | ended fin _ => exact (live _ fin).elim
      | claim _ t _ _ => exact (opponent t).elim
      | move _ _ t _ _ => exact (opponent t).elim
      | reply _ _ claim children =>
        rintro (⟨ok,d⟩ | ⟨m,l,child⟩)
        · exact claim ok d
        · exact (recurse m l).mp (children m l) child
    · intro no
      exact .reply live opponent (fun ok d => no (.inl ⟨ok,d⟩))
        (fun m l => (recurse m l).mpr (fun child => no (.inr ⟨m,l,child⟩)))
  · have otherTurn := opposite turn
    have left : Guarantees c P g ↔ (CanClaimDraw g → P .draw) ∧ ∀ m, Legal g.pos m → Guarantees c P (g.next m) := by
      constructor
      · intro h
        cases h with
        | ended fin _ => exact (live _ fin).elim
        | claim _ t _ _ => exact (turn t).elim
        | move _ _ t _ _ => exact (turn t).elim
        | reply _ _ d children => exact ⟨d,children⟩
      · exact fun h => .reply live turn h.1 h.2
    rw [left]
    constructor
    · intro other h
      cases other with
      | ended fin _ => exact (live _ fin).elim
      | claim _ _ ok fail => exact fail (h.1 ok)
      | move m _ _ l child => exact (recurse m l).mp child (h.2 m l)
      | reply _ ne _ _ => exact (ne otherTurn).elim
    · intro no
      by_cases captureDraw : CanClaimDraw g → P .draw
      · have someMove : ∃ m, Legal g.pos m ∧ ¬ Guarantees c P (g.next m) := by
          by_contra! all
          exact no ⟨captureDraw,all⟩
        obtain ⟨m,l,bad⟩ := someMove
        exact .move m live otherTurn l ((recurse m l).mpr bad)
      · push Not at captureDraw
        exact .claim live otherTurn captureDraw.1 captureDraw.2
termination_by horizon g
decreasing_by exact horizon_decreases live l

theorem win_iff {c : Color} {g : Game} :
    Guarantees c.other (fun o => o = winOf c.other) g ↔ ¬ Guarantees c (nonloss c) g := by
  simpa only [nonloss,not_not] using dual c (nonloss c) g

/-- A failed finite safety check certifies a win with no time horizon on the gameplay. -/
theorem win_of_failed {c : Color} {g : Game} {n : Nat} (fail : ¬ Held c n g) :
    Guarantees c.other (fun o => o = winOf c.other) g :=
  win_iff.mpr (fun safe => fail (necessary c n safe))

end ChessOutcomeDuality

/-! ### Corner -/
namespace ChessCastleOrder
open OMA.S_wp_first_move_advantage_in_chess
set_option maxHeartbeats 1000000

def Corner (r : Square) : Prop :=
  (r.1 = 0 ∨ r.1 = 7) ∧ (r.2 = 0 ∨ r.2 = 7)

private theorem edge {a r c : Fin 8} {d k n : ℤ}
    (e : r = 0 ∨ r = 7) (D : d.natAbs ≤ 1) (K : 0 < k) (N : k < n)
    (u : (r.val : ℤ) = a.val + k*d) (v : (c.val : ℤ) = a.val + n*d) : a = r := by
  have H : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases H with rfl | rfl | rfl <;> simp only [Int.mul_neg, mul_one, mul_zero] at u v <;> omega

theorem corner_endpoint {a r c : Square} (e : Corner r) (between : Between a r c) : a = r := by
  obtain ⟨_,_,_,_,dx,dy,k,n,x,y,s,t⟩ := between
  exact Prod.ext (edge (c := c.1) e.1 dx k n x s) (edge (c := c.2) e.2 dy k n y t)

private theorem clear_before {b : Board} {r t a c : Square} {pc : Piece}
    (e : Corner r) (ar : a ≠ r)
    (h : Clear (Function.update (Function.update b r none) t (some pc)) a c) :
    Clear b a c := by
  intro u hu
  have ur : u ≠ r := fun eq => ar (corner_endpoint e (eq ▸ hu))
  have v := h u hu
  by_cases ut : u = t
  · simp [ut] at v
  · simpa only [Function.update_of_ne ut, Function.update_of_ne ur] using v

private theorem rook_safe {b : Board} {r t : Square} {col : Color}
    (e : Corner r) (safe : ¬ InCheck b col) :
    ¬ InCheck (Function.update (Function.update b r none) t (some ⟨col,.rook⟩)) col := by
  rintro ⟨c,k,a,pc,v,co,reach⟩
  have ct : c ≠ t := by rintro rfl; simp at k
  have cr : c ≠ r := by rintro rfl; simp [ct] at k
  have at' : a ≠ t := by
    rintro rfl
    simp at v
    subst pc
    cases col <;> cases co
  have ar : a ≠ r := by rintro rfl; simp [at'] at v
  simp only [Function.update_of_ne ct, Function.update_of_ne cr] at k
  simp only [Function.update_of_ne at',Function.update_of_ne ar] at v
  apply safe
  refine ⟨c,k,a,pc,v,co,?_⟩
  cases h : pc.kind <;> simp only [Reaches,h] at reach ⊢
  all_goals first | exact reach | exact ⟨reach.1,clear_before e ar reach.2⟩

private theorem rook_option {p : Position} {r t : Square}
    (rook : p.board r = some ⟨p.turn,.rook⟩) (vacant : p.board t = none)
    (e : Corner r) (line : RookLine r t) (gap : Clear p.board r t)
    (safe : ¬ InCheck p.board p.turn) : ∃ z, Legal p z := by
  refine ⟨⟨r,t,none⟩,⟨⟨p.turn,.rook⟩,rook,rfl,?_,?_⟩,?_⟩
  · simp [vacant]
  · exact ⟨rfl,.inl ⟨line,gap⟩⟩
  · simpa [play,rook] using rook_safe (t := t) e safe

private theorem gap_short (p : Position) :
    Clear p.board (7,homeRank p.turn) (6,homeRank p.turn) := by
  rintro s ⟨dx,dy,k,n,X,Y,K,N,U,V,R,S⟩
  have h : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
  rcases h with rfl | rfl | rfl <;> norm_num [fileOf] at R <;> omega

private theorem gap_long (p : Position) :
    Clear p.board (0,homeRank p.turn) (1,homeRank p.turn) := by
  rintro s ⟨dx,dy,k,n,X,Y,K,N,U,V,R,S⟩
  have h : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
  rcases h with rfl | rfl | rfl <;> norm_num [fileOf] at R <;> omega

/-- At a safe king a castle on another copy of the same board gives an
    ordinary rook move here, independently of our own rights. -/
theorem castle_fallback {p q : Position} {m : Move}
    (b : p.board = q.board) (t : p.turn = q.turn)
    (safe : ¬ InCheck p.board p.turn) (castle : CastleShort q m ∨ CastleLong q m) :
    ∃ z, Legal p z := by
  rcases castle with h | h
  · obtain ⟨_,_,_,_,r,_,v,_⟩ := h
    rw [← b,← t] at r v
    exact rook_option r v (by cases p.turn <;> unfold Corner <;> decide)
      ⟨by simp, .inr rfl⟩ (gap_short p) safe
  · obtain ⟨_,_,_,_,r,v,_⟩ := h
    rw [← b,← t] at r v
    exact rook_option r v (by cases p.turn <;> unfold Corner <;> decide)
      ⟨by simp, .inr rfl⟩ (gap_long p) safe

#print axioms castle_fallback
end ChessCastleOrder

/-! ### CastleOrder -/
/-! Full-game monotonicity in the castling flags, not a search cutoff. -/
namespace ChessCastleOrder
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessRestart
open ChessSingleVisits
set_option maxHeartbeats 1500000

structure Frame (p q : Position) : Prop where
  board : p.board = q.board
  turn : p.turn = q.turn
  ep : p.enPassant = q.enPassant

def Includes (p q : Position) (c : Color) : Prop :=
  (p.castleShort c = true → q.castleShort c = true) ∧
  (p.castleLong c = true → q.castleLong c = true)

/-- q is at least as favourable to d as p in both sets of castling flags. -/
structure Better (d : Color) (p q : Position) : Prop extends Frame p q where
  own : Includes p q d
  other : Includes q p d.other

variable {p q : Position} {d : Color}

theorem Frame.symm (a : Frame p q) : Frame q p :=
  ⟨a.board.symm,a.turn.symm,a.ep.symm⟩

theorem Frame.next (a : Frame p q) (m : Move) : Frame (play p m) (play q m) := by
  constructor <;> simp only [play,a.board,a.turn]

theorem Frame.clocks (a : Frame p q) (m : Move) (k : Nat) :
    nextClock p m k = nextClock q m k := by simp only [nextClock,a.board,a.turn]

theorem Includes.next {c : Color} (i : Includes p q c) (m : Move) :
    Includes (play p m) (play q m) c := by
  unfold Includes at *
  simp only [play,Bool.and_eq_true]
  exact ⟨fun h => ⟨i.1 h.1,h.2⟩,fun h => ⟨i.2 h.1,h.2⟩⟩

theorem Better.next (a : Better d p q) (m : Move) : Better d (play p m) (play q m) :=
  ⟨a.toFrame.next m,a.own.next m,a.other.next m⟩

private theorem lift_move (a : Frame p q) (m : Move)
    (castles : CastleShort p m ∨ CastleLong p m → CastleShort q m ∨ CastleLong q m)
    (hm : Legal p m) : Legal q m := by
  obtain ⟨⟨pc,src,col,dst,act⟩,safe⟩ := hm
  refine ⟨⟨pc,a.board ▸ src,col.trans a.turn,?_,?_⟩,?_⟩
  · rw [← a.board,← a.turn]; exact dst
  · split at act
    · rename_i h
      rw [if_pos h]
      simpa only [PawnMove,a.board,a.turn,a.ep] using act
    · rename_i h
      rw [if_neg h]
      refine ⟨act.1,?_⟩
      rcases act.2 with ordinary | ⟨king,c⟩
      · exact .inl (a.board ▸ ordinary)
      · exact .inr ⟨king,castles c⟩
  · rw [← (a.next m).board,← a.turn]
    exact safe

theorem lift_legal (a : Frame p q) (i : Includes p q p.turn) (m : Move)
    (l : Legal p m) : Legal q m := by
  apply lift_move a m _ l
  rintro (s|s)
  · left
    obtain ⟨src,dst,flag,rest⟩ := s
    unfold CastleShort
    rw [← a.board,← a.turn]
    exact ⟨src,dst,i.1 flag,rest⟩
  · right
    obtain ⟨src,dst,flag,rest⟩ := s
    unfold CastleLong
    rw [← a.board,← a.turn]
    exact ⟨src,dst,i.2 flag,rest⟩

theorem available (a : Frame p q) (safe : ¬ InCheck p.board p.turn)
    (has : ∃ m, Legal q m) : ∃ m, Legal p m := by
  obtain ⟨m,l⟩ := has
  by_cases z : CastleShort q m ∨ CastleLong q m
  · exact castle_fallback a.board a.turn safe z
  · exact ⟨m,lift_move a.symm m (fun h => (z h).elim) l⟩

theorem stalemate_iff (a : Frame p q) : Stalemate p ↔ Stalemate q := by
  constructor
  · exact fun h => ⟨by rw [← a.board,← a.turn]; exact h.1, fun l => h.2 (available a h.1 l)⟩
  · exact fun h => ⟨by rw [a.board,a.turn]; exact h.1, fun l => h.2 (available a.symm h.1 l)⟩

/-- Attack d q k means the opponent can force mate against d at clock k.
    Legal responses are universal at d's nodes, existential for the attacker. -/
theorem project {k : Nat} (attack : Attack d q k) : ∀ {p}, Better d p q → Attack d p k := by
  induction attack with
  | @mate q k t mat =>
    intro p a
    refine .mate (a.turn.trans t) ⟨?_,?_⟩
    · rw [a.board,a.turn]; exact mat.1
    · rintro ⟨m,l⟩
      exact mat.2 ⟨m,lift_legal a.toFrame (by rw [a.turn,t]; exact a.own) m l⟩
  | @own q k m t bound l _ ih =>
    intro p a
    have opp : q.turn = d.other := by
      cases h : q.turn <;> cases d <;> simp_all [Color.other]
    refine .own m (fun h => t (a.turn.symm.trans h)) bound
      (lift_legal a.toFrame.symm (by rw [opp]; exact a.other) m l) ?_
    rw [a.toFrame.clocks]
    exact ih (a.next m)
  | @reply q k t has bound early _ ih =>
    intro p a
    have turn := a.turn.trans t
    have up := lift_legal a.toFrame (by rw [turn]; exact a.own)
    by_cases moves : ∃ m, Legal p m
    · refine .reply turn moves bound ?_ ?_
      · intro m l
        rw [a.toFrame.clocks]
        exact early m (up m l)
      · intro m l
        rw [a.toFrame.clocks]
        exact ih m (up m l) (a.next m)
    · apply Attack.mate turn
      refine ⟨?_,moves⟩
      by_contra safe
      exact moves (available a.toFrame safe has)

/-- Only the source has a history restriction. The target may have arbitrarily
    many repetitions and a greater quiet clock. -/
theorem transfer {g h : Game} (s : Sparse d g) (a : Better d g.pos h.pos)
    (k : g.clock ≤ h.clock) (safe : Safe d g) : Safe d h :=
  ChessClockDefense.safe_of_not_attack d h fun att =>
    (outcome d g s).mp safe (project (att.mono _ k) a)

theorem simple {g h : Game} (s : distinctEarlier g) (a : Better d g.pos h.pos)
    (k : g.clock ≤ h.clock) (safe : Safe d g) : Safe d h :=
  transfer (of_distinct d s) a k safe

theorem fresh {i j : Nat} (a : Better d p q) (k : i ≤ j) :
    Safe d ⟨p,i,[]⟩ → Safe d ⟨q,j,[]⟩ :=
  simple (by simp [distinctEarlier]) a k

#print axioms stalemate_iff
#print axioms project
#print axioms transfer
#print axioms simple
#print axioms fresh
end ChessCastleOrder

/-! ### Root -/
namespace ChessCastleOrder
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessSingleVisits

/-- Withdraw any subset of the defender's initial rights. Keep both of the
    opponent's rights. These are comparison positions, not moves in a game. -/
def handicap (d : Color) (short long : Bool) : Game :=
  { initial with pos := {initial.pos with
    castleShort := fun c => if c = d then short else true
    castleLong := fun c => if c = d then long else true } }

theorem root_transfer (d : Color) (s l : Bool) :
    Safe d (handicap d s l) → Safe d initial := by
  apply simple (by simp [distinctEarlier,handicap,initial]) _ (by exact Nat.le_refl _)
  exact ⟨⟨rfl,rfl,rfl⟩,⟨fun _ => rfl,fun _ => rfl⟩,by
    cases d <;> simp [Includes,handicap,initial,Color.other]⟩

theorem root_sufficient
    (white : Safe .white (handicap .white false false))
    (black : Safe .black (handicap .black false false)) :
    Guarantees .white (fun o => o ≠ .blackWins) initial ∧
    Guarantees .black (fun o => o ≠ .whiteWins) initial :=
  ⟨root_transfer .white false false white,root_transfer .black false false black⟩

/-- One-sided necessary condition for a decisive result. -/
theorem root_loss (d : Color) (s l : Bool)
    (win : Guarantees d.other (fun o => o = winOf d.other) initial) :
    Guarantees d.other (fun o => o = winOf d.other) (handicap d s l) :=
  ChessOutcomeDuality.win_iff.mpr fun safe =>
    (ChessOutcomeDuality.win_iff.mp win) (root_transfer d s l safe)

#print axioms root_transfer
#print axioms root_sufficient
#print axioms root_loss
end ChessCastleOrder

/-! ### TradeTable -/
namespace ChessCastleTrade
open OMA.S_wp_first_move_advantage_in_chess ChessCastleOrder ChessMoveDecisions
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessExecutable
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000

local instance : DecidableEq Move := fun m n => by
  cases m; cases n
  exact decidable_of_iff _ (iff_of_eq (Move.mk.injEq ..)).symm

def opening : List Move := [
  ⟨(4,1),(4,3),none⟩,⟨(4,6),(4,4),none⟩,⟨(3,0),(7,4),none⟩,
  ⟨(2,6),(2,4),none⟩,⟨(7,4),(4,4),none⟩,⟨(3,7),(4,6),none⟩,⟨(4,4),(4,6),none⟩]

def trade := opening.foldl Game.next initial
def king : Move := ⟨(4,7),(4,6),none⟩
def bishop : Move := ⟨(5,7),(4,6),none⟩
def knight : Move := ⟨(6,7),(4,6),none⟩
def captures := [king,bishop,knight]
def after (r : Move) := trade.next r
def undo (r : Move) : Move := ⟨(4,6),r.src,none⟩
def finish (r w : Move) := ((after r).next w).next (undo r)
def choices : List Move := [
  ⟨(0,1),(0,2),none⟩,
  ⟨(0,1),(0,3),none⟩,
  ⟨(1,0),(0,2),none⟩,
  ⟨(1,0),(2,2),none⟩,
  ⟨(1,1),(1,2),none⟩,
  ⟨(1,1),(1,3),none⟩,
  ⟨(2,1),(2,2),none⟩,
  ⟨(2,1),(2,3),none⟩,
  ⟨(3,1),(3,2),none⟩,
  ⟨(3,1),(3,3),none⟩,
  ⟨(4,0),(3,0),none⟩,
  ⟨(4,0),(4,1),none⟩,
  ⟨(4,3),(4,4),none⟩,
  ⟨(5,0),(0,5),none⟩,
  ⟨(5,0),(1,4),none⟩,
  ⟨(5,0),(2,3),none⟩,
  ⟨(5,0),(3,2),none⟩,
  ⟨(5,0),(4,1),none⟩,
  ⟨(5,1),(5,2),none⟩,
  ⟨(5,1),(5,3),none⟩,
  ⟨(6,0),(4,1),none⟩,
  ⟨(6,0),(5,2),none⟩,
  ⟨(6,0),(7,2),none⟩,
  ⟨(6,1),(6,2),none⟩,
  ⟨(6,1),(6,3),none⟩,
  ⟨(7,1),(7,2),none⟩,
  ⟨(7,1),(7,3),none⟩]

def lawful : Game → List Move → Bool
  | _, [] => true
  | g, m::ms => decide (Legal g.pos m) && lawful (g.next m) ms

theorem prefix_legal : lawful initial opening = true := by decide +kernel
theorem sizes : choices.length = 27 ∧ choices.Nodup ∧ captures.length = 3 ∧ captures.Nodup := by
  decide +kernel

def exactList (p : Position) (xs : List Move) :=
  allLegal p (fun m => decide (m ∈ xs)) && xs.all (fun m => decide (Legal p m))

theorem exactList_spec {p : Position} {xs : List Move} (ok : exactList p xs = true) :
    ∀ m, Legal p m ↔ m ∈ xs := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
  exact fun m => ⟨fun h => of_decide_eq_true ((allLegal_spec ..).mp u m h),
    fun h => of_decide_eq_true (List.all_eq_true.mp v m h)⟩

theorem recaptures : ∀ m, Legal trade.pos m ↔ m ∈ captures :=
  exactList_spec (by decide +kernel)
theorem fifthCheck : captures.all (fun r => exactList (after r).pos choices) = true := by
  decide +kernel
theorem fifth {r : Move} (hr : r ∈ captures) : ∀ w, Legal (after r).pos w ↔ w ∈ choices :=
  exactList_spec (List.all_eq_true.mp fifthCheck r hr)

def leTest (c : Color) (g h : Game) :=
  decide (g.pos.turn = h.pos.turn ∧ g.pos.enPassant = h.pos.enPassant ∧
    (g.pos.castleShort c = true → h.pos.castleShort c = true) ∧
    (g.pos.castleLong c = true → h.pos.castleLong c = true) ∧
    (h.pos.castleShort c.other = true → g.pos.castleShort c.other = true) ∧
    (h.pos.castleLong c.other = true → g.pos.castleLong c.other = true) ∧
    g.clock ≤ h.clock) &&
  squares.all (fun s => decide (g.pos.board s = h.pos.board s))

theorem leTest_sound {c : Color} {g h : Game} (ok : leTest c g h = true) :
    Better c g.pos h.pos ∧ g.clock ≤ h.clock := by
  obtain ⟨flags,board⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨turn,ep,sh,lo,sh',lo',clk⟩ := of_decide_eq_true flags
  have covers : ∀ s : Square, s ∈ squares := by decide
  have same := funext (fun s => of_decide_eq_true (List.all_eq_true.mp board s (covers s)))
  exact ⟨⟨⟨same,turn,ep⟩,⟨sh,lo⟩,⟨sh',lo'⟩⟩,clk⟩

def row (w : Move) : Bool :=
  decide (distinctEarlier (finish king w) ∧ distinctEarlier (finish bishop w)) &&
  captures.all fun r =>
    decide (Legal ((after r).next w).pos (undo r)) &&
    leTest .black (finish king w) (finish r w) &&
    leTest .white (finish bishop w) (finish r w)

theorem table : choices.all row = true := by decide +kernel

#print axioms prefix_legal
#print axioms sizes
#print axioms recaptures
#print axioms fifth
#print axioms table
end ChessCastleTrade

/-! ### TradeResult -/
namespace ChessCastleTrade
open OMA.S_wp_first_move_advantage_in_chess ChessCastleOrder ChessRestart
open ChessSingleVisits ChessBoundedSearch
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def AllReturns (c : Color) (w : Move) :=
  ∀ r ∈ captures, Safe c (finish r w)

theorem one_row {w : Move} (hw : w ∈ choices) :
    (∀ r ∈ captures, Legal ((after r).next w).pos (undo r)) ∧
    (AllReturns .black w ↔ Safe .black (finish king w)) ∧
    (AllReturns .white w ↔ Safe .white (finish bishop w)) := by
  obtain ⟨hist,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp table w hw)
  obtain ⟨kingOK,bishopOK⟩ := of_decide_eq_true hist
  refine ⟨?_,⟨fun h => h king (by simp [captures]),?_⟩,
    ⟨fun h => h bishop (by simp [captures]),?_⟩⟩
  · intro r hr
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp all r hr)).1).1
  · intro good r hr
    obtain ⟨a,k⟩ := leTest_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp all r hr)).1).2
    exact simple kingOK a k good
  · intro good r hr
    obtain ⟨a,k⟩ := leTest_sound (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all r hr)).2
    exact simple bishopOK a k good

def KingTable := ∀ w ∈ choices, Safe .black (finish king w)

theorem table_iff :
    KingTable ↔ ∀ r ∈ captures, ∀ w, Legal (after r).pos w →
      Legal ((after r).next w).pos (undo r) ∧ Safe .black (finish r w) := by
  constructor
  · intro h r hr w legal
    have hw := (fifth hr w).mp legal
    exact ⟨(one_row hw).1 r hr,(one_row hw).2.1.mpr (h w hw) r hr⟩
  · intro h w hw
    have hk : king ∈ captures := by simp [captures]
    exact (h king hk w ((fifth hk w).mpr hw)).2

private theorem drawOK (c : Color) : nonloss c .draw := by cases c <;> simp [nonloss,winOf,Color.other]

theorem pick {c : Color} {g : Game} {m : Move}
    (turn : g.pos.turn = c) (l : Legal g.pos m) (h : Safe c (g.next m)) : Safe c g := by
  by_cases e : ∃ o, Ended g o
  · obtain ⟨o,fin⟩ := e
    refine .ended fin ?_
    rcases fin with ⟨mate,_⟩|⟨_,rfl,_⟩
    · exact (mate.2 ⟨m,l⟩).elim
    · exact drawOK c
  · exact .move m (fun o f => e ⟨o,f⟩) turn l h

theorem face {c : Color} {g : Game} (turn : g.pos.turn ≠ c)
    (h : ∀ m, Legal g.pos m → Safe c (g.next m)) : Safe c g := by
  by_cases e : ∃ o, Ended g o
  · obtain ⟨o,fin⟩ := e
    refine .ended fin ?_
    rcases fin with ⟨_,rfl⟩|⟨_,rfl,_⟩
    · cases t : g.pos.turn <;> cases c <;> simp_all [nonloss,winOf,Color.other]
    · exact drawOK c
  · exact .reply (fun o f => e ⟨o,f⟩) turn (fun _ => drawOK c) h

/-- After any legal recapture and any White fifth move, return the capturing
    piece. From then on Black may choose moves freely. -/
theorem all_recaptures (h : KingTable) (r : Move) (l : Legal trade.pos r) :
    Safe .black (trade.next r) := by
  apply face (by intro eq; cases eq)
  intro w lw
  obtain ⟨ok,safe⟩ := table_iff.mp h r ((recaptures r).mp l) w lw
  exact pick rfl ok safe

theorem after_trade (h : KingTable) : Safe .black trade :=
  have k := (recaptures king).mpr (by simp [captures])
  pick rfl k (all_recaptures h _ k)

/-- A forced White win must also defeat at least one of the 27 king rows.
    A failure of this fixed defensive plan alone is not a win. -/
theorem necessary (h : Guarantees .white (fun o => o = .whiteWins) trade) :
    ∃ w ∈ choices, ¬ Safe .black (finish king w) := by
  by_contra! no
  exact ChessClockDefense.loss_incompatible (c := .black) h (after_trade no)

#print axioms one_row
#print axioms table_iff
#print axioms all_recaptures
#print axioms after_trade
#print axioms necessary
end ChessCastleTrade

/-! ### ExactTrade -/
namespace ChessCastleTrade
open OMA.S_wp_first_move_advantage_in_chess ChessCastleOrder ChessRestart
open ChessSingleVisits ChessBoundedSearch ChessClockAttack
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000

def request (r w : Move) := (after r).next w
def sample (r w : Move) := if r.src = king.src then finish king w else finish bishop w

/-- All the metadata needed to discard repetition history at the tested nodes. -/
def short (g : Game) := decide (distinctEarlier g ∧ g.clock < 99)
def metadata (r w : Move) :=
  short (request r w) && decide (distinctEarlier (finish r w)) &&
  leTest .black (finish r w) (sample r w) &&
  leTest .black (sample r w) (finish r w) &&
  leTest .black (finish r w) (finish bishop w)

theorem checked : short trade = true ∧
    (captures.all fun r => short (after r) && choices.all (metadata r)) = true := by
  decide +kernel

theorem row_facts {r w : Move} (hr : r ∈ captures) (hw : w ∈ choices) :
    short (request r w) = true ∧ (Safe .black (finish r w) ↔ Safe .black (sample r w)) ∧
      (Safe .black (finish r w) → Safe .black (finish bishop w)) := by
  have check := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked.2 _ hr)).2
  obtain ⟨step,B⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check _ hw)
  obtain ⟨step',back⟩ := Bool.and_eq_true_iff.mp step
  obtain ⟨pair,fwd⟩ := Bool.and_eq_true_iff.mp step'
  obtain ⟨small,simpleR⟩ := Bool.and_eq_true_iff.mp pair
  have S := of_decide_eq_true simpleR
  have hist := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp table _ hw)).1
  have S' : distinctEarlier (sample r w) := by
    unfold sample
    split
    · exact hist.1
    · exact hist.2
  obtain ⟨a,k⟩ := leTest_sound fwd
  obtain ⟨b,j⟩ := leTest_sound back
  obtain ⟨d,l⟩ := leTest_sound B
  exact ⟨small,⟨simple S a k,simple S' b j⟩,simple S d l⟩

theorem own_choice {g : Game} (s : short g = true) (t : g.pos.turn = .black)
    (has : ∃ m, Legal g.pos m) :
    Safe .black g ↔ ∃ m, Legal g.pos m ∧ Safe .black (g.next m) := by
  obtain ⟨hist,k⟩ := of_decide_eq_true s
  constructor
  · intro h
    have no := (outcome .black g (of_distinct _ hist)).mp h
    by_contra absent
    refine no (.reply t has (by omega) ?_ ?_)
    · intro m _
      unfold nextClock
      split <;> omega
    · intro m l
      by_contra clear
      exact absent ⟨m,l,ChessClockDefense.safe_of_not_attack .black (g.next m) clear⟩
  · rintro ⟨m,l,h⟩
    exact pick t l h

theorem after_iff {r : Move} (hr : r ∈ captures) :
    Safe .black (after r) ↔ ∀ w ∈ choices, Safe .black (request r w) := by
  constructor
  · intro h w hw
    have s := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked.2 _ hr)).1
    obtain ⟨hist,k⟩ := of_decide_eq_true s
    have no := (outcome .black _ (of_distinct _ hist)).mp h
    exact ChessClockDefense.safe_of_not_attack _ _ fun a =>
      no (.own w (by intro eq; cases eq) (by omega) ((fifth hr _).mpr hw) a)
  · intro h
    exact face (by intro eq; cases eq) fun w l => h w ((fifth hr _).mp l)

def Alternative (r w : Move) :=
  ∃ z, Legal (request r w).pos z ∧ z ≠ undo r ∧ Safe .black ((request r w).next z)

theorem local_iff {r w : Move} (hr : r ∈ captures) (hw : w ∈ choices) :
    Safe .black (request r w) ↔ (¬ Safe .black (sample r w) → Alternative r w) := by
  have m := row_facts hr hw
  have leg := (one_row hw).1 r hr
  rw [own_choice m.1 rfl ⟨undo r,leg⟩]
  constructor
  · rintro ⟨z,l,s⟩ bad
    exact ⟨z,l,fun eq => bad (m.2.1.mp (by subst z; exact s)),s⟩
  · intro h
    by_cases ok : Safe .black (sample r w)
    · exact ⟨undo r,leg,m.2.1.mpr ok⟩
    · obtain ⟨z,l,_,s⟩ := h ok
      exact ⟨z,l,s⟩

/-- Choose the recapture once. Only failing reference rows require a different
    fifth reply. No restriction is imposed on the rest of play. -/
theorem unrestricted :
    Safe .black trade ↔ ∃ r ∈ captures, ∀ w ∈ choices,
      ¬ Safe .black (sample r w) → Alternative r w := by
  have hk : king ∈ captures := by simp [captures]
  rw [own_choice checked.1 rfl ⟨king,(recaptures _).mpr hk⟩]
  constructor
  · rintro ⟨r,l,s⟩
    have hr := (recaptures r).mp l
    exact ⟨r,hr,fun w hw => (local_iff hr hw).mp ((after_iff hr).mp s w hw)⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨r,(recaptures r).mpr hr,(after_iff hr).mpr (fun w hw => (local_iff hr hw).mpr (h w hw))⟩

def WhiteWins (g : Game) := Guarantees .white (fun o => o = .whiteWins) g
theorem white_win {g : Game} : WhiteWins g ↔ ¬ Safe .black g :=
  ChessOutcomeDuality.win_iff (c := .black)

theorem rich_sufficient (h : ∀ w ∈ choices, Safe .black (finish bishop w)) : Safe .black trade :=
  unrestricted.mpr ⟨bishop,by simp [captures],fun w hw bad => (bad (h w hw)).elim⟩

/-- A forced win for White would require one and the same fifth move winning
    after all three returns and against every Black fifth move in the bishop line. -/
theorem common_obstruction (h : WhiteWins trade) :
    ∃ w ∈ choices, (∀ r ∈ captures, WhiteWins (finish r w)) ∧
      ∀ z, Legal (request bishop w).pos z → WhiteWins ((request bishop w).next z) := by
  have hb : bishop ∈ captures := by simp [captures]
  have no : ¬ Safe .black (after bishop) :=
    fun s => white_win.mp h (pick rfl ((recaptures _).mpr hb) s)
  rw [after_iff hb] at no
  push Not at no
  obtain ⟨w,hw,loss⟩ := no
  have all (z) (l : Legal (request bishop w).pos z) : WhiteWins ((request bishop w).next z) :=
    white_win.mpr fun s => loss (pick rfl l s)
  refine ⟨w,hw,?_,all⟩
  intro r hr
  exact white_win.mpr fun s =>
    white_win.mp (all _ ((one_row hw).1 _ hb)) ((row_facts hr hw).2.2 s)

#print axioms checked
#print axioms unrestricted
#print axioms rich_sufficient
#print axioms common_obstruction
end ChessCastleTrade

/-! ### StrictCastle -/
namespace ChessCastleExample
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessBoundedSearch
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000

def diagram (right : Bool) : Position where
  board := fun s =>
    if s = (4,0) then some ⟨.white,.king⟩
    else if s = (7,0) ∨ s = (6,1) then some ⟨.white,.rook⟩
    else if s = (3,3) then some ⟨.white,.queen⟩
    else if s = (5,2) then some ⟨.black,.king⟩ else none
  turn := .white
  castleShort := fun c => if c = .white then right else false
  castleLong := fun _ => false
  enPassant := none

def start (r : Bool) (past : List Position) : Game := ⟨diagram r,99,past⟩
def castle : Move := ⟨(4,0),(6,0),none⟩
def rook : Move := ⟨(7,0),(5,0),none⟩

theorem mate : Legal (diagram true) castle ∧ Checkmate (play (diagram true) castle) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨m,l⟩
  have none : allLegal (play (diagram true) castle) (fun _ => false) = true := by decide +kernel
  exact Bool.false_ne_true ((allLegal_spec ..).mp none m l)

/-- All legal White moves with no short right are quiet and fail to mate. -/
def quiet (m : Move) : Bool :=
  let p := play (diagram false) m
  decide (ChessClockAttack.nextClock (diagram false) m 99 = 100) &&
    (!decide (InCheck p.board p.turn) ||
      (ChessSparseCandidates.candidates p).any (fun n => decide (Legal p n)))

theorem exhaustive : allLegal (diagram false) quiet = true := by decide +kernel

theorem clock_and_escape (m : Move) (l : Legal (diagram false) m) (past : List Position) :
    ((start false past).next m).clock = 100 ∧ ¬ Checkmate ((start false past).next m).pos := by
  obtain ⟨clock,escape⟩ := Bool.and_eq_true_iff.mp ((allLegal_spec ..).mp exhaustive m l)
  refine ⟨of_decide_eq_true clock,?_⟩
  rintro ⟨check,no⟩
  rcases Bool.or_eq_true_iff.mp escape with notCheck | yes
  · simp only [Bool.not_eq_true',decide_eq_false_iff_not] at notCheck
    exact notCheck check
  · obtain ⟨n,_,valid⟩ := List.any_eq_true.mp yes
    exact no ⟨n,of_decide_eq_true valid⟩

/-- Mate takes effect even though the same move reaches the 100-ply clock. -/
theorem castle_wins (past : List Position) (five : ¬ Repeated 5 (start true past)) :
    Guarantees .white (fun o => o = .whiteWins) (start true past) := by
  have live : ∀ o, ¬ Ended (start true past) o := by
    rintro o (⟨mat,_⟩|⟨_,_,st|d|rep|c⟩)
    · exact mat.2 ⟨castle,mate.1⟩
    · exact st.2 ⟨castle,mate.1⟩
    · exact d ⟨_,Relation.ReflTransGen.single ⟨castle,mate.1,rfl⟩,mate.2⟩
    · exact five rep
    · exact (by decide : ¬ (150 ≤ 99)) c
  exact .move castle live rfl mate.1 (.ended (.inl ⟨mate.2,rfl⟩) rfl)

private theorem hold_by_claim {g : Game} {d : Color} (turn : g.pos.turn = d)
    (no : ¬ Checkmate g.pos) (cl : CanClaimDraw g) : Safe d g := by
  have draw : nonloss d .draw := by cases d <;> simp [nonloss,winOf,Color.other]
  by_cases e : ∃ o, Ended g o
  · obtain ⟨o,h⟩ := e
    refine .ended h ?_
    rcases h with ⟨m,_⟩ | ⟨_,rfl,_⟩
    · exact (no m).elim
    · exact draw
  · exact .claim (fun o h => e ⟨o,h⟩) turn cl draw

theorem no_right_draws (past : List Position) :
    Safe .white (start false past) ∧ Safe .black (start false past) := by
  have l : Legal (diagram false) rook := by decide +kernel
  constructor
  · refine hold_by_claim rfl (fun mat => mat.2 ⟨rook,l⟩) ?_
    exact .inr (.inr ⟨rook,l,.inr (clock_and_escape _ l past).1.ge⟩)
  · apply ChessCastleTrade.face (by intro eq; cases eq)
    intro m legal
    obtain ⟨eq,nm⟩ := clock_and_escape m legal past
    exact hold_by_claim rfl nm (.inr (.inl eq.ge))

#print axioms mate
#print axioms exhaustive
#print axioms castle_wins
#print axioms no_right_draws
end ChessCastleExample
