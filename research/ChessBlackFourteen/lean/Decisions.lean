import Rules

/-! Decision procedures, adapted from the earlier ChessHistorySearch
development. All enumerations have proved coverage. -/
namespace ChessB7Decisions
open ChessB7Rules

instance (P : Square → Prop) [DecidablePred P] : Decidable (∀ s, P s) :=
  decidable_of_iff (∀ a b : Fin 8, P (a,b)) (by
    constructor
    · intro h p; exact h p.1 p.2
    · intro h a b; exact h (a,b))

instance (P : Square → Prop) [DecidablePred P] : Decidable (∃ s, P s) :=
  decidable_of_iff (∃ a b : Fin 8, P (a,b)) (by
    constructor
    · rintro ⟨a,b,h⟩; exact ⟨(a,b),h⟩
    · rintro ⟨⟨a,b⟩,h⟩; exact ⟨a,b,h⟩)

private def promotions : List (Option Kind) :=
  [none,some .king,some .queen,some .rook,some .bishop,some .knight,some .pawn]

private theorem mem_promotions (k : Option Kind) : k ∈ promotions := by
  cases k with
  | none => decide
  | some k => cases k <;> decide

instance (P : Option Kind → Prop) [DecidablePred P] : Decidable (∃ k, P k) :=
  decidable_of_iff (∃ k, k ∈ promotions ∧ P k) (by
    constructor
    · rintro ⟨k,_,h⟩; exact ⟨k,h⟩
    · rintro ⟨k,h⟩; exact ⟨k,mem_promotions k,h⟩)

instance (P : Move → Prop) [DecidablePred P] : Decidable (∃ m, P m) :=
  decidable_of_iff (∃ a b : Square, ∃ k : Option Kind, P ⟨a,b,k⟩) (by
    constructor
    · rintro ⟨a,b,k,h⟩; exact ⟨⟨a,b,k⟩,h⟩
    · rintro ⟨⟨a,b,k⟩,h⟩; exact ⟨a,b,k,h⟩)

private def strictly (x y z : Int) := (x < y ∧ y < z) ∨ (z < y ∧ y < x)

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
    · exact ⟨0, 1, rankOf m - rankOf a, rankOf c - rankOf a, by simp_all <;> omega⟩
    · exact ⟨0, -1, rankOf a - rankOf m, rankOf a - rankOf c, by simp_all <;> omega⟩
    · exact ⟨1, 0, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all <;> omega⟩
    · exact ⟨1, 1, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all; omega⟩
    · exact ⟨1, -1, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all; omega⟩
    · exact ⟨-1, 0, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all <;> omega⟩
    · exact ⟨-1, -1, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all; omega⟩
    · exact ⟨-1, 1, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all; omega⟩
    · exact ⟨0, 0, 1, 2, by simp_all <;> omega⟩
  · rintro ⟨dx, dy, k, n, hx, hy, hk, hkn, hm, hr, hc, hcr⟩
    have X : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
    have Y : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
    rcases X with rfl | rfl | rfl <;> rcases Y with rfl | rfl | rfl <;>
      simp only [Int.mul_neg, Int.mul_one, Int.mul_zero, Int.add_zero] at * <;>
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

instance (p : Position) : Decidable (Checkmate p) := by
  unfold Checkmate
  infer_instance

end ChessB7Decisions

namespace ChessB7Decisions
open ChessB7Rules

instance (P : Color → Prop) [DecidablePred P] : Decidable (∀ c, P c) :=
  decidable_of_iff (P .white ∧ P .black) (by
    constructor
    · intro h c; cases c
      · exact h.1
      · exact h.2
    · intro h; exact ⟨h .white,h .black⟩)

instance (P : Option Kind → Prop) [DecidablePred P] : Decidable (∀ k, P k) :=
  decidable_of_iff (∀ k, k ∈ promotions → P k) (by
    constructor
    · intro h k; exact h k (mem_promotions k)
    · intro h k _; exact h k)
end ChessB7Decisions
