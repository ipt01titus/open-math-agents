import ChessClockRoot
import ChessClockThreshold

/-! Exact criterion in the standalone reduction R3. The canonical certificate
takes one of 152 values per official position. A value of 151 omits the position
and a value from 0 through 150 gives its least sufficient halfmove clock. -/
namespace ChessThresholdRoot
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch
open ChessClockAttack ChessClockThreshold

def Labels (c : Color) (p : Position) : Prop :=
  ∃ L : Position → Nat, L p = 0 ∧ (∀ q, L q ≤ 151) ∧ Table c L

theorem labels_iff (c : Color) (p : Position) : Labels c p ↔ ¬ Attack c p 0 := by
  constructor
  · rintro ⟨L,zero,_,tab⟩
    exact (table_iff c p 0 (by decide)).mp ⟨L,zero.le,tab⟩
  · intro no
    have le : lower c p ≤ 0 := (lower_spec (by decide : 0 ≤ 150)).mpr no
    exact ⟨lower c,Nat.eq_zero_of_le_zero le,lower_range c,canonical_table c⟩

theorem label_at_fresh (c : Color) (p : Position) :
    Guarantees c (nonloss c) (⟨p,0,[]⟩ : Game) ↔ Labels c p :=
  (ChessClockRoot.fresh c p 0).trans (labels_iff c p).symm

theorem exact_reduction : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    Labels .white initial.pos ∧ Labels .black initial.pos :=
  and_congr (label_at_fresh .white initial.pos) (label_at_fresh .black initial.pos)

#print axioms labels_iff
#print axioms exact_reduction
end ChessThresholdRoot
