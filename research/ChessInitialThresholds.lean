import ChessClockBellman
import ChessThresholdRoot

/-! Constraints on the unresolved actual initial labels. The quiet opening
knight moves give a sharp split between reset and non-reset continuations. -/
namespace ChessInitialThresholds
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessClockThreshold
open ChessClockBellman ChessCompactSearch ChessMoveDecisions

private def wn : Move := ⟨(1,0),(0,2),none⟩
private def bn : Move := ⟨(1,7),(0,5),none⟩

theorem defender_quiet {c : Color} {p : Position} (turn : p.turn = c) {m : Move}
    (hm : Legal p m) (quiet : resets p m = false) : lower c p ≤ 99 := by
  apply (lower_spec (by decide : 99 ≤ 150)).mpr
  intro a
  cases a with
  | mate _ mat => exact mat.2 ⟨_,hm⟩
  | own _ ne _ _ _ => exact ne turn
  | reply _ _ _ early _ =>
    have zero := of_decide_eq_false quiet
    have := early m hm
    simp [nextClock,zero] at this

theorem white_bound : lower .white initial.pos ≤ 99 := defender_quiet rfl (m := wn) (by decide) (by decide)

private theorem child_quiet {m : Move} (hm : Legal initial.pos m) :
    lower .black (play initial.pos m) ≤ 99 := by
  have every : (moves initial.pos).all (fun m =>
    decide (Legal (play initial.pos m) bn) && !(resets (play initial.pos m) bn)) = true := by decide
  obtain ⟨leg,quiet⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp every m ((mem_moves _ _).mpr hm))
  exact defender_quiet rfl (of_decide_eq_true leg) (by simpa only [Bool.not_eq_true'] using quiet)

private noncomputable def cost (m : Move) := attackCost (resets initial.pos m) (lower .black (play initial.pos m))
private theorem initial_eq : lower .black initial.pos = worst cost (moves initial.pos) := by
  rw [lower_update]; change (if initial.pos.turn = .black then _ else _) = _; rw [if_neg (by decide)]
  rfl

theorem black_bound : lower .black initial.pos ≤ 150 := by
  rw [initial_eq,worst_iff]
  intro m _
  unfold cost attackCost
  split
  · split <;> decide
  · exact min_le_left _ _

/-- Either mating a Black king is possible after a pawn opening with its clock
reset to zero, or every such move is safe. In the first case Black needs 150
on the initial board; in the second its threshold is at most 98. -/
theorem black_split :
    (lower .black initial.pos = 150 ↔ ∃ m, Legal initial.pos m ∧
      resets initial.pos m = true ∧ lower .black (play initial.pos m) ≠ 0) ∧
    (lower .black initial.pos ≤ 98 ↔ ∀ m, Legal initial.pos m →
      resets initial.pos m = true → lower .black (play initial.pos m) = 0) := by
  classical
  have small : lower .black initial.pos ≤ 98 ↔ ∀ m, Legal initial.pos m →
      resets initial.pos m = true → lower .black (play initial.pos m) = 0 := by
    rw [initial_eq,worst_iff]
    constructor
    · intro bound m hm reset
      have h := bound m ((mem_moves _ _).mpr hm)
      by_contra diff
      simp [cost,attackCost,reset,diff] at h
    · intro all m mem
      have hm := (mem_moves _ _).mp mem
      cases reset : resets initial.pos m with
      | false =>
        have bound := child_quiet hm
        simp only [cost,attackCost,reset,Bool.false_eq_true,if_false]
        omega
      | true => simp [cost,attackCost,reset,all m hm reset]
  refine ⟨⟨?_,?_⟩,small⟩
  · intro equality
    by_contra! no
    have low := small.mpr (fun m hm reset => no m hm reset)
    omega
  · rintro ⟨m,hm,reset,neq⟩
    have h := (worst_iff cost (moves initial.pos) (worst cost (moves initial.pos))).mp (Nat.le_refl _)
      m ((mem_moves _ _).mpr hm)
    have large : cost m = 150 := by simp [cost,attackCost,reset,neq]
    rw [large,← initial_eq] at h
    exact Nat.le_antisymm black_bound h

theorem opening_counts : (moves initial.pos).length = 20 ∧
    ((moves initial.pos).filter (resets initial.pos)).length = 16 := by decide

#print axioms white_bound
#print axioms black_split
#print axioms opening_counts
end ChessInitialThresholds
