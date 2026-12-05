import ChessHistoryTrim
import ChessCyclePruned

namespace ChessGuardedEvaluator
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessHistorySignature ChessHistoryTrim
open ChessBoundedSearch (nonloss)

def canDraw (c : Color) (g : Game) :=
  !decide (Checkmate g.pos) && (decide (Repeated 5 g) || decide (150 ≤ g.clock) ||
    (decide (g.pos.turn = c) && decide (CanClaimDraw g)))

theorem canDraw_sound {g : Game} {c : Color} (hit : canDraw c g = true) : ChessRestart.Safe c g := by
  simp only [canDraw,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    Bool.or_eq_true,decide_eq_true_eq] at hit
  have good : nonloss c .draw := by cases c <;> intro h <;> cases h
  obtain ⟨nm,rule⟩ := hit
  rcases rule with (five | late) | ⟨turn,claim⟩
  · exact .ended (.inr ⟨nm,rfl,Or.inr (Or.inr (Or.inl five))⟩) good
  · exact .ended (.inr ⟨nm,rfl,Or.inr (Or.inr (Or.inr late))⟩) good
  · by_cases ended : ∃ o, Ended g o
    · obtain ⟨o,he⟩ := ended
      apply Guarantees.ended he
      rcases he with ⟨mate,_⟩ | ⟨_,rfl,_⟩
      · exact (nm mate).elim
      · exact good
    · exact .claim (fun o he => ended ⟨o,he⟩) turn claim good

def blocked (g : Game) (p : Position) := decide (twice g p)

def value (c : Color) (g : Game) :=
  canDraw c g || !ChessCyclePruned.test (blocked g) c (ChessClockSearch.height g.pos g.clock + 1) [] g.pos g.clock

/-- After possible immediate draw claims the remaining search stores a fixed repetition set
and rejects a move that returns to any ancestor of this search. -/
theorem exact_at (c : Color) (g : Game) (old : PlayedPast g) :
    ChessRestart.Safe c g ↔ value c g = true := by
  have beq : (fun p => blocked g p = true) = twice g := by funext p; simp [blocked]
  have e := ChessCyclePruned.exact_at (blocked g) c g.pos g.clock
  rw [beq] at e
  simp only [value,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro safe
    rcases (exact_value c g old).mp safe with nope | five | ⟨turn,t⟩
    · exact .inr (Bool.eq_false_iff.mpr (fun hit => nope (e.mpr hit)))
    · have two : twice g g.pos := by
        have self : Same g.pos g.pos := ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
        rw [ChessReachableHistory.repeated_count,ChessReachableHistory.visits_cons,if_pos self] at five
        unfold twice; omega
      exact .inl (by simp [canDraw,twice_nonmate old _ two,five])
    · have claim : CanClaimDraw g := by
        apply Or.inl
        have self : Same g.pos g.pos := ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
        rw [ChessReachableHistory.repeated_count,ChessReachableHistory.visits_cons,if_pos self]
        unfold twice at t; omega
      exact .inl (by simp [canDraw,twice_nonmate old _ t,turn,claim])
  · rintro (draw | miss)
    · exact canDraw_sound draw
    · exact (exact_value c g old).mpr (.inl (fun attack => Bool.noConfusion (miss.symm.trans (e.mp attack))))

#print axioms exact_at
end ChessGuardedEvaluator
