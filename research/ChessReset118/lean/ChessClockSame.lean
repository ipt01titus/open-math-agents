import ChessClockAttack
import ChessSameMoves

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

#print axioms attack_iff
#print axioms rank_eq
end ChessClockSame

