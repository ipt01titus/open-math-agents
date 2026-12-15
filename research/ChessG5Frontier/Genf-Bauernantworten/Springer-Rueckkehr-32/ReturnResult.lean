import ReturnPivot

/-! Exact conditional tests and a sufficient full-game draw criterion. -/
namespace ChessReturnTempo
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
open ChessRankSwap ChessClockRows ChessKnightExcursion

set_option maxHeartbeats 13000000
set_option maxRecDepth 24000

local instance : DecidableEq Move := fun m n => by
  cases m; cases n
  exact decidable_of_iff _ (iff_of_eq (Move.mk.injEq ..)).symm

theorem nineteen : ∀ f : Fin 8,
    (openings.filter (fun u => decide (u ≠ single f))).length = 19 := by decide +kernel

/-- If the nineteen fixed replies suffice, which further facts are necessary
    and sufficient? Retain the truth values of two exceptional conditions. -/
theorem conditional {f : Fin 8} (h : Outside f) :
    (Guarantees .white (fun o => o ≠ .blackWins) initial ∧
     Guarantees .black (fun o => o ≠ .whiteWins) initial) ↔
    (OtherStarts f → FastWin f (single f) → AlternativeHold f) ∧
    (OtherReplies f → ¬ AlternativeWin f) := by
  have b : Safe .white initial ↔ ¬ BlackWins initial :=
    not_not.symm.trans (not_congr (ChessOutcomeDuality.win_iff (c := .white) (g := initial))).symm
  have w : Safe .black initial ↔ ¬ WhiteWins initial :=
    not_not.symm.trans (not_congr white_win).symm
  change Safe .white initial ∧ Safe .black initial ↔ _
  rw [b,w,blackPivot h,whitePivot h]
  constructor
  · rintro ⟨hb,hw⟩
    exact ⟨fun a c => Classical.byContradiction fun n => hb ⟨a,c,n⟩,fun a c => hw ⟨a,c⟩⟩
  · rintro ⟨repair,stop⟩
    exact ⟨fun ⟨a,c,n⟩ => n (repair a c),fun ⟨a,c⟩ => stop a c⟩

/-- At the symmetric diagonal, only the *other* second White moves are
    tested. The immediate completion is explicitly omitted for both sides. -/
theorem restrictedDraw {f : Fin 8} (h : Outside f)
    (one : AlternativeHold f) (all : ¬ AlternativeWin f) :
    Guarantees .white (fun o => o ≠ .blackWins) initial ∧
    Guarantees .black (fun o => o ≠ .whiteWins) initial :=
  (conditional h).mpr ⟨fun _ _ => one,fun _ => all⟩

/-- For the position after the knight tour, only pawn openings are
    candidates. The same 19 hypotheses may thus be relaxed to 15. -/
def PawnOutside (f : Fin 8) :=
  ∀ u ∈ wp, u ≠ single f → ¬ FastWin f u

theorem fifteen : ∀ f : Fin 8,
    (wp.filter (fun u => decide (u ≠ single f))).length = 15 := by decide +kernel

theorem tourPivot {f : Fin 8} (h : PawnOutside f) :
    WhiteWins reached ↔ OtherReplies f ∧ AlternativeWin f := by
  have pawn : ∀ i : Fin 8, single i ∈ wp := by decide +kernel
  exact tourTest.trans (subsetPivot (fun u mem => (white u).mpr (.inl mem)) (pawn f) h)

theorem tourDraw {f : Fin 8} (h : PawnOutside f) (stop : ¬ AlternativeWin f) :
    Draw reached :=
  ⟨whiteSafe,Classical.byContradiction fun bad => stop ((tourPivot h).mp (white_win.mpr bad)).2⟩

theorem equalWhiteWin {f : Fin 8} (h : Outside f) :
    WhiteWins initial ↔ WhiteWins reached :=
  (whitePivot h).trans (tourPivot (f := f) fun u p => h u ((white u).mpr (.inl p))).symm

#print axioms nineteen
#print axioms conditional
#print axioms restrictedDraw
#print axioms fifteen
#print axioms tourPivot
#print axioms tourDraw
#print axioms equalWhiteWin
end ChessReturnTempo
