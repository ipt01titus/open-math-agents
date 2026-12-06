import ChessPairIndex
import ChessOutcomeDuality
import ChessBishopRetro

/-! Opening values for a single pawn step followed by the same pawn's second step. -/
namespace ChessPawnScores
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessPairIndex ChessMoveDecisions
open ChessClockAttack ChessBoundedSearch

/-- The perfect-play score for White, in half-point units. -/
noncomputable def points (g : Game) : Nat := by
  classical
  exact if Safe .white g then (if Safe .black g then 1 else 2) else 0

private theorem atLeastOne (g : Game) : Safe .white g ∨ Safe .black g := by
  classical
  by_cases s : Safe .white g
  · exact .inl s
  · have w := (@ChessOutcomeDuality.win_iff .white g).mpr s
    exact .inr (ChessDrawSearch.goal_mono w (by rintro o rfl; simp [nonloss,winOf,Color.other]))

theorem pointsMeaning (g : Game) :
    (points g = 2 ↔ Guarantees .white (fun o => o = .whiteWins) g) ∧
    (points g = 1 ↔ Safe .white g ∧ Safe .black g) ∧
    (points g = 0 ↔ Guarantees .black (fun o => o = .blackWins) g) := by
  classical
  have W := @ChessOutcomeDuality.win_iff .black g
  have B := @ChessOutcomeDuality.win_iff .white g
  change (Guarantees .white (fun o => o = .whiteWins) g ↔ ¬ Safe .black g) at W
  change (Guarantees .black (fun o => o = .blackWins) g ↔ ¬ Safe .white g) at B
  rw [W,B]
  have atleast := atLeastOne g
  by_cases w : Safe .white g <;> by_cases b : Safe .black g <;> simp_all [points]

def singleIndex : Fin 8 → Nat := ![0,4,6,8,10,12,16,18]
def direct (f : Fin 8) (u : Fin 20) := start (20*u.val+singleIndex f+1)
def slow (f : Fin 8) (u : Fin 20) := start (20*singleIndex f+u.val)
def follow (f : Fin 8) : Move := ⟨(f,2),(f,3),none⟩

/-- All board comparisons use effective en-passant rights. The last pawn move resets both clocks. -/
def checkPair (f : Fin 8) (u : Fin 20) : Bool :=
  let a := direct f u
  let b := slow f u
  let t := follow f
  decide (a.clock = 0 ∧ b.pos.turn = .white ∧ b.clock < 150 ∧ Legal b.pos t ∧ (b.next t).clock = 0) &&
    ChessFrontierSame.samePosition (ChessRankSwap.pos a.pos) (b.next t).pos

private theorem reset {g : Game} (past : ChessIrreversible.Past g) {m : Move}
    (leg : Legal g.pos m) (zero : (g.next m).clock = 0) (c : Color) :
    Safe c (g.next m) ↔ Safe c ⟨(g.next m).pos,0,[]⟩ :=
  (ChessClockRoot.after_reset past leg zero c).trans (ChessClockRoot.fresh c _ 0).symm

private theorem safeBack {g : Game} {m : Move} (turn : g.pos.turn = .white) (leg : Legal g.pos m)
    (good : Safe .white (g.next m)) : Safe .white g := by
  classical
  by_cases h : ∃ o, Ended g o
  · obtain ⟨o,fin⟩ := h
    apply Guarantees.ended fin
    rcases fin with ⟨mate,_⟩ | ⟨_,rfl,_⟩
    · exact (mate.2 ⟨m,leg⟩).elim
    · exact ChessRestart.draw_ok .white
  · exact .move m (fun o e => h ⟨o,e⟩) turn leg good

private theorem blackForward {g : Game} {m : Move} (turn : g.pos.turn = .white)
    (short : g.earlier.length < 4) (clock : g.clock < 150) (leg : Legal g.pos m)
    (good : Safe .black g) : Safe .black (g.next m) := by
  cases good with
  | ended fin _ =>
    rcases fin with ⟨mate,_⟩ | ⟨_,_,stale | dead | repeats | late⟩
    · exact (mate.2 ⟨m,leg⟩).elim
    · exact (stale.2 ⟨m,leg⟩).elim
    · have child := ((ChessBishopRetro.dead_iff _).mp dead).2 m leg
      exact ChessDrawSearch.goal_mono (ChessBishopRetro.dead_draw .black (g := g.next m) child) (by rintro o rfl; simp [nonloss,winOf,Color.other])
    · obtain ⟨xs,sub,len,_⟩ := repeats
      have bound := sub.length_le
      simp only [List.length_cons] at bound
      omega
    · omega
  | claim _ player _ _ => simp [turn] at player
  | move _ _ player _ _ => simp [turn] at player
  | reply _ _ _ all => exact all m leg

set_option maxHeartbeats 3200000 in
theorem certifiedPair (f : Fin 8) (u : Fin 20) (bound : singleIndex f < 19)
    (ok : checkPair f u = true) : 2 ≤ points (direct f u) + points (slow f u) := by
  classical
  let i := 20*u.val+singleIndex f+1
  let j := 20*singleIndex f+u.val
  have U := u.isLt
  have da := legalIndex i (by dsimp [i]; omega)
  have sb := legalIndex j (by dsimp [j]; omega)
  obtain ⟨pack,same⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨az,turn,clock,leg,cz⟩ := of_decide_eq_true pack
  have ad (c : Color) := reset (ChessIrreversible.past_next ChessIrreversible.initial_past da.2.1) da.2.2 az c
  have ac (c : Color) := reset (ChessIrreversible.past_next (ChessIrreversible.past_next ChessIrreversible.initial_past sb.2.1) sb.2.2) leg cz c
  have flipped (c : Color) : Safe c (direct f u) ↔ Safe c.other ((slow f u).next (follow f)) := by
    apply (ad c).trans
    apply (ChessRankSwap.freshSwap c (direct f u).pos 0).symm.trans
    apply Iff.trans _ (ac c.other).symm
    unfold Safe
    rw [ChessClockRoot.fresh,ChessClockRoot.fresh]
    exact not_congr (ChessClockSame.attack_iff (ChessFrontierSame.sound same))
  have bw : Safe .black (direct f u) → Safe .white (slow f u) := fun h => safeBack turn leg ((flipped .black).mp h)
  have wb : Safe .black (slow f u) → Safe .white (direct f u) := fun h =>
    (flipped .white).mpr (blackForward turn (by change 2 < 4; decide) clock leg h)
  have a := atLeastOne (direct f u)
  have b := atLeastOne (slow f u)
  by_cases x : Safe .white (direct f u) <;> by_cases y : Safe .white (slow f u) <;>
    by_cases v : Safe .black (direct f u) <;> by_cases w : Safe .black (slow f u) <;> simp_all [points]

#print axioms pointsMeaning
#print axioms certifiedPair
end ChessPawnScores
