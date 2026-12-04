import ChessClockThreshold
import ChessBareBoard
import ChessClockSearch

/-! Exact values on a three-piece ending. These separate an announced 50-move
claim, the automatic 75-move draw, and the precedence of checkmate. -/
namespace ChessThresholdExamples
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessClockThreshold
open ChessSafetyGraph ChessMoveDecisions ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- White Ka6 and Qd1; Black Ka8 to move. Only ...Kb8 is legal. -/
def start : Position := position (7 * 16^56 + 16^40 + 2 * 16^3) .black
def kb8 : Move := ⟨(0,7),(1,7),none⟩
def qd8 : Move := ⟨(3,0),(3,7),none⟩
def next : Position := play start kb8
def finalPos : Position := play next qd8

private theorem answered : Legal start kb8 := by decide
private theorem finishes : Legal next qd8 := by decide
private theorem mated : Checkmate finalPos := by decide

private theorem only_reply (m : Move) (hm : Legal start m) : m = kb8 := by
  let f := fun m : Move => decide (m.src = kb8.src ∧ m.dst = kb8.dst ∧ m.promotion = kb8.promotion)
  have every : ChessSparseCandidates.allLegal start f = true := by decide
  obtain ⟨s,t,pr⟩ := of_decide_eq_true ((ChessSparseCandidates.allLegal_spec start f).mp every m hm)
  cases m
  simp_all [kb8]

private theorem attacking (k : Nat) (small : k < 150) : Attack .black next k :=
  .own qd8 (by decide) small finishes (.mate (by decide) mated)

theorem announced_threshold : lower .black start = 99 := by
  have win : Attack .black start 98 := by
    refine .reply rfl ⟨_,answered⟩ (by decide) ?_ ?_
    · intro m hm
      obtain rfl := only_reply m hm
      decide
    · intro m hm
      obtain rfl := only_reply m hm
      exact attacking _ (by decide)
  have stop : ¬Attack .black start 99 := by
    intro a
    cases a with
    | mate _ mat => exact mat.2 ⟨_,answered⟩
    | own m ne _ _ _ => exact ne rfl
    | reply t has clk early children =>
      have bad := early _ answered
      have eq : nextClock start kb8 99 = 100 := by decide
      omega
  have lo : ¬ lower .black start ≤ 98 := fun h => (lower_spec (by decide : 98 ≤ 150)).mp h win
  have hi := (lower_spec (by decide : 99 ≤ 150)).mpr stop
  omega

theorem automatic_threshold : lower .black next = 150 := by
  have no : ¬ Attack .black next 150 := by
    intro a
    cases a with
    | mate turn _ => revert turn; decide
    | own _ _ limit _ _ => omega
    | reply turn _ _ _ _ => revert turn; decide
  have hi := (lower_spec (by decide : 150 ≤ 150)).mpr no
  have lo : ¬ lower .black next ≤ 149 :=
    fun h => (lower_spec (by decide : 149 ≤ 150)).mp h (attacking _ (by decide))
  omega

theorem mate_threshold : lower .black finalPos = 151 := by
  have no : ¬lower .black finalPos ≤ 150 := fun h =>
    (lower_spec (by decide : 150 ≤ 150)).mp h (.mate (by decide) mated)
  have := lower_range .black finalPos
  omega

#print axioms announced_threshold
#print axioms automatic_threshold
#print axioms mate_threshold
end ChessThresholdExamples
