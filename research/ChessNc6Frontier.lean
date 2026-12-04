import ChessNc6Outcome
import ChessNc6Tree

namespace ChessNc6Frontier
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessE5Line ChessE5RestartCut
open ChessCheckingMate ChessMateHorizon ChessMoveDecisions ChessExecutable ChessNc6Outcome

set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem reached : ChessPawnRoomLine.Played initial 14 branch := by
  apply ChessGuardedLine.joinPlay (i := 9) (j := 5) ChessFifthMoveFrontier.real_game
  apply ChessPawnRoomLine.Played.move m10 live9 legal10
  rw [next10]
  apply ChessPawnRoomLine.Played.move m11 live10 legal11
  rw [next11]
  apply ChessPawnRoomLine.Played.move m12 live11 legal12
  rw [next12]
  apply ChessPawnRoomLine.Played.move m13 live12 legal13
  rw [next13]
  apply ChessPawnRoomLine.Played.move nc6 live13 (by decide)
  exact .stop _

/-- After 7...Nc6, 8.Qxc7+ forces mate by White's seventeenth move. -/
theorem actual_mate : Within 19 branch := win_of_tree ChessNc6Mate.w2364

theorem winning : Wins branch := actual_mate.wins

private theorem nc_safe : Safe .white branch := by
  apply ChessDrawSearch.goal_mono winning
  rintro o rfl
  simp [ChessBoundedSearch.nonloss,winOf,Color.other]

def remaining18 := first19.filter (fun m => decide (m ≠ nc6))
def jointFirst17 := first18.filter (fun m => decide (m ≠ nc6))

theorem counts : remaining18.length = 18 ∧ remaining18.Nodup ∧ jointFirst17.length = 17 ∧
    jointFirst17.Nodup := by decide

private theorem in18 {m : Move} : m ∈ remaining18 ↔ m ∈ first19 ∧ m ≠ nc6 := by
  simp [remaining18]

theorem eighteen : Safe .white g13 ↔ ∀ m ∈ remaining18, Safe .white (g13.next m) := by
  rw [nineteen]
  constructor
  · intro h m hm
    exact h m (in18.mp hm).1
  · intro h m hm
    by_cases eq : m = nc6
    · subst m
      exact nc_safe
    · exact h m (in18.mpr ⟨hm,eq⟩)

theorem jointly : (Safe .white g13 ∧ Safe .white g15) ↔
    (∀ m ∈ jointFirst17, Safe .white (g13.next m)) ∧ (∀ m ∈ other22, Safe .white (g15.next m)) := by
  rw [joint]
  apply and_congr_left
  intro _
  constructor
  · intro h m hm
    exact h m (List.mem_filter.mp hm).1
  · intro h m hm
    by_cases eq : m = nc6
    · subst m
      exact nc_safe
    · exact h m (List.mem_filter.mpr ⟨hm,decide_eq_true eq⟩)

theorem rook_eighteen (exits : ∀ m ∈ remaining18, Safe .white ((g13.next m).next ChessE5Rook.takeRook)) :
    Safe .white g10 := by
  have safe13 : Safe .white g13 := eighteen.mpr (by
    intro m hm
    have mem := (in18.mp hm).1
    have legal : Legal p13 m := (ChessE5Rook.reply_iff m).mpr (List.mem_filter.mp mem).1
    obtain ⟨live,_,_,take,_,_⟩ := ChessE5Rook.free_rook m legal
    exact .move _ live rfl take (exits m hm))
  apply Guarantees.move m11 live10 rfl legal11
  rw [next11]
  apply Guarantees.reply live11 (by decide) (fun _ => draw_ok .white)
  intro k hk
  obtain rfl := only12 k hk
  rw [next12]
  apply Guarantees.move m13 live12 rfl legal13
  rw [next13]
  exact safe13

#print axioms reached
#print axioms actual_mate
#print axioms eighteen
#print axioms jointly
#print axioms rook_eighteen
end ChessNc6Frontier
