import ChessFifthMoveF6
import ChessFifthMoveHistory
import ChessDrawSearch

/-! From the real position after 5.Nxd2, 13 of the 20 legal replies give
White a forced win. The other seven are the only remaining obligations
for a full White win at that position. -/
namespace ChessFifthMoveFrontier
open OMA.S_wp_first_move_advantage_in_chess ChessCheckingMate ChessMoveDecisions ChessExecutable
open ChessFifthMoveBranches
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def remaining : List Move := [b8a6,b8c6,b8d7,e7e5,e7e6,e8d8,f7f5]
def won : List Move := [a7a5,a7a6,b7b5,b7b6,c7c5,c7c6,f7f6,g7g5,g7g6,g8f6,g8h6,h7h5,h7h6]

theorem counts : won.length = 13 ∧ remaining.length = 7 ∧
    (won ++ remaining).Nodup := by decide

theorem partition (m : Move) : Legal position m ↔ m ∈ won ∨ m ∈ remaining := by
  rw [legal_iff]
  constructor
  · intro hm
    have ok : allReplies.all (fun a => decide (a ∈ won ∨ a ∈ remaining)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp ok m hm)
  · intro hm
    have ok : (won ++ remaining).all (fun a => decide (a ∈ allReplies)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp ok m (List.mem_append.mpr hm))

theorem shorter_bounds {m : Move} (hm : m ∈ won) :
    ChessMateHorizon.Within (if m = f7f6 then 11 else 1) (game.next m) := by
  simp only [won,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ChessFifthMoveQuick.within_a7a5
  · exact ChessFifthMoveQuick.within_a7a6
  · exact ChessFifthMoveQuick.within_b7b5
  · exact ChessFifthMoveQuick.within_b7b6
  · exact ChessFifthMoveQuick.within_c7c5
  · exact ChessFifthMoveQuick.within_c7c6
  · exact ChessFifthMoveF6.within_f7f6
  · exact ChessFifthMoveQuick.within_g7g5
  · exact ChessFifthMoveQuick.within_g7g6
  · exact ChessFifthMoveQuick.within_g8f6
  · exact ChessFifthMoveQuick.within_g8h6
  · exact ChessFifthMoveQuick.within_h7h5
  · exact ChessFifthMoveQuick.within_h7h6

theorem chosen_wins {m : Move} (hm : m ∈ won) : Wins (game.next m) := (shorter_bounds hm).wins

theorem live9 : ∀ o, ¬ Ended game o :=
  live (m := g7g5) (by decide) ChessFifthMoveQuick.mating_play (by decide) (by decide)

/-- The outstanding Black replies are Na6, Nc6, Nd7, e5, e6, Kd8 and f5. -/
theorem seven_remaining : Wins game ↔ ∀ m ∈ remaining, Wins (game.next m) := by
  constructor
  · intro w m mem
    cases w with
    | ended ended _ => exact (live9 _ ended).elim
    | claim _ turn _ _ => exact (by decide : game.pos.turn ≠ .white) turn |>.elim
    | move _ _ turn _ _ => exact (by decide : game.pos.turn ≠ .white) turn |>.elim
    | reply _ _ _ all => exact all m ((partition m).mpr (.inr mem))
  · intro h
    apply win_reply (m := g7g5) rfl (by decide) ChessFifthMoveQuick.mating_play (by decide) (by decide)
    intro m hm
    rcases (partition m).mp hm with w | rest
    · exact chosen_wins w
    · exact h m rest

/-- The White non-loss goal in the original problem reduces to the very
same seven replies at this nine-ply position. -/
theorem white_nonloss_seven_remaining :
    Guarantees .white (fun o => o ≠ .blackWins) game ↔
    ∀ m ∈ remaining, Guarantees .white (fun o => o ≠ .blackWins) (game.next m) := by
  constructor
  · intro w m mem
    cases w with
    | ended ended _ => exact (live9 _ ended).elim
    | claim _ turn _ _ => exact ((by decide : game.pos.turn ≠ .white) turn).elim
    | move _ _ turn _ _ => exact ((by decide : game.pos.turn ≠ .white) turn).elim
    | reply _ _ _ all => exact all m ((partition m).mpr (.inr mem))
  · intro h
    apply Guarantees.reply live9 (by decide) (fun _ eq => by cases eq)
    intro m hm
    rcases (partition m).mp hm with win | other
    · apply ChessDrawSearch.goal_mono (chosen_wins win)
      rintro o rfl eq
      cases eq
    · exact h m other

/-- Black can avoid losing at this position exactly when one of the seven
remaining replies can do so. Move-announced claims are included. -/
theorem black_seven_remaining : Guarantees .black (fun o => o ≠ .whiteWins) game ↔
    ∃ m ∈ remaining, Guarantees .black (fun o => o ≠ .whiteWins) (game.next m) := by
  constructor
  · intro h
    cases h with
    | ended ended _ => exact (live9 _ ended).elim
    | claim _ _ cl _ => exact (no_claim (g := game) (by decide) (by decide) cl).elim
    | move m _ _ legal child =>
      rcases (partition m).mp legal with won | rem
      · exact ((shorter_bounds won).excludes_black child).elim
      · exact ⟨m,rem,child⟩
    | reply _ wrong _ _ => exact (wrong rfl).elim
  · rintro ⟨m,mem,child⟩
    exact .move m live9 rfl ((partition m).mpr (.inr mem)) child

theorem real_game : ChessPawnRoomLine.Played initial 9 game := ChessFifthMoveHistory.real_game

theorem published_choice_loses : Wins ChessPawnRoomLine.g10 := ChessFifthMoveHistory.published_choice_loses

#print axioms real_game
#print axioms shorter_bounds
#print axioms seven_remaining
#print axioms black_seven_remaining
#print axioms white_nonloss_seven_remaining
#print axioms published_choice_loses
end ChessFifthMoveFrontier
