import ReturnValue

/-! Compare both winning predicates with the real beginning of the game.
    All pairs here start from the real initial history, unless explicitly qualified. -/
namespace ChessReturnValue
open OMA.S_wp_first_move_advantage_in_chess ChessClockRows ChessClockAttack ChessCastleTrade
open ChessReturnClaims ChessRestart ChessIrreversible ChessBoundedSearch ChessKnightExcursion
open ChessMoveDecisions ChessSingleVisits ChessSparseCandidates

set_option maxHeartbeats 24000000
set_option maxRecDepth 32000

variable {g : Game}

theorem whiteBridge (s : Screen g) : WhiteWins initial ↔ WhiteWins g ∨ KnightWin := by
  rw [whiteRoot,winExactly,whiteIff s]

theorem blackProbe (s : Screen g) : BlackWins g ↔ BlackWins (Shift 98) := by
  rw [blackIff s,show BlackWins (Shift 98) ↔ Root .white 98 from
    (wins (d := .white) (k := 98)).symm,blackLate (by decide) (by decide)]

theorem blackBridge (s : Screen g) :
    BlackWins initial ↔ BlackWins g ∨ (PawnLoss ∧ KnightGap) := by
  rw [← lostBlackWin, ← blackProbe s]
  constructor
  · intro h
    by_cases t : BlackWins g
    · exact .inl t
    · exact .inr ⟨h,t⟩
  · rintro (t|⟨t,_⟩)
    · obtain ⟨p,h⟩ := (blackIff s).mp t
      exact blackRoot.mpr ⟨p,fun ⟨u,a,no,_⟩ => no (h u a)⟩
    · exact t

theorem transfer (s : Screen g) :
    (WhiteWins g → WhiteWins initial) ∧ (BlackWins g → BlackWins initial) :=
  ⟨fun h => (whiteBridge s).mpr (.inl h),fun h => (blackBridge s).mpr (.inl h)⟩

theorem draw_iff (z : Game) : Draw z ↔ ¬ WhiteWins z ∧ ¬ BlackWins z := by
  have b : BlackWins z ↔ ¬ Safe .white z := ChessOutcomeDuality.win_iff (c := .white)
  rw [Draw,b,white_win,not_not,not_not,and_comm]

theorem reduction (s : Screen g) :
    (Guarantees .white (fun o => o ≠ .blackWins) initial ∧
     Guarantees .black (fun o => o ≠ .whiteWins) initial) ↔
    Draw g ∧ ¬ KnightWin ∧ ¬ (PawnLoss ∧ KnightGap) := by
  change Draw initial ↔ _
  rw [draw_iff,draw_iff,whiteBridge s,blackBridge s,not_or,not_or]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

theorem sameValue {h : Game} (s : Screen g) (t : Screen h) :
    (WhiteWins g ↔ WhiteWins h) ∧ (BlackWins g ↔ BlackWins h) ∧ (Draw g ↔ Draw h) := by
  rw [draw_iff,draw_iff,whiteIff s,whiteIff t,blackIff s,blackIff t]
  simp

theorem twoValue {u v : Move} (a : u ∈ wn) (b : v ∈ bn) (d : Color) :
    Safe d (duet initial u v) ↔ ¬ Attack d (cell u v) 2 := by
  have test : wn.all (fun x => bn.all (fun y =>
      decide (distinctEarlier (duet initial x y) ∧ (duet initial x y).clock = 2))) = true := by
    decide +kernel
  have h : distinctEarlier (duet initial u v) ∧ (duet initial u v).clock = 2 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test u a) v b)
  rw [outcome d _ (of_distinct d h.1),h.2]
  rfl

#print axioms transfer
#print axioms reduction
#print axioms sameValue
#print axioms twoValue
end ChessReturnValue
