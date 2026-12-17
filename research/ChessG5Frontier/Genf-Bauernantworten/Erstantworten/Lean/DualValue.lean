import ReturnResult

/-! Incompatible Black wins at pairs of ordinary two-ply positions. -/
namespace ChessDualValue
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
open ChessRankSwap ChessClockRows ChessReturnTempo

set_option maxHeartbeats 24000000
set_option maxRecDepth 26000

variable {u : Move}

def line (a b : Move) : Game := (initial.next a).next b

theorem two (a b : Move) : distinctEarlier (line a b) := by
  unfold distinctEarlier
  rw [show (line a b).earlier = [first a,initial.pos] from rfl]
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
    or_false,List.nodup_nil,not_false_eq_true,and_true]
  intro h
  have t : (first a).turn = initial.pos.turn := congrArg Prod.snd h
  cases t

theorem winAt (a b : Move) (d : Color) :
    Guarantees d.other (fun o => o = winOf d.other) (line a b) ↔
      Attack d (cell a b) (time2 a b) := by
  rw [ChessOutcomeDuality.win_iff]
  change ¬ Safe d (line a b) ↔ _
  rw [outcome d _ (of_distinct d (two a b)),not_not]
  rfl

theorem fastWhite (f : Fin 8) (l : Legal initial.pos u) :
    WhiteWins (fast f u) ↔ FastWin f u := by
  have e := winAt u (doubleReply f) .black
  rw [directClock f l] at e
  exact e

theorem reject (f : Fin 8) (l : Legal initial.pos u) (a : BlackWins (slow f u)) :
    WhiteWins (fast f u) := by
  apply (fastWhite f l).mpr
  apply (reverseExact f l).mp
  have h := (winAt (single f) (mv u) .white).mp a
  have lx := (pair f l).2.2.2.1
  cases h with
  | mate _ m => exact (m.2 ⟨_,lx⟩).elim
  | own _ nt _ _ _ => exact (nt rfl).elim
  | reply _ _ _ _ c => exact c _ lx

theorem counter (f : Fin 8) (l : Legal initial.pos u) (a : BlackWins (fast f u)) :
    WhiteWins (slow f u) := by
  have h := (winAt u (doubleReply f) .white).mp a
  rw [directClock f l] at h
  obtain ⟨_,_,_,leg,_,_,_,_,mirror⟩ := pair f l
  have z : Attack .black (completed f u).pos 0 :=
    (ChessClockSame.attack_iff mirror).mp (attackF h)
  apply (winAt (single f) (mv u) .black).mpr
  refine Attack.own (finishPawn f) (by intro e; cases e) ?_ leg ?_
  · unfold time2
    rw [singleClock]
    exact by unfold nextClock; split <;> decide
  · unfold time2
    rw [singleClock]
    change Attack .black (completed f u).pos
      (nextClock (slow f u).pos (finishPawn f) (nextClock (first (single f)) (mv u) 0))
    rw [(pair f l).2.2.2.2.2.1]
    exact z

theorem conflict {g : Game} (w : WhiteWins g) (b : BlackWins g) : False := by
  obtain ⟨_,hw,hb⟩ := ChessClockDefense.compatible (c := .white) w b
  have bad : Outcome.whiteWins = Outcome.blackWins := hw.symm.trans hb
  cases bad

theorem safeIff (g : Game) : Safe .white g ↔ ¬ BlackWins g :=
  not_not.symm.trans (not_congr (ChessOutcomeDuality.win_iff (c := .white) (g := g))).symm

theorem pairAlternative (f : Fin 8) (l : Legal initial.pos u) :
    WhiteWins (fast f u) ∨ WhiteWins (slow f u) ∨
      (Draw (fast f u) ∧ Draw (slow f u)) := by
  by_cases p : WhiteWins (fast f u)
  · exact .inl p
  by_cases q : WhiteWins (slow f u)
  · exact .inr (.inl q)
  have k (g : Game) (no : ¬ WhiteWins g) : Safe .black g :=
    Classical.byContradiction fun h => no (white_win.mpr h)
  exact .inr (.inr ⟨⟨(safeIff _).mpr fun a => q (counter f l a),k _ p⟩,
    ⟨(safeIff _).mpr fun a => p (reject f l a),k _ q⟩⟩)

def WinningBook (book : Move → Move) :=
  ∀ a, Legal initial.pos a → Legal (first a) (book a) ∧ BlackWins (line a (book a))

theorem forbidden (f : Fin 8) (l : Legal initial.pos u) {book : Move → Move}
    (h : WinningBook book) (one : book (single f) = mv u) :
    book u ≠ doubleReply f := by
  intro twoMoves
  have a := (h _ (sl f)).2
  have b := (h _ l).2
  rw [one] at a
  rw [twoMoves] at b
  exact conflict (reject f l a) b

#print axioms winAt
#print axioms reject
#print axioms counter
#print axioms pairAlternative
#print axioms forbidden
end ChessDualValue
