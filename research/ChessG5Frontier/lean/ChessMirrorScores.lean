import ChessMirroredPrefixes
namespace ChessMirroredPrefixes
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRepairs ChessRestart ChessBoundedSearch ChessPawnScores
open ChessDecisivePrefixes

private theorem whiteFollows {g : Game} {r : Move} (t : g.pos.turn = .black)
    (early : g.earlier.length < 4) (clock : g.clock < 150) (l : Legal g.pos r)
    (safe : Safe .white g) : Safe .white (g.next r) := by
  cases safe with
  | ended fin _ =>
    rcases fin with ⟨mate,_⟩ | ⟨_,_,stale | dead | repeats | late⟩
    · exact (mate.2 ⟨r,l⟩).elim
    · exact (stale.2 ⟨r,l⟩).elim
    · have child := ((ChessBishopRetro.dead_iff _).mp dead).2 r l
      exact ChessDrawSearch.goal_mono (ChessBishopRetro.dead_draw .white (g := g.next r) child)
        (by rintro o rfl; simp [nonloss,winOf,Color.other])
    · obtain ⟨xs,sub,len,_⟩ := repeats
      have bound := sub.length_le
      simp only [List.length_cons] at bound
      omega
    · omega
  | claim _ player _ _ => simp [t] at player
  | move _ _ player _ _ => simp [t] at player
  | reply _ _ _ all => exact all r l

private theorem earlyClock (p : Prefix) : (game p).clock < 150 := by
  have zero : ∀ (i : Opening) (f : File), (cell i (d f)).clock = 0 := by decide +kernel
  change (if _ then 0 else (cell p.first (d p.file)).clock + 1) < 150
  split <;> simp [zero]

private theorem fromWhiteChild {e : Example} (h : check e = true) (child : Safe .white ((game e.right).next e.reply)) : Safe .black (game e.left) := by
  obtain ⟨legs,eq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ll,lz,rl,reply,rz⟩ := of_decide_eq_true legs
  have past (p : Prefix) : ChessIrreversible.Past (before p) :=
    ChessIrreversible.past_next (ChessIrreversible.past_next ChessIrreversible.initial_past (legal p.first (d p.file)).1)
      (legal p.first (d p.file)).2
  have clean : Safe .white ⟨((game e.right).next e.reply).pos,0,[]⟩ :=
    (ChessClockRoot.fresh .white _ 0).mpr ((ChessClockRoot.after_reset (ChessIrreversible.past_next (past e.right) rl) reply rz .white).mp child)
  rw [ChessSafetyGraph.posEq_sound eq] at clean
  have sw : Safe .black ⟨(game e.left).pos,0,[]⟩ := (ChessRankSwap.freshSwap .black _ 0).mp clean
  exact (ChessClockRoot.after_reset (past e.left) ll lz .black).mpr ((ChessClockRoot.fresh .black _ 0).mp sw)

theorem backTransfer {e : Example} (h : check e = true) (safe : Safe .white (game e.right)) : Safe .black (game e.left) := by
  obtain ⟨legs,_⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,_,_,reply,_⟩ := of_decide_eq_true legs
  exact fromWhiteChild h (whiteFollows (g := game e.right) (r := e.reply) rfl (by change 3 < 4; decide) (earlyClock e.right) reply safe)

theorem winsAfterReply {e : Example} (h : check e = true) (win : WhiteWins (game e.left)) :
    Guarantees .black (fun o => o = .blackWins) ((game e.right).next e.reply) := by
  apply (ChessOutcomeDuality.win_iff (c := .white)).mpr
  exact fun safe => (ChessOutcomeDuality.win_iff (c := .black)).mp win (fromWhiteChild h safe)

theorem winChangesColour {e : Example} (h : check e = true) (win : WhiteWins (game e.left)) :
    Guarantees .black (fun o => o = .blackWins) (game e.right) := by
  apply (ChessOutcomeDuality.win_iff (c := .white)).mpr
  exact fun safe => (ChessOutcomeDuality.win_iff (c := .black)).mp win (backTransfer h safe)

theorem scoreBound {e : Example} (h : check e = true) :
    points (game e.left) + points (game e.right) ≤ 2 := by
  classical
  have a := transfer h
  have b := backTransfer h
  by_cases aw : Safe .white (game e.left) <;> by_cases ab : Safe .black (game e.left) <;>
    by_cases bw : Safe .white (game e.right) <;> by_cases bb : Safe .black (game e.right) <;>
    simp_all [points]

theorem scandinavianWinReverse (h : WhiteWins (game scandinavian.left)) :
    Guarantees .black (fun o => o = .blackWins) (game scandinavian.right) :=
  winChangesColour (by decide +kernel : check scandinavian = true) h

#print axioms winsAfterReply
#print axioms scandinavianWinReverse
#print axioms backTransfer
#print axioms winChangesColour
#print axioms scoreBound
end ChessMirroredPrefixes
