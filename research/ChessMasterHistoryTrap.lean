import ChessMasterWeiClaim
import ChessMasterWeiGame
import ChessClockDefense
import ChessRestart

namespace ChessMasterHistoryTrap
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessMasterWei ChessRestart ChessHistoryDominance
def d4 : Move := ⟨(3,2),(3,3),none⟩
private def qd4 := ChessDefenseAdvance.packed 0xa007c00060009000000000000001002000000000000000000000000000 .black false false false false none
private def afterd4 : Game := ⟨qd4,40,p216 :: g216.earlier⟩
private theorem nextd4 : g216.next d4 = afterd4 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
private theorem repd4 : Repeated 3 afterd4 := by
  refine ⟨[qd4,qd4,qd4],?_,rfl,?_⟩
  · exact (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))))))))))))))))
  · intro q h; simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; subst q; exact ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
theorem claimd4 : Repeated 3 (g216.next d4) := nextd4 ▸ repd4
theorem drawd4 : Guarantees .black (fun o => o = .draw) (g216.next d4) := by
  rw [nextd4]
  exact force_claim (m := ⟨(1,7),(2,6),none⟩) rfl (by decide) (.inl repd4)
def c3 : Move := ⟨(3,2),(2,2),none⟩
private def qc3 := ChessDefenseAdvance.packed 0xa007c00060009000000000000001000000000002000000000000000000 .black false false false false none
private def afterc3 : Game := ⟨qc3,40,p216 :: g216.earlier⟩
private theorem nextc3 : g216.next c3 = afterc3 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
private theorem repc3 : Repeated 3 afterc3 := by
  refine ⟨[qc3,qc3,qc3],?_,rfl,?_⟩
  · exact (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))))))))
  · intro q h; simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; subst q; exact ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
theorem claimc3 : Repeated 3 (g216.next c3) := nextc3 ▸ repc3
theorem drawc3 : Guarantees .black (fun o => o = .draw) (g216.next c3) := by
  rw [nextc3]
  exact force_claim (m := ⟨(1,7),(2,6),none⟩) rfl (by decide) (.inl repc3)

theorem neither_wins {m : Move} (hm : m = d4 ∨ m = c3) :
    ¬ Guarantees .white (fun o => o = .whiteWins) (g216.next m) := by
  intro wins
  have drawn : Guarantees .black (fun o => o = .draw) (g216.next m) := hm.elim (fun h => h ▸ drawd4) (fun h => h ▸ drawc3)
  obtain ⟨o,win,draw⟩ := ChessClockDefense.compatible (c := .white) wins drawn
  cases win
  cases draw

private theorem to_safe {c g} (h : Guarantees c (fun o => o = .draw) g) : Safe c g := by
  apply ChessDrawSearch.goal_mono h
  rintro o rfl
  exact draw_ok c

def remainder : List Move := [⟨(3,2),(1,0),none⟩,⟨(3,2),(3,0),none⟩,⟨(3,2),(2,1),none⟩,⟨(3,2),(3,1),none⟩,⟨(3,2),(4,1),none⟩,⟨(3,2),(0,2),none⟩,⟨(3,2),(1,2),none⟩,⟨(3,2),(4,2),none⟩,⟨(3,2),(7,2),none⟩,⟨(3,2),(2,3),none⟩,⟨(3,2),(4,3),none⟩,⟨(3,2),(1,4),none⟩,⟨(3,2),(3,4),none⟩,⟨(3,2),(3,6),none⟩,⟨(3,2),(3,7),none⟩,⟨(6,3),(7,2),none⟩,⟨(6,3),(7,3),none⟩,⟨(6,3),(6,4),none⟩,⟨(6,3),(7,4),none⟩,⟨(3,2),(5,0),none⟩,⟨(3,2),(5,2),none⟩,⟨(3,2),(6,2),none⟩,⟨(3,2),(5,4),none⟩,⟨(3,2),(0,5),none⟩,⟨(3,2),(3,5),none⟩,⟨(3,2),(6,5),none⟩,⟨(3,2),(7,6),none⟩]

theorem counts : remainder.Nodup ∧ remainder.length = 27 ∧ d4 ∉ remainder ∧ c3 ∉ remainder := by decide

/-- External tablebase WDL facts for the remaining 27 successors are explicit premises. -/
theorem conditional_draw
    (remaining : ∀ m ∈ remainder, Safe .black (fresh (play g216.pos m))) :
    Safe .white g216 ∧ Safe .black g216 := by
  refine ⟨to_safe draw216,?_⟩
  have turn : g216.pos.turn ≠ Color.black := by decide
  have active : ∀ o, ¬ Ended g216 o := by
    apply ChessGuardedLine.live_of (g := g216) (m := d4) (by decide) (fun h => h can216)
    · apply ChessMasterReplay.no_five (a := (3,2)) (b := (6,2))
      decide +kernel
    · decide
  apply Guarantees.reply active turn (fun _ => draw_ok .black)
  intro m hm
  have take := ChessFifthMoveBranches.covers (ms := d4 :: c3 :: remainder) (by decide) hm
  rcases List.mem_cons.mp take with rfl | rest
  · exact to_safe drawd4
  rcases List.mem_cons.mp rest with rfl | other
  · exact to_safe drawc3
  exact (dominates_fresh (g216.next m)).nonloss .black (remaining m other)

#print axioms neither_wins
#print axioms conditional_draw
end ChessMasterHistoryTrap
