import ChessTalKristiansenChoices
import ChessDrawSearch

namespace ChessTalRemaining
open OMA.S_wp_first_move_advantage_in_chess ChessTalKristiansen ChessMoveDecisions ChessExecutable
open ChessRestart (Safe)
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def king : Move := ⟨(6,0),(5,0),none⟩
def remaining := alternatives.filter (fun m => decide (m ≠ king))

theorem count : remaining.Nodup ∧ remaining.length = 32 := by decide

private theorem legal_iff (m : Move) : Legal g58.pos m ↔ m ∈ checkOnE6 :: alternatives := by
  constructor
  · intro hm
    have check : ChessSparseCandidates.allLegal g58.pos (fun x => (checkOnE6::alternatives).contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp ((ChessSparseCandidates.allLegal_spec ..).mp check m hm)
  · intro mem
    have check : (checkOnE6::alternatives).all (fun x => decide (Legal g58.pos x)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check m mem)

private theorem active : ∀ o, ¬ Ended g58 o := by
  rcases classify king (by decide) with eq | ⟨_,_,path,_⟩
  · exact False.elim ((by decide : king ≠ checkOnE6) eq)
  · cases path with
    | move m live _ _ => exact live

private theorem black_if {m : Move} (hm : Legal g58.pos m)
    (openMoves : ∀ a ∈ remaining, Safe .black (g58.next a)) : Safe .black (g58.next m) := by
  rcases List.mem_cons.mp ((legal_iff m).mp hm) with rfl | alt
  · have eq : g58.next checkOnE6 = g59 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
    rw [eq]
    exact ChessDrawSearch.draw_nonloss black59
  · by_cases eq : m = king
    · subst m
      exact ChessDrawSearch.goal_mono forcedMateAfterKf1 (by rintro _ rfl; intro impossible; cases impossible)
    · exact openMoves m (List.mem_filter.mpr ⟨alt,decide_eq_true eq⟩)

/-- The two-colour initial-position formula one ply before the verified draw,
reduced exactly to these 32 Black nonloss obligations. -/
theorem both58_iff :
    (Safe .white g58 ∧ Safe .black g58) ↔ ∀ m ∈ remaining, Safe .black (g58.next m) := by
  constructor
  · rintro ⟨_,black⟩ m mem
    have legal := (legal_iff m).mpr (List.mem_cons_of_mem _ (List.mem_filter.mp mem).1)
    cases black with
    | ended fin _ => exact (active _ fin).elim
    | claim _ turn _ _ => contradiction
    | move _ _ turn _ _ => contradiction
    | reply _ _ _ all => exact all m legal
  · intro openMoves
    exact ⟨ChessDrawSearch.draw_nonloss white58,
      Guarantees.reply active (by decide) (fun _ => ChessRestart.draw_ok _) (fun _ l => black_if l openMoves)⟩

#print axioms count
#print axioms both58_iff
end ChessTalRemaining
