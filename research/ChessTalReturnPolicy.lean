import ChessTalReturns
import ChessTalPolicyLogic

namespace ChessTalReturnPolicy
open OMA.S_wp_first_move_advantage_in_chess ChessTalFrontier ChessTalTacticHistory ChessTalReturns
open ChessSparseCandidates ChessSafetyGraph ChessTalKristiansen ChessRestart ChessMoveDecisions ChessExecutable

set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private abbrev StopHere := Stop .black (fun g => g = g58)
private theorem first {m : Move} (hm : Legal g58.pos m) :
    m ∈ ChessTalRemaining.remaining ∨ Safe .black (g58.next m) := by
  have coverage : allLegal g58.pos (fun a => (checkOnE6 :: ChessTalRemaining.king :: ChessTalRemaining.remaining).contains a) = true := by decide +kernel
  have mem := List.contains_iff_mem.mp ((allLegal_spec ..).mp coverage m hm)
  rcases List.mem_cons.mp mem with rfl | rest
  · have eq : g58.next checkOnE6 = g59 := ChessGuardedLine.eqGame (posEq_sound (by decide)) (by decide) rfl
    exact .inr (eq.symm ▸ ChessDrawSearch.draw_nonloss black59)
  · rcases List.mem_cons.mp rest with rfl | other
    · exact .inr (ChessDrawSearch.goal_mono forcedMateAfterKf1 (by rintro _ rfl; intro eq; cases eq))
    · exact .inl other

private theorem leaf {r : Row} (m : Move) (keep : Safe .black (state r.first r.response m) ∨ (r.first,r.response,m) ∈ loops) :
    To .black StopHere 1 (state r.first r.response m) := by
  rcases keep with safe | mem
  · exact .inl (.inl safe)
  · obtain ⟨a,l,d⟩ := back _ mem
    exact .inr (Step.pick rfl l (Or.inr ⟨g58,rfl,d⟩))

theorem sufficient (wins : ∀ t ∈ known, ChessTalPolicyLogic.Won t) (captured : ∀ m ∈ captures, Safe .black (g58.next m))
    (other : ∀ r ∈ rows, ∀ m ∈ pending r, Safe .black (state r.first r.response m)) :
    Safe .white g58 ∧ Safe .black g58 := by
  refine ⟨ChessDrawSearch.draw_nonloss white58,?_⟩
  apply close (S := fun g => g = g58) ?_ (rfl : g58 = g58)
  rintro g rfl
  refine ⟨3,Step.cover (by decide) (m := checkOnE6) (by decide) ?_⟩
  intro x hx
  rcases first hx with mem | done
  · rw [← ChessTalFrontier.covers] at mem
    obtain ⟨r,rr,rfl⟩ := List.mem_map.mp mem
    by_cases cap : r.first ∈ captures
    · exact now _ (Or.inl (captured r.first cap) : StopHere _)
    · have v := valid r rr
      simp only [ChessTalFrontier.test,Bool.and_eq_true,decide_eq_true_eq] at v
      obtain ⟨⟨⟨⟨_,legal⟩,eq⟩,turn⟩,⟨⟨⟨_,_⟩,all⟩,won⟩⟩ := v
      have board := posEq_sound eq
      refine Or.inr (Step.pick rfl legal ?_)
      have nextTurn : (turnGame r).pos.turn ≠ .black := by rw [board,turn]; decide
      by_cases has : ∃ m, Legal (turnGame r).pos m
      · obtain ⟨a,la⟩ := has
        refine Or.inr (Step.cover nextTurn la ?_)
        intro m hm
        have memA := List.contains_iff_mem.mp ((allLegal_spec ..).mp all m (board ▸ hm))
        rcases List.mem_append.mp memA with wh | rest
        · have win := wins _ (List.contains_iff_mem.mp (List.all_eq_true.mp won m wh))
          exact leaf m (.inl (ChessDrawSearch.goal_mono win (by rintro _ rfl; intro h; cases h)))
        · by_cases loop : (r.first,r.response,m) ∈ loops
          · exact leaf m (.inr loop)
          · apply leaf m (.inl (other r rr m ?_))
            simpa [pending,cap,loop] using rest
      · apply now
        apply Or.inl
        by_cases chk : InCheck (turnGame r).pos.board (turnGame r).pos.turn
        · apply Guarantees.ended (.inl ⟨⟨chk,has⟩,rfl⟩)
          rw [board,turn]; simp [ChessBoundedSearch.nonloss,Color.other,winOf]
        · exact Guarantees.ended (.inr ⟨fun mat => chk mat.1,rfl,.inl ⟨chk,has⟩⟩) (draw_ok .black)
  · exact now _ (Or.inl done : StopHere _)
#print axioms sufficient
end ChessTalReturnPolicy
