import ChessTalFrontier
namespace ChessTalPolicyLogic
open OMA.S_wp_first_move_advantage_in_chess ChessTalFrontier ChessTalTacticHistory ChessSparseCandidates ChessSafetyGraph ChessTalKristiansen ChessRestart
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
def Won (t : Triple) := Guarantees .black (fun o => o = .blackWins) (state t.1 t.2.1 t.2.2)
private theorem foldSafe {c g} (h : Step c (Safe c) g) : Safe c g := by
  cases h with
  | ended e ok => exact .ended e ok
  | claim live turn cl => exact .claim live turn cl (draw_ok c)
  | move m live turn l child => exact .move m live turn l child
  | reply live turn all => exact .reply live turn (fun _ => draw_ok c) all

theorem sufficient (allWon : ∀ t ∈ known, Won t) (rest : ∀ r ∈ rows, ∀ m ∈ r.rest, Safe .black (state r.first r.response m)) :
    Safe .white g58 ∧ Safe .black g58 := by
  apply ChessTalRemaining.both58_iff.mpr
  intro x mem
  rw [← ChessTalFrontier.covers] at mem
  obtain ⟨r,rr,rfl⟩ := List.mem_map.mp mem
  have v := valid r rr
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨_,legal⟩,eq⟩,turn⟩,⟨⟨⟨_,legalAnswers⟩,all⟩,won⟩⟩ := v
  have board := posEq_sound eq
  have black : (g58.next r.first).pos.turn = .black := rfl
  apply foldSafe (Step.pick black legal ?_)
  have nextTurn : (turnGame r).pos.turn ≠ .black := by rw [board,turn]; decide
  by_cases has : ∃ m, Legal (turnGame r).pos m
  · obtain ⟨a,la⟩ := has
    apply foldSafe (Step.cover nextTurn la ?_)
    intro m hm
    have memA := List.contains_iff_mem.mp ((allLegal_spec ..).mp all m (board ▸ hm))
    rcases List.mem_append.mp memA with wh | pending
    · have win := allWon _ (List.contains_iff_mem.mp (List.all_eq_true.mp won m wh))
      exact ChessDrawSearch.goal_mono win (by rintro _ rfl; intro h; cases h)
    · exact rest r rr m pending
  · by_cases chk : InCheck (turnGame r).pos.board (turnGame r).pos.turn
    · exact Guarantees.ended (.inl ⟨⟨chk,has⟩,rfl⟩) (by change ChessBoundedSearch.nonloss .black (winOf (turnGame r).pos.turn.other); rw [board,turn]; simp [ChessBoundedSearch.nonloss,Color.other,winOf])
    · exact Guarantees.ended (.inr ⟨fun mat => chk mat.1,rfl,.inl ⟨chk,has⟩⟩) (draw_ok .black)


#print axioms sufficient
end ChessTalPolicyLogic
