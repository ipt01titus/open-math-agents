import ChessBishopEntries
namespace ChessBishopReplies
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRepairs ChessMoveDecisions ChessTacticalTree ChessSparseCandidates
private theorem live : ∀ o, ¬Ended parent o := by
  have l : Legal parent.pos e0.reply := by decide +kernel
  have t : check .white e0.length (parent.next e0.reply).pos e0.plan = true := by decide +kernel
  obtain ⟨q,path,mate⟩ := ChessTacticalTree.possible (ChessTacticalTree.sound _ _ _ _ t)
  have nondead : ¬Dead parent.pos := fun bad => bad ⟨q,path.head ⟨_,l,rfl⟩,mate⟩
  rintro o (⟨mat,_⟩ | ⟨_,_,stale | dead | repeats | late⟩)
  · exact mat.2 ⟨_,l⟩
  · exact stale.2 ⟨_,l⟩
  · exact nondead dead
  · obtain ⟨xs,sub,len,_⟩ := repeats
    have le := sub.length_le
    change xs.length ≤ 4 at le
    omega
  · change 150 ≤ 1 at late; omega

private theorem noClaim : ¬ CanClaimDraw parent := by
  have base : ChessRepetitionClock.Ready initial := ChessRepetitionClock.fresh initial.pos
  have t := legal 10 12
  have b : Legal (cell 10 12).pos bishop := by decide +kernel
  have good := ChessRepetitionClock.nextReady (ChessRepetitionClock.nextReady (ChessRepetitionClock.nextReady base t.1) t.2) b
  intro h; have z := ChessRepetitionClock.claim good h; change 7 ≤ 1 at z; omega

/-- Both the White win and White nonloss question reduce exactly to the listed remaining moves. -/
theorem exact (goal : Outcome → Prop) (good : goal .whiteWins) :
    Guarantees .white goal parent ↔ ∀ m ∈ pending, Guarantees .white goal (parent.next m) := by
  constructor
  · intro h m hm
    have l := of_decide_eq_true (List.all_eq_true.mp listCheck.2.2.2.1 m hm)
    cases h with
    | ended e _ => exact (live _ e).elim
    | claim _ ht _ _ => cases ht
    | move _ _ ht _ _ => cases ht
    | reply _ _ _ cont => exact cont m l
  · intro h
    apply Guarantees.reply live (by decide) (fun can => (noClaim can).elim)
    intro m lm
    rcases of_decide_eq_true ((allLegal_spec ..).mp listCheck.1 m lm) with hp | hs
    · exact h m hp
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
      exact ChessDrawSearch.goal_mono (winning he) (by rintro o rfl; exact good)
#print axioms winning
#print axioms exact
end ChessBishopReplies
