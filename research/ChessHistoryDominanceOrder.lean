import ChessHistorySignature

namespace ChessHistoryDominanceOrder
open OMA.S_wp_first_move_advantage_in_chess ChessHistorySignature ChessRepeatGuard

theorem fewer_blocks {A B : Position → Prop} (subset : ∀ p, A p → B p)
    {c p k} (a : Attack B c p k) : Attack A c p k := by
  induction a with
  | mate t mate => exact .mate t mate
  | own m t lim hm clear _ next => exact .own m t lim hm (fun h => clear (subset _ h)) next
  | reply t has lim early clear _ next =>
    exact .reply t has lim early (fun m hm h => clear m hm (subset _ h)) next

/-- Order valuations by the clock and the inclusion of old repeated positions. -/
theorem transfer {g h : Game} (gp : PlayedPast g) (hp : PlayedPast h)
    (board : Same g.pos h.pos) (clock : g.clock ≤ h.clock)
    (seen : ∀ p, twice g p → twice h p) (five : Repeated 5 g → Repeated 5 h)
    (c : Color) (safe : ChessRestart.Safe c g) : ChessRestart.Safe c h := by
  apply (exact_value c h hp).mpr
  rcases (exact_value c g gp).mp safe with no | auto | ⟨turn,claim⟩
  · apply Or.inl
    intro attack
    exact no ((attack_iff board).mpr (fewer_blocks seen (attack.mono _ clock)))
  · exact .inr (.inl (five auto))
  · apply Or.inr ∘ Or.inr
    refine ⟨board.2.1.symm.trans turn,?_⟩
    have old := seen g.pos claim
    unfold twice at old ⊢
    rwa [← visits_same board h.earlier]

/-- Every harder fresh board with an equal or smaller clock supplies a sufficient certificate
for an arbitrary history at an equivalent board. No history assumption on the latter is needed. -/
theorem from_fresh {p : Position} {k : Nat} {g : Game} (board : Same p g.pos) (clock : k ≤ g.clock)
    (c : Color) (safe : ChessRestart.Safe c ⟨p,k,[]⟩) : ChessRestart.Safe c g := by
  apply ChessClockDefense.safe_of_not_attack
  intro a
  exact (ChessClockRoot.fresh c p k).mp safe ((ChessClockSame.attack_iff board).mpr (a.mono _ clock))

#print axioms transfer
#print axioms from_fresh
end ChessHistoryDominanceOrder
