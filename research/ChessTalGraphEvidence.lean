import ChessTalAuditedResult
import ChessRankedCache

namespace ChessTalGraphEvidence
open OMA.S_wp_first_move_advantage_in_chess ChessTalTwoCaptures ChessTalKristiansen ChessRestart
open ChessRankedTactics ChessTacticalTree ChessSafetyGraph ChessTalShortAudit

def rowsPass (tab : Nat → Row) (size : Nat) := (List.range size).all (fun i => rowOK tab size (tab i))

def accepts (tf tc : Nat → Row) (nf nc ic : Nat) : Bool :=
  samples.all ChessTalShortAudit.test && rowsPass tf nf && rowsPass tc nc && decide (0 < nf ∧ ic < nc) &&
  posEq (tf 0).p boardF && posEq (tc ic).p boardC && decide ((tf 0).depth ≤ 17 ∧ (tc ic).depth ≤ 16)

theorem localResult {tf tc nf nc ic} (pass : accepts tf tc nf nc ic = true) :
    Win gF ∧ Win gC ∧ ((Safe .white g58 ∧ Safe .black g58) ↔ ∀ m ∈ remaining30, Safe .black (g58.next m)) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨short,pf⟩,pc⟩,bounds⟩,ef⟩,ec⟩,depths⟩ := pass
  have force {tab n} (ok : rowsPass tab n = true) (i : Nat) (bound : i < n) :
      Forced .black (tab i).depth (tab i).p :=
    ChessRankedTactics.sound (fun j hj => List.all_eq_true.mp ok j (List.mem_range.mpr hj)) i bound
  have f : Forced .black 17 boardF := posEq_sound ef ▸ weaken (force pf 0 bounds.1) depths.1
  have c : Forced .black 16 boardC := posEq_sound ec ▸ weaken (force pc ic bounds.2) depths.2
  exact ⟨winF (ChessTalAuditedResult.shortWins short) f,winC c,ChessTalAuditedResult.thirty short f c⟩
#print axioms localResult
end ChessTalGraphEvidence
