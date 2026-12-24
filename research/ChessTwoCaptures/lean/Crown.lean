import Layout
import NoHit
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess FirstCapture

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem atHome (d : Color) : ∀ (v : Mode) (i : Bool),
    shell d v i (ksq d) = some ⟨d,.king⟩ := by cases d <;> decide +kernel

theorem noKing {d : Color} {v : Mode} {i : Bool} {p : Position} {m : Move}
    (w : State d v i p) (l : Legal p m) : m.dst ≠ ksq d := by
  intro land
  have kin : p.board m.dst = some ⟨d,.king⟩ := by
    rw [land,← w.fit.eq _ (.inl rfl),atHome]
  have z := zone (shell_ok d v i) w.fit.eq
  have notCheck := safe (one (shell_ok d v i) w.fit) z
    (blocked_congr w.fit.eq (shell_ok d v i).2.2)
  obtain ⟨pc,e,col,_,how⟩ := l.1
  apply notCheck
  refine ⟨_,kin,m.src,pc,e,col.trans w.turn,?_⟩
  split at how
  · next pawn =>
    rw [Reaches,pawn,col]
    rcases how.1 with h|h|h
    · rw [h.2.2] at kin; contradiction
    · rw [h.2.2.2.1] at kin; contradiction
    · exact h.1
  · rcases how.2 with r|⟨_,castle⟩
    · exact r
    · have h : m.dst.2 ≠ homeRank p.turn := by
        rw [land,w.turn]; cases d <;> decide
      rcases castle with s|s <;> rw [s.2.1] at h <;> exact (h rfl).elim
end TwoCapture
