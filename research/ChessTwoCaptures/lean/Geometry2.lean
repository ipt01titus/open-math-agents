import Base

/-! King safety with a choice of two blockers on each ray. Credit: @ipt01titus. -/
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessMoveDecisions

def blocked (d : Color) (b : Board) :=
  (b (3,pawnRank d) ≠ none ∨ b (2,passedRank d) ≠ none) ∧
  (b (4,pawnRank d) ≠ none ∨ b (4,passedRank d) ≠ none) ∧
  (b (5,pawnRank d) ≠ none ∨ b (6,passedRank d) ≠ none)

instance (d : Color) (b : Board) : Decidable (blocked d b) := by
  unfold blocked
  infer_instance

-- No attacker outside the zone can appear on the home rank. Each remaining
-- slider ray to the king crosses both designated squares on that ray.
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private theorem outerShapes (d : Color) : ∀ a : Square, ¬ inside d a →
    ¬ KnightJump a (ksq d) ∧ ¬ PawnDiagonal d.other a (ksq d) ∧
    ¬ KingStep a (ksq d) ∧
    (RookLine a (ksq d) ∨ BishopLine a (ksq d) →
      (Between a (3,pawnRank d) (ksq d) ∧ Between a (2,passedRank d) (ksq d)) ∨
      (Between a (4,pawnRank d) (ksq d) ∧ Between a (4,passedRank d) (ksq d)) ∨
      (Between a (5,pawnRank d) (ksq d) ∧ Between a (6,passedRank d) (ksq d))) := by
  unfold KnightJump PawnDiagonal KingStep RookLine BishopLine
  cases d <;> decide +kernel

private theorem outerSafe {d : Color} {b : Board} {a : Square} {pc : Piece}
    (h : blocked d b) (out : ¬ inside d a) (col : pc.color = d.other) :
    ¬ Reaches b pc a (ksq d) := by
  intro hit
  obtain ⟨nj,np,nk,rays⟩ := outerShapes d a out
  have stop (ray : RookLine a (ksq d) ∨ BishopLine a (ksq d))
      (free : Clear b a (ksq d)) : False := by
    have pair {x y : Square} (full : b x ≠ none ∨ b y ≠ none)
        (onRay : Between a x (ksq d) ∧ Between a y (ksq d)) : False :=
      full.elim (fun f => f (free _ onRay.1)) (fun f => f (free _ onRay.2))
    rcases rays ray with l | c | r
    · exact pair h.1 l
    · exact pair h.2.1 c
    · exact pair h.2.2 r
  cases kind : pc.kind <;> rw [Reaches,kind] at hit
  · exact nk hit
  · exact stop hit.1 hit.2
  · exact stop (.inl hit.1) hit.2
  · exact stop (.inr hit.1) hit.2
  · exact nj hit
  · rw [col] at hit
    exact np hit

theorem safe {d : Color} {b : Board} (k : FirstCapture.lone d b)
    (z : ∀ a pc, b a = some pc → pc.color = d.other → ¬ inside d a)
    (h : blocked d b) : ¬ InCheck b d := by
  rintro ⟨x,hx,a,pc,ha,hc,hit⟩
  rw [k x hx] at hit
  exact outerSafe h (z a pc ha hc) hc hit

theorem safeExcept {d : Color} {b : Board} {s : Square} (k : FirstCapture.lone d b)
    (z : ∀ a pc, b a = some pc → pc.color = d.other → inside d a → a = s)
    (h : blocked d b)
    (u : ∀ pc, b s = some pc → pc.color = d.other → ¬ Reaches b pc s (FirstCapture.ksq d)) :
    ¬ InCheck b d := by
  rintro ⟨x,hx,a,pc,ha,hc,hit⟩
  rw [k x hx] at hit
  by_cases localHit : inside d a
  · have eq := z a pc ha hc localHit
    subst a
    exact u pc ha hc hit
  · exact outerSafe h localHit hc hit

#print axioms safe
#print axioms safeExcept
end TwoCapture
