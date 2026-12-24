import Geometry2

/-! Local exclusions for an enemy that enters the protected area.
Credit: @ipt01titus. -/
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessMoveDecisions

private def candidate (d : Color) (s : Square) (noN : Bool) : Prop :=
  (s.2 = homeRank d ∧ (s.1.val ≤ 2 ∨ 6 ≤ s.1.val)) ∨
  (s.2 = pawnRank d ∧ (s.1.val ≤ 1 ∨ s.1 = 7)) ∨
  (s.2 = passedRank d ∧ s.1 ≠ 0 ∧ (s.1 = 3 ∨ s.1 = 5 → noN = true))

private def needsStop (d : Color) (s : Square) : Prop :=
  s.2 = homeRank d ∨ (s.2 = passedRank d ∧ (s.1 = 2 ∨ s.1 = 4 ∨ s.1 = 6))

private def stopSquare (d : Color) (s : Square) : Square :=
  if s.2 = homeRank d then
    ((if s.1.val ≤ 2 then 3 else 5),homeRank d)
  else
    ((if s.1 = 2 then 3 else if s.1 = 6 then 5 else 4),pawnRank d)

def harmless (d : Color) (b : Board) (s : Square) (noN : Bool) : Prop :=
  candidate d s noN ∧ (needsStop d s → b (stopSquare d s) ≠ none)

instance (d : Color) (b : Board) (s : Square) (noN : Bool) :
    Decidable (harmless d b s noN) := by
  unfold harmless candidate needsStop
  infer_instance

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem innerShapes (d : Color) (noN : Bool) :
    ∀ s : Square, candidate d s noN →
      ¬ KingStep s (ksq d) ∧ ¬ PawnDiagonal d.other s (ksq d) ∧
      (KnightJump s (ksq d) → noN = true) ∧
      (needsStop d s → inside d (stopSquare d s) ∧ stopSquare d s ≠ s) ∧
      (RookLine s (ksq d) ∨ BishopLine s (ksq d) →
        needsStop d s ∧ Between s (stopSquare d s) (ksq d)) := by
  unfold candidate needsStop KingStep PawnDiagonal KnightJump RookLine BishopLine
  cases d <;> cases noN <;> decide +kernel

theorem harmless_congr {d : Color} {b c : Board} {s : Square} {noN : Bool}
    (e : ∀ x, inside d x → x ≠ s → b x = c x)
    (h : harmless d b s noN) : harmless d c s noN := by
  refine ⟨h.1,fun need => ?_⟩
  obtain ⟨ok,ne⟩ := (innerShapes d noN s h.1).2.2.2.1 need
  rw [← e _ ok ne]
  exact h.2 need

theorem notReach {d : Color} {b : Board} {s : Square} {noN : Bool}
    (h : harmless d b s noN)
    (nok : noN = true → b s ≠ some ⟨d.other,.knight⟩) :
    ∀ pc, b s = some pc → pc.color = d.other → ¬ Reaches b pc s (FirstCapture.ksq d) := by
  intro pc atS col hit
  obtain ⟨nk,np,nj,_,rays⟩ := innerShapes d noN s h.1
  have stop (ray : RookLine s (ksq d) ∨ BishopLine s (ksq d))
      (free : Clear b s (ksq d)) : False :=
    h.2 (rays ray).1 (free _ (rays ray).2)
  cases kind : pc.kind <;> rw [Reaches,kind] at hit
  · exact nk hit
  · exact stop hit.1 hit.2
  · exact stop (.inl hit.1) hit.2
  · exact stop (.inr hit.1) hit.2
  · apply nok (nj hit)
    rw [atS,← col,← kind]
  · rw [col] at hit
    exact np hit

private theorem blocked_mono {d : Color} {b c : Board}
    (lift : ∀ x, inside d x → b x ≠ none → c x ≠ none)
    (h : blocked d b) : blocked d c := by
  have pawn (f : Fin 8) := lift (f,pawnRank d) (.inr (.inl rfl))
  have step (f : Fin 8) (ne : f ≠ 0) := lift (f,passedRank d) (.inr (.inr ⟨rfl,ne⟩))
  exact ⟨h.1.imp (pawn 3) (step 2 (by decide)),
    h.2.1.imp (pawn 4) (step 4 (by decide)),
    h.2.2.imp (pawn 5) (step 6 (by decide))⟩

theorem blocked_congr {d : Color} {b c : Board}
    (e : ∀ x, inside d x → b x = c x) (h : blocked d b) : blocked d c := by
  apply blocked_mono _ h
  intro x ok
  rw [e x ok]
  exact id

theorem blocked_except {d : Color} {b c : Board} {s : Square}
    (e : ∀ x, inside d x → x ≠ s → b x = c x) (hit : c s ≠ none)
    (h : blocked d b) : blocked d c := by
  apply blocked_mono _ h
  intro x ok full
  by_cases eq : x = s
  · rw [eq]; exact hit
  · rw [← e x ok eq]; exact full

#print axioms harmless_congr
#print axioms notReach
#print axioms blocked_congr
#print axioms blocked_except
end TwoCapture
