import MoveEffect
import Thirty

/-!
The local region consists of the defender's home rank and pawn rank, plus
files b through g of the third rank. Geometry adapted from ChessTwoCaptures
by @ipt01titus. The additional h-file exception allows an enemy at h3/h6.
-/
namespace Fortress
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessMoveDecisions

def inside (d : Color) (s : Square) := s.2 = homeRank d ∨ s.2 = pawnRank d ∨
    (s.2 = passedRank d ∧ s.1 ≠ 0 ∧ s.1 ≠ 7)
instance (d : Color) (s : Square) : Decidable (inside d s) := by unfold inside; infer_instance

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

abbrev home (d : Color) (f : Fin 8) : Square := (f,homeRank d)
abbrev row (d : Color) (f : Fin 8) : Square := (f,pawnRank d)
abbrev third (d : Color) (f : Fin 8) : Square := (f,passedRank d)
def put (b : Board) (a s : Square) (pc : Piece) : Board :=
  Function.update (Function.update b a none) s (some pc)

def localEq (d : Color) (b c : Board) := ∀ x, inside d x → b x = c x
instance (d : Color) (b c : Board) : Decidable (localEq d b c) := by unfold localEq; infer_instance
def away (d : Color) (b : Board) := ∀ x, ¬ inside d x → (b x).map Piece.color ≠ some d
def ok (d : Color) (b : Board) :=
  (∀ x, inside d x → (b x).map Piece.color ≠ some d.other) ∧
  (∀ x, b x = some ⟨d,.king⟩ → x = ksq d) ∧ blocked d b

instance (d : Color) (b : Board) : Decidable (ok d b) := by unfold ok; infer_instance

structure Fits (d : Color) (b c : Board) : Prop where
  eq : localEq d b c
  remote : away d c

theorem near_of {d : Color} {x : Square} (h : inside d x) : near d x := by
  rcases h with a|a|a
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr a.1)

theorem zone {d : Color} {b c : Board} (o : ok d b) (e : localEq d b c) :
    ∀ x pc, c x = some pc → pc.color = d.other → ¬ inside d x := by
  intro x pc eq col h
  exact o.1 x h (by rw [e x h,eq,Option.map_some,col])

theorem one {d : Color} {b c : Board} (o : ok d b) (h : Fits d b c) : lone d c := by
  intro x e
  by_cases a : inside d x
  · exact o.2.1 x ((h.eq _ a).trans e)
  exact (h.remote x a (by rw [e]; rfl)).elim

structure Hit (d : Color) (b : Board) (p : Position) (s : Square) : Prop where
  turn : p.turn = d
  here : inside d s
  same : ∀ x, inside d x → x ≠ s → b x = p.board x
  remote : away d p.board
  enemy : ∃ pc, p.board s = some pc ∧ pc.color = d.other
  king : FirstCapture.lone d p.board

private def candidate (d : Color) (s : Square) (noN : Bool) : Prop :=
  (s.2 = homeRank d ∧ (s.1.val ≤ 1 ∨ 6 ≤ s.1.val)) ∨
  (s.2 = pawnRank d ∧ (s.1.val ≤ 1 ∨ s.1 = 7)) ∨
  (s.2 = passedRank d ∧ s.1 ≠ 0 ∧ s.1 ≠ 7 ∧ (s.1 = 3 ∨ s.1 = 5 → noN = true))

private def needsStop (d : Color) (s : Square) : Prop :=
  s.2 = homeRank d ∨ (s.2 = passedRank d ∧ (s.1 = 2 ∨ s.1 = 4 ∨ s.1 = 6))

private def stopSquare (d : Color) (s : Square) : Square :=
  if s.2 = homeRank d then
    ((if s.1.val ≤ 1 then 2 else 5),homeRank d)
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
  have step (f : Fin 8) (ne : f ≠ 0) (nh : f ≠ 7) := lift (f,passedRank d) (.inr (.inr ⟨rfl,ne,nh⟩))
  exact ⟨h.1.imp (pawn 3) (step 2 (by decide) (by decide)),
    h.2.1.imp (pawn 4) (step 4 (by decide) (by decide)),
    h.2.2.imp (pawn 5) (step 6 (by decide) (by decide))⟩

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


end Fortress
