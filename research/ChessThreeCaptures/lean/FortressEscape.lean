import FortressBase

/-!
The four entries c2, f2, g2 and f3 can require a king move at the final
capture. If the entering piece actually checks on e1, the same piece
cannot also cover d1. The proof uses the mirrored squares for Black.
The outer-ray argument adapts FortressBase to the king's new square.
-/

namespace Fortress
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessMoveDecisions

private def refuge (d : Color) : Square := (3,homeRank d)

private def candidateD (d : Color) (s : Square) :=
  s = (2,pawnRank d) ∨ s = (5,pawnRank d) ∨ s = (6,pawnRank d) ∨
  s = (5,passedRank d)

private def sheltered (d : Color) (b : Board) :=
  (b (2,pawnRank d) ≠ none ∨ b (1,passedRank d) ≠ none) ∧
  (b (3,pawnRank d) ≠ none ∨ b (3,passedRank d) ≠ none) ∧
  (b (4,pawnRank d) ≠ none ∨ b (5,passedRank d) ≠ none)

def canEscape (d : Color) (b : Board) (s : Square) : Prop :=
  candidateD d s ∧ b (refuge d) = none ∧ sheltered d b

instance (d : Color) (b : Board) (s : Square) : Decidable (canEscape d b s) := by
  unfold canEscape candidateD sheltered
  infer_instance

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private theorem outerD (d : Color) : ∀ a : Square, ¬ inside d a →
    ¬ KnightJump a (refuge d) ∧ ¬ PawnDiagonal d.other a (refuge d) ∧
    ¬ KingStep a (refuge d) ∧
    (RookLine a (refuge d) ∨ BishopLine a (refuge d) →
      (Between a (2,pawnRank d) (refuge d) ∧ Between a (1,passedRank d) (refuge d)) ∨
      (Between a (3,pawnRank d) (refuge d) ∧ Between a (3,passedRank d) (refuge d)) ∨
      (Between a (4,pawnRank d) (refuge d) ∧ Between a (5,passedRank d) (refuge d))) := by
  unfold KnightJump PawnDiagonal KingStep RookLine BishopLine
  cases d <;> decide +kernel

private theorem outerSafeD {d : Color} {b : Board} {a : Square} {pc : Piece}
    (h : sheltered d b) (out : ¬ inside d a) (col : pc.color = d.other) :
    ¬ Reaches b pc a (refuge d) := by
  intro hit
  obtain ⟨nj,np,nk,rays⟩ := outerD d a out
  have stop (ray : RookLine a (refuge d) ∨ BishopLine a (refuge d))
      (free : Clear b a (refuge d)) : False := by
    have pair {x y : Square} (full : b x ≠ none ∨ b y ≠ none)
        (onRay : Between a x (refuge d) ∧ Between a y (refuge d)) : False :=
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

private theorem disjointD (d : Color) : ∀ s : Square, candidateD d s →
    refuge d ≠ s ∧
    (KnightJump s (ksq d) → ¬ KnightJump s (refuge d)) ∧
    (PawnDiagonal d.other s (ksq d) → ¬ PawnDiagonal d.other s (refuge d)) ∧
    (KingStep s (ksq d) → ¬ KingStep s (refuge d)) ∧
    (RookLine s (ksq d) ∨ BishopLine s (ksq d) →
      ¬ (RookLine s (refuge d) ∨ BishopLine s (refuge d))) := by
  intro s src
  rcases src with rfl | rfl | rfl | rfl <;>
    unfold KnightJump PawnDiagonal KingStep RookLine BishopLine <;>
    cases d <;> decide +kernel

private theorem disjointReach {d : Color} {s : Square} {b c : Board} {pc : Piece}
    (a : candidateD d s) (col : pc.color = d.other)
    (u : Reaches b pc s (ksq d)) : ¬ Reaches c pc s (refuge d) := by
  intro v
  obtain ⟨_,nj,np,nk,nl⟩ := disjointD d s a
  cases kind : pc.kind <;> rw [Reaches,kind] at u v
  · exact nk u v
  · exact nl u.1 v.1
  · exact nl (.inl u.1) (.inl v.1)
  · exact nl (.inr u.1) (.inr v.1)
  · exact nj u v
  · rw [col] at u v
    exact np u v

private def fled (d : Color) (b : Board) : Board :=
  Function.update (Function.update b (ksq d) none) (refuge d) (some ⟨d,.king⟩)

private theorem shelterAfter {d : Color} {b : Board} {p : Position} {s : Square}
    (h : Hit d b p s) (sh : sheltered d b) (hit : p.board s ≠ none) :
    sheltered d (fled d p.board) := by
  have lift (x : Square) (n : inside d x) (nh : x.2 ≠ homeRank d)
      (full : b x ≠ none) : fled d p.board x ≠ none := by
    have ne : x ≠ refuge d := fun e => nh (congrArg Prod.snd e)
    have nk : x ≠ ksq d := fun e => nh (congrArg Prod.snd e)
    rw [fled,Function.update_of_ne ne,Function.update_of_ne nk]
    by_cases eq : x = s
    · rw [eq]; exact hit
    · rw [← h.same x n eq]; exact full
  have row2 (f : Fin 8) := lift (f,pawnRank d) (.inr (.inl rfl)) (by change pawnRank d ≠ homeRank d; cases d <;> decide)
  have row3 (f : Fin 8) (l : f ≠ 0) (r : f ≠ 7) :=
    lift (f,passedRank d) (.inr (.inr ⟨rfl,l,r⟩)) (by change passedRank d ≠ homeRank d; cases d <;> decide)
  exact ⟨sh.1.imp (row2 2) (row3 1 (by decide) (by decide)),
    sh.2.1.imp (row2 3) (row3 3 (by decide) (by decide)),
    sh.2.2.imp (row2 4) (row3 5 (by decide) (by decide))⟩

theorem escape {d : Color} {b : Board} {p : Position} {s : Square}
    (o : ok d b) (h : Hit d b p s) (c : canEscape d b s) : ¬ Checkmate p := by
  intro mate
  have check := mate.1
  rw [h.turn] at check
  obtain ⟨pc,arr,col⟩ := h.enemy
  have full : p.board s ≠ none := by rw [arr]; simp
  have localEnemy : ∀ a q, p.board a = some q → q.color = d.other → inside d a → a = s := by
    intro a q eq colour n
    by_contra ne
    exact o.1 a n (by rw [h.same a n ne,eq,Option.map_some,colour])
  have attacks : Reaches p.board pc s (ksq d) := by
    by_contra no
    apply safeExcept h.king localEnemy (blocked_except h.same full o.2.2) _ check
    intro q aq _
    rw [arr] at aq
    exact (Option.some.inj aq) ▸ no
  have king : p.board (ksq d) = some ⟨d,.king⟩ := by
    obtain ⟨x,k,_⟩ := check
    rwa [h.king x k] at k
  have vacant : p.board (refuge d) = none :=
    (h.same _ (.inl rfl) (disjointD d s c.1).1).symm.trans c.2.1
  let r : Move := ⟨ksq d,refuge d,none⟩
  have pseudo : PseudoLegal p r := by
    refine ⟨⟨d,.king⟩,king,h.turn.symm,?_,?_⟩
    · intro q e
      change p.board (refuge d) = some q at e
      rw [vacant] at e
      cases e
    · refine ⟨rfl,Or.inl ?_⟩
      change KingStep (ksq d) (refuge d)
      unfold KingStep
      cases d <;> decide
  have eq : (play p r).board = fled d p.board := by
    simp [play,r,h.turn,king,fled,refuge]
  apply mate.2
  refine ⟨r,pseudo,?_⟩
  rw [eq,h.turn]
  rintro ⟨k,atK,a,q,atA,colour,reach⟩
  have kingHere : k = refuge d := by
    by_contra ne
    rw [fled,Function.update_of_ne ne] at atK
    by_cases old : k = ksq d
    · rw [old,Function.update_self] at atK; cases atK
    · rw [Function.update_of_ne old] at atK
      exact old (h.king k atK)
  rw [kingHere] at reach
  have prior : p.board a = some q := by
    by_cases dest : a = refuge d
    · rw [fled,dest,Function.update_self] at atA
      exact (opp d (colour.symm.trans (congrArg Piece.color (Option.some.inj atA).symm))).elim
    rw [fled,Function.update_of_ne dest] at atA
    by_cases src : a = ksq d
    · rw [src,Function.update_self] at atA; cases atA
    rwa [Function.update_of_ne src] at atA
  by_cases n : inside d a
  · have same := localEnemy a q prior colour n
    subst a
    have piece := Option.some.inj (arr.symm.trans prior)
    subst q
    exact disjointReach c.1 col attacks reach
  · exact outerSafeD (shelterAfter h c.2.2 full) n colour reach

#print axioms escape
end Fortress
