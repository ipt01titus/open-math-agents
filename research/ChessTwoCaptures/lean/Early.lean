import Base
import MoveEffect

/-! Knight attacks on the two critical squares of the third rank.
Credit: @ipt01titus. -/
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions
open FirstCapture (changed)

variable {d : Color} {p : Position} {m : Move}

private theorem thirdRank (land : m.dst = (3,passedRank d) ∨ m.dst = (5,passedRank d)) :
    m.dst.2 = passedRank d := by
  rcases land with e | e <;> rw [e]

private theorem ordinary (t : p.turn = d.other) (ep : p.enPassant = none) (l : Legal p m)
    (r : m.dst.2 = passedRank d) : (play p m).board = changed p m := by
  have noEP : ¬ (p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none) :=
    fun ⟨src,diag,dst⟩ => (hits t ep l).mp (.inr ⟨src,diag⟩) dst
  have off (f : Fin 8) : m.dst ≠ (f,homeRank p.turn) := by
    intro eq
    rw [eq,t] at r
    exact (show homeRank d.other ≠ passedRank d by cases d <;> decide) r
  simp only [play, if_neg noEP, off, and_false, if_false, changed]
  rfl

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem blockedShapes (d : Color) : ∀ i j : Fin 8,
    let s : Square := (i, homeRank d.other)
    let z : Square := (j, passedRank d)
    ¬ KingStep s z ∧ ¬ KnightJump s z ∧
    ((RookLine s z ∨ BishopLine s z) → ∃ f, Between s (f,pawnRank d.other) z) := by
  dsimp only
  unfold KingStep KnightJump RookLine BishopLine
  cases d <;> decide +kernel

/-- An intact pawn line rules out a move from either of the two starting ranks. -/
private theorem notFromBase (t : p.turn = d.other) (l : Legal p m)
    (r : m.dst.2 = passedRank d)
    (pawns : ∀ f, p.board (f,pawnRank d.other) = some ⟨d.other,.pawn⟩)
    (base : m.src.2 = homeRank d.other ∨ m.src.2 = pawnRank d.other) : False := by
  obtain ⟨pc,src,_,_,how⟩ := l.1
  by_cases pawn : pc.kind = .pawn
  · rw [if_pos pawn] at how
    have step := how.1
    rw [t] at step
    rcases step with ⟨_,h,_⟩ | ⟨_,_,h,_⟩ | ⟨⟨_,h⟩,_⟩ <;>
      unfold rankOf at h <;> rw [r] at h <;> rcases base with b | b <;> rw [b] at h <;>
      cases d <;> contradiction
  rw [if_neg pawn] at how
  have home : m.src.2 = homeRank d.other := by
    rcases base with b | b
    · exact b
    have e := pawns m.src.1
    rw [← b,Prod.mk.eta,src] at e
    exact (pawn (congrArg Piece.kind (Option.some.inj e))).elim
  have shape := blockedShapes d m.src.1 m.dst.1
  rw [← home,← r,Prod.mk.eta,Prod.mk.eta] at shape
  obtain ⟨nk,nj,ray⟩ := shape
  have stop (h : RookLine m.src m.dst ∨ BishopLine m.src m.dst)
      (free : Clear p.board m.src m.dst) : False := by
    obtain ⟨f,hf⟩ := ray h
    have e := free _ hf
    rw [pawns] at e
    contradiction
  rcases how.2 with reach | ⟨_,castle⟩
  · cases eq : pc.kind <;> rw [Reaches,eq] at reach
    · exact nk reach
    · exact stop reach.1 reach.2
    · exact stop (.inl reach.1) reach.2
    · exact stop (.inr reach.1) reach.2
    · exact nj reach
    · exact pawn eq
  · rcases castle with h | h <;> rw [h.2.1,t] at r <;> cases d <;> contradiction

theorem stranded (t : p.turn = d.other) (ep : p.enPassant = none) (l : Legal p m)
    (h : Sparse d p.board) (land : m.dst = (3,passedRank d) ∨ m.dst = (5,passedRank d)) :
    ∀ a, strike d a → (play p m).board a ≠ some ⟨d.other,.knight⟩ := by
  intro a danger piece
  have r := thirdRank land
  have ne : a ≠ m.dst := by
    rintro eq
    rw [eq] at danger
    unfold strike KnightJump rankDist rankOf at danger
    rw [r] at danger
    simp at danger
  rw [ordinary t ep l r,changed,Function.update_of_ne ne] at piece
  by_cases src : a = m.src
  · rw [src,Function.update_self] at piece
    contradiction
  rw [Function.update_of_ne src] at piece
  obtain ⟨pawns,others⟩ := sparse_elim h a danger piece
  obtain ⟨pc,e,c,_⟩ := l.1
  exact notFromBase t l r pawns (others m.src pc e (c.trans t) (Ne.symm src))

theorem noKnight (t : p.turn = d.other) (ep : p.enPassant = none) (l : Legal p m)
    (h : ∀ a, strike d a → p.board a ≠ some ⟨d.other,.knight⟩)
    (land : m.dst = (3,passedRank d) ∨ m.dst = (5,passedRank d)) :
    (play p m).board m.dst ≠ some ⟨d.other,.knight⟩ := by
  intro piece
  have r := thirdRank land
  obtain ⟨pc,src,_,_,how⟩ := l.1
  have prom : m.promotion = none := by
    by_cases pawn : pc.kind = .pawn
    · rw [if_pos pawn] at how
      have off : m.dst.2 ≠ lastRank p.turn := by rw [r,t]; cases d <;> decide
      simpa only [if_neg off] using how.2
    rw [if_neg pawn] at how
    exact how.1
  rw [ordinary t ep l r,changed,Function.update_self,src,Option.map_some,prom] at piece
  have eq : pc = ⟨d.other,.knight⟩ := Option.some.inj piece
  subst pc
  have jump : KnightJump m.src m.dst := by simpa [Reaches] using how.2
  apply h m.src _ src
  rcases land with e | e
  · exact .inl (e ▸ jump)
  · exact .inr (e ▸ jump)

#print axioms stranded
#print axioms noKnight
end TwoCapture
