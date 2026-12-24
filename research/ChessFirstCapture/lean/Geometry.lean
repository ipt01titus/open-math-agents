import ChessHistorySearch

/-! Geometry of attacks behind an intact pawn rank. Credit: @ipt01titus. -/
namespace FirstCapture
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions

def ksq (d : Color) : Square := (4, homeRank d)
def critical (d : Color) (s : Square) : Prop :=
  (s.2 = pawnRank d ∧ 2 ≤ s.1.val ∧ s.1.val ≤ 6) ∨
  (s.2 = passedRank d ∧ (s.1 = 3 ∨ s.1 = 5))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem kingShapes (d : Color) : ∀ s : Square, ¬ critical d s →
    ¬ KnightJump s (ksq d) ∧ ¬ PawnDiagonal d.other s (ksq d) ∧
    (s.2 ≠ homeRank d → ¬ KingStep s (ksq d) ∧
      (RookLine s (ksq d) ∨ BishopLine s (ksq d) →
         Between s (3, pawnRank d) (ksq d) ∨ Between s (4, pawnRank d) (ksq d) ∨
           Between s (5, pawnRank d) (ksq d))) := by
  unfold critical KnightJump PawnDiagonal KingStep RookLine BishopLine
  cases d <;> decide +kernel

theorem protectedKing (d : Color) (b : Board)
    (king : ∀ s, b s = some ⟨d,.king⟩ → s = ksq d)
    (back : ∀ s pc, b s = some pc → pc.color = d.other → s.2 = homeRank d → pc.kind = .knight)
    (block : ∀ f : Fin 8, 3 ≤ f.val → f.val ≤ 5 → b (f, pawnRank d) ≠ none)
    (zone : ∀ s pc, b s = some pc → pc.color = d.other → ¬ critical d s) : ¬ InCheck b d := by
  rintro ⟨k,hk,s,pc,hs,hc,hit⟩
  rw [king k hk] at hit
  obtain ⟨nj,np,remote⟩ := kingShapes d s (zone s pc hs hc)
  by_cases knight : pc.kind = .knight
  · rw [Reaches,knight] at hit
    exact nj hit
  obtain ⟨nk,line⟩ := remote (fun e => knight (back s pc hs hc e))
  have stopped (ray : RookLine s (ksq d) ∨ BishopLine s (ksq d)) (free : Clear b s (ksq d)) :
      False := by
    rcases line ray with h | h | h
    · exact block 3 (by decide) (by decide) (free _ h)
    · exact block 4 (by decide) (by decide) (free _ h)
    · exact block 5 (by decide) (by decide) (free _ h)
  cases eq : pc.kind <;> rw [Reaches,eq] at hit
  · exact nk hit
  · exact stopped hit.1 hit.2
  · exact stopped (.inl hit.1) hit.2
  · exact stopped (.inr hit.1) hit.2
  · exact nj hit
  · rw [hc] at hit
    exact np hit

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
private theorem wallShapes (d : Color) : ∀ (s : Square) (f : Fin 8),
    s.2 ≠ homeRank d → s.2 ≠ pawnRank d →
    ¬ KingStep s (f,homeRank d) ∧
    (RookLine s (f,homeRank d) ∨ BishopLine s (f,homeRank d) →
      ∃ g : Fin 8, Between s (g,pawnRank d) (f,homeRank d)) := by
  unfold KingStep RookLine BishopLine
  cases d <;> decide +kernel

private theorem crosses (d : Color) (b : Board) (s t : Square)
    (wall : ∀ f, b (f, pawnRank d) = some ⟨d,.pawn⟩)
    (away : s.2 ≠ homeRank d) (off : s.2 ≠ pawnRank d) (home : t.2 = homeRank d) :
    ¬ KingStep s t ∧ ((RookLine s t ∨ BishopLine s t) → ¬ Clear b s t) := by
  obtain ⟨f,r⟩ := t
  change r = homeRank d at home
  subst r
  obtain ⟨nk,ray⟩ := wallShapes d s f away off
  refine ⟨nk,fun line clear => ?_⟩
  obtain ⟨g,hg⟩ := ray line
  have empty := clear _ hg
  rw [wall] at empty
  contradiction

private theorem pawnOrigin (d : Color) (p : Position) (m : Move)
    (turn : p.turn = d.other) (home : m.dst.2 = homeRank d) (pawn : PawnMove p m) :
    m.src.2 = pawnRank d := by
  obtain ⟨step,_⟩ := pawn
  rw [turn] at step
  rcases step with ⟨_,h,_⟩ | ⟨_,start,h,_⟩ | ⟨⟨_,h⟩,_⟩ <;>
    cases d <;> simp [rankOf,Color.other,homeRank,pawnRank,forward] at * <;> omega

theorem noLanding (d : Color) (p : Position) (turn : p.turn = d.other)
    (wall : ∀ f, p.board (f, pawnRank d) = some ⟨d,.pawn⟩)
    (back : ∀ s pc, p.board s = some pc → pc.color = d.other → s.2 = homeRank d → pc.kind = .knight)
    (m : Move) (l : Legal p m) (home : m.dst.2 = homeRank d) :
    p.board m.src = some ⟨d.other,.knight⟩ ∧ m.promotion = none := by
  obtain ⟨pc,src,col,_,how⟩ := l.1
  have hc : pc.color = d.other := col.trans turn
  have off : m.src.2 ≠ pawnRank d := by
    intro eq
    have old := wall m.src.1
    rw [← eq, Prod.mk.eta, src] at old
    have same := Option.some.inj old
    rw [same] at hc
    cases d <;> cases hc
  by_cases pawn : pc.kind = .pawn
  · rw [if_pos pawn] at how
    exact (off (pawnOrigin d p m turn home how)).elim
  rw [if_neg pawn] at how
  refine ⟨?_,how.1⟩
  suffices kn : pc.kind = .knight by
    rw [src,← hc,← kn]
  by_cases onBack : m.src.2 = homeRank d
  · exact back _ _ src hc onBack
  obtain ⟨nk,stopped⟩ := crosses d p.board m.src m.dst wall onBack off home
  rcases how.2 with reach | ⟨_,castle⟩
  · cases eq : pc.kind <;> rw [Reaches,eq] at reach
    · exact (nk reach).elim
    · exact (stopped reach.1 reach.2).elim
    · exact (stopped (.inl reach.1) reach.2).elim
    · exact (stopped (.inr reach.1) reach.2).elim
    · exact (pawn eq).elim
  · have ne : homeRank p.turn ≠ homeRank d := by rw [turn]; cases d <;> decide
    rcases castle with h | h <;> rw [h.2.1] at home <;> exact (ne home).elim

#print axioms protectedKing
#print axioms noLanding
end FirstCapture
