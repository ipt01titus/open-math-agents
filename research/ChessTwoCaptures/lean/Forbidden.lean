import Base

/-! Home squares inaccessible from outside the defended region.
Credit: @ipt01titus. -/
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions

/-- Sufficient local occupancy conditions to rule out a landing. The two
alternatives on each of the c3–d2 and e3–e2 rays allow either blocker. -/
def shut (d : Color) (b : Board) (s : Square) : Prop :=
  s.2 = homeRank d ∧
  (((s.1 = 0 ∨ s.1 = 6 ∨ s.1 = 7) ∧
    b (0,pawnRank d) ≠ none ∧ b (1,pawnRank d) ≠ none ∧ b (2,pawnRank d) ≠ none ∧
    b (5,pawnRank d) ≠ none ∧ b (6,pawnRank d) ≠ none ∧ b (7,pawnRank d) ≠ none ∧
    b (2,homeRank d) ≠ none ∧ b (5,homeRank d) ≠ none) ∨
   (s.1 = 3 ∧
    b (2,pawnRank d) ≠ none ∧ b (3,pawnRank d) ≠ none ∧ b (4,pawnRank d) ≠ none ∧
    b (2,homeRank d) ≠ none ∧ b (4,homeRank d) ≠ none) ∨
   (s.1 = 4 ∧
    b (3,homeRank d) ≠ none ∧ b (5,homeRank d) ≠ none ∧
    (b (3,pawnRank d) ≠ none ∨ b (2,passedRank d) ≠ none) ∧
    (b (4,pawnRank d) ≠ none ∨ b (4,passedRank d) ≠ none) ∧ b (5,pawnRank d) ≠ none))

instance (d : Color) (b : Board) (s : Square) : Decidable (shut d b s) := by
  unfold shut
  infer_instance

theorem shut_congr {d : Color} {b c : Board} {s : Square}
    (e : ∀ x, inside d x → b x = c x) (h : shut d b s) : shut d c s := by
  have home (f : Fin 8) := e (f,homeRank d) (.inl rfl)
  have pawn (f : Fin 8) := e (f,pawnRank d) (.inr (.inl rfl))
  have c3 := e (2,passedRank d) (.inr (.inr ⟨rfl,(show (2 : Fin 8) ≠ 0 by decide)⟩))
  have e3 := e (4,passedRank d) (.inr (.inr ⟨rfl,(show (4 : Fin 8) ≠ 0 by decide)⟩))
  simpa only [shut,home,pawn,c3,e3] using h

-- A slider approaching a protected square from outside must pass at
-- least one of the specified blockers. A king or knight cannot reach it.
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
private theorem shapes (d : Color) : ∀ (f : Fin 8) (a : Square), ¬ inside d a →
    (f = 0 ∨ f = 6 ∨ f = 7 ∨ f = 3 ∨ f = 4) →
    let s : Square := (f,homeRank d)
    ¬ KnightJump a s ∧ ¬ KingStep a s ∧
    ((RookLine a s ∨ BishopLine a s) →
      ((f = 0 ∨ f = 6 ∨ f = 7) →
        Between a (0,pawnRank d) s ∨ Between a (1,pawnRank d) s ∨
        Between a (5,pawnRank d) s ∨ Between a (6,pawnRank d) s ∨ Between a (7,pawnRank d) s) ∧
      (f = 3 → Between a (2,pawnRank d) s ∨ Between a (3,pawnRank d) s ∨ Between a (4,pawnRank d) s) ∧
      (f = 4 → (Between a (3,pawnRank d) s ∧ Between a (2,passedRank d) s) ∨
        (Between a (4,pawnRank d) s ∧ Between a (4,passedRank d) s) ∨ Between a (5,pawnRank d) s)) := by
  dsimp only
  unfold KnightJump KingStep RookLine BishopLine
  cases d <;> decide +kernel

theorem forbidden {d : Color} {p : Position} {m : Move}
    (t : p.turn = d.other) (l : Legal p m)
    (z : ∀ a pc, p.board a = some pc → pc.color = d.other → ¬ inside d a)
    (h : shut d p.board m.dst) : False := by
  obtain ⟨pc,src,col,_,how⟩ := l.1
  have out := z _ _ src (col.trans t)
  obtain ⟨home,guard⟩ := h
  by_cases pawn : pc.kind = .pawn
  · rw [if_pos pawn] at how
    apply out
    right; left
    have step := how.1
    rw [t] at step
    rcases step with ⟨_,h,_⟩ | ⟨_,start,h,_⟩ | ⟨⟨_,h⟩,_⟩ <;>
      cases d <;> simp [rankOf,Color.other,homeRank,pawnRank,forward] at * <;> omega
  rw [if_neg pawn] at how
  have file : m.dst.1 = 0 ∨ m.dst.1 = 6 ∨ m.dst.1 = 7 ∨ m.dst.1 = 3 ∨ m.dst.1 = 4 := by
    rcases guard with ⟨ha|hg|hh,_⟩ | ⟨hd,_⟩ | ⟨he,_⟩ <;> simp_all only [or_true,true_or]
  have shape := shapes d m.dst.1 m.src out file
  rw [← home,Prod.mk.eta] at shape
  obtain ⟨nj,nk,rays⟩ := shape
  have stop (ray : RookLine m.src m.dst ∨ BishopLine m.src m.dst)
      (free : Clear p.board m.src m.dst) : False := by
    obtain ⟨wing,queen,king⟩ := rays ray
    rcases guard with ⟨w,a,b,_,f,g,h,_⟩ | ⟨q,c,d,e,_⟩ | ⟨k,_,_,left,center,f⟩
    · rcases wing w with j | j | j | j | j
      · exact a (free _ j)
      · exact b (free _ j)
      · exact f (free _ j)
      · exact g (free _ j)
      · exact h (free _ j)
    · rcases queen q with j | j | j
      · exact c (free _ j)
      · exact d (free _ j)
      · exact e (free _ j)
    · rcases king k with j | j | j
      · exact left.elim (fun x => x (free _ j.1)) (fun x => x (free _ j.2))
      · exact center.elim (fun x => x (free _ j.1)) (fun x => x (free _ j.2))
      · exact f (free _ j)
  rcases how.2 with reach | ⟨_,castle⟩
  · cases kind : pc.kind <;> rw [Reaches,kind] at reach
    · exact nk reach
    · exact stop reach.1 reach.2
    · exact stop (.inl reach.1) reach.2
    · exact stop (.inr reach.1) reach.2
    · exact nj reach
    · exact pawn kind
  · have ne : homeRank p.turn ≠ homeRank d := by rw [t]; cases d <;> decide
    rcases castle with h | h <;> rw [h.2.1] at home <;> exact ne home

#print axioms shut_congr
#print axioms forbidden
end TwoCapture
