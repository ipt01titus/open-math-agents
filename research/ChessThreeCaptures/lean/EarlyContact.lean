import Approach

/-!
Neither opponent can reach the protected squares with either of their
first two moves. We check the shape of the enemy army after one move.
In particular, the queen and rooks still have a blocker on their file.
-/
namespace Fortress.Approach
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessMoveDecisions

private def fourth : Color → Fin 8
  | .white => 3
  | .black => 4

private def back (c : Color) (a : Square) := a.2 = homeRank c
private def knight (c : Color) (a : Square) := back c a ∨ a.2 = passedRank c
private def pawn (c : Color) (a : Square) :=
  a.2 = pawnRank c ∨ a.2 = passedRank c ∨ a.2 = fourth c
private def bishop (c : Color) (a : Square) := back c a ∧ (a.1 = 2 ∨ a.1 = 5)
private def heavy (c : Color) (a : Square) := back c a ∧ (a.1 = 0 ∨ a.1 = 3 ∨ a.1 = 7)
private def screen (c : Color) (b : Board) (a : Square) :=
  b (a.1,pawnRank c) ≠ none ∨ b (a.1,passedRank c) ≠ none ∨ b (a.1,fourth c) ≠ none

private def stationed (c : Color) (b : Board) (a : Square) : Kind → Prop
  | .king => back c a
  | .queen => (heavy c a ∧ screen c b a) ∧ a.1 = 3
  | .rook => heavy c a ∧ screen c b a
  | .bishop => bishop c a
  | .knight => knight c a
  | .pawn => pawn c a
private instance (c : Color) (b : Board) (a : Square) (k : Kind) :
    Decidable (stationed c b a k) := by
  cases k <;> simp only [stationed,heavy,screen,bishop,knight,pawn,back] <;> infer_instance

private def guards (p : Position) (a : Square) :=
  match p.board a with
  | none => True
  | some pc => pc.color = p.turn → stationed p.turn p.board a pc.kind
private instance (p : Position) (a : Square) : Decidable (guards p a) := by
  unfold guards
  cases p.board a <;> infer_instance

private def distant (d : Color) (p : Position) :=
  p.turn = d.other ∧ ∀ a, guards p a
private instance (d : Color) (p : Position) : Decidable (distant d p) := by
  unfold distant
  infer_instance

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 512

private theorem short (d : Color) : ∀ a : Square,
    (back d.other a → ∀ s, inside d s → ¬ KingStep a s) ∧
    (knight d.other a → ∀ s, inside d s → ¬ KnightJump a s) ∧
    (bishop d.other a → ∀ s, inside d s → ¬ BishopLine a s) := by
  unfold bishop knight back KingStep KnightJump BishopLine
  cases d <;> decide +kernel

private theorem advanceLimit (d : Color) : ∀ a : Square,
    pawn d.other a → ∀ s, inside d s →
      rankOf s ≠ rankOf a + forward d.other ∧
      (a.2 = pawnRank d.other → rankOf s ≠ rankOf a + 2 * forward d.other) := by
  unfold pawn
  cases d <;> decide +kernel

private theorem onFile (d : Color) : ∀ a : Square,
    heavy d.other a → ∀ s, inside d s →
      (RookLine a s ∨ (a.1 = 3 ∧ BishopLine a s)) →
        Between a (a.1,pawnRank d.other) s ∧
        Between a (a.1,passedRank d.other) s ∧ Between a (a.1,fourth d.other) s := by
  unfold heavy back RookLine BishopLine
  cases d <;> decide +kernel

private theorem misses {d : Color} {p : Position} {m : Move}
    (h : distant d p) (l : Legal p m) : ¬ inside d m.dst := by
  intro n
  obtain ⟨pc,src,col,_,how⟩ := l.1
  have guard := h.2 m.src
  rw [guards,src] at guard
  have shape := guard col
  rw [h.1] at shape
  by_cases isPawn : pc.kind = .pawn
  · rw [if_pos isPawn] at how
    rw [isPawn] at shape
    have r := advanceLimit d m.src shape m.dst n
    have way := how.1
    rw [h.1] at way
    rcases way with x|x|x
    · exact r.1 x.2.1
    · exact r.2 x.2.1 x.2.2.1
    · exact r.1 x.1.2
  rw [if_neg isPawn] at how
  have stop (u : heavy d.other m.src ∧ screen d.other p.board m.src)
      (ray : RookLine m.src m.dst ∨ (m.src.1 = 3 ∧ BishopLine m.src m.dst))
      (clear : Clear p.board m.src m.dst) : False := by
    obtain ⟨a,b,c⟩ := onFile d m.src u.1 m.dst n ray
    rcases u.2 with x | x | x
    · exact x (clear _ a)
    · exact x (clear _ b)
    · exact x (clear _ c)
  rcases how.2 with reach | ⟨_,castle⟩
  · obtain ⟨k,j,b⟩ := short d m.src
    cases kind : pc.kind <;> rw [kind] at shape <;> rw [Reaches,kind] at reach
    · exact k shape _ n reach
    · exact stop shape.1 (reach.1.imp id (fun line => ⟨shape.2,line⟩)) reach.2
    · exact stop shape (.inl reach.1) reach.2
    · exact b shape _ n reach.1
    · exact j shape _ n reach
    · exact isPawn kind
  · have far : ∀ f, ¬ inside d (f,homeRank d.other) := by cases d <;> decide
    rcases castle with c|c
    · rw [c.2.1,h.1] at n; exact far 6 n
    · rw [c.2.1,h.1] at n; exact far 2 n

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

private theorem white : distant .white (play initial.pos (action .white 0 false).1) := by
  decide +kernel

private theorem black : ∀ m, Legal initial.pos m →
    distant .black (play (play initial.pos m) (action .black 0 false).1) := by
  decide +kernel

private theorem whiteSecond : ∀ m, Legal (play initial.pos (action .white 0 false).1) m →
    distant .white (play (play (play initial.pos (action .white 0 false).1) m)
      (action .white 1 false).1) := by
  decide +kernel

theorem afterKnight {d : Color} {choose : Position → Bool} {e : Bool} {g : Game}
    (v : Visit d choose 0 e g) (m : Move)
    (l : Legal (playNext d choose 0 e g).pos m) : ¬ inside d m.dst := by
  cases v with
  | white eq => subst d; exact misses white l
  | black r eq _ lr =>
    subst d
    exact misses (black r lr) l

theorem afterPawn {choose : Position → Bool} {e : Bool} {g : Game}
    (v : Visit .white choose 1 e g) (m : Move)
    (l : Legal (playNext .white choose 1 e g).pos m) : ¬ inside .white m.dst := by
  cases v with
  | next r prev _ _ _ _ lr _ =>
    cases prev with
    | white _ => exact misses (whiteSecond r lr) l
    | black _ eq _ _ => contradiction

#print axioms afterPawn
#print axioms afterKnight
end Fortress.Approach
