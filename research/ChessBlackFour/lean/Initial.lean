import FourMoves
import Group0
import Group1
import Group2
import Group3
import Group4
import Group5
import Group6
import Group7

namespace BlackFour
open OMA.S_wp_first_move_advantage_in_chess FirstCapture TwoCapture BlackH2
open ChessBoundedSearch

theorem setup : ∀ m, Legal initial.pos m →
    Legal (play initial.pos m) (toC .black) ∧ stage (play (play initial.pos m) (toC .black)) := by
  intro m lm
  have split : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide
  rcases split m.src.1 with h|h|h|h|h|h|h|h
  · exact file0 m lm h
  · exact file1 m lm h
  · exact file2 m lm h
  · exact file3 m lm h
  · exact file4 m lm h
  · exact file5 m lm h
  · exact file6 m lm h
  · exact file7 m lm h

theorem four_white_moves : Survives 4 initial.pos := by
  rw [Survives]
  intro m lm
  obtain ⟨l1,stage⟩ := setup m lm
  refine answered l1 ?_
  rw [Survives]
  intro n ln
  obtain ⟨l2,cert⟩ := stage n ln
  exact answered l2 (two_more cert)

theorem nine : Held .black 9 initial := implies_held rfl four_white_moves

/-- R2.H2 with only the initial index changed. -/
def Region (k : ℕ) : Prop :=
  ∃ S : ℕ → Game → Prop, S k initial ∧
    ∀ n g, S (n+1) g →
      (Checkmate g.pos → g.pos.turn ≠ .black) ∧
      ((∀ o, ¬ Ended g o) →
        if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
        else ∀ m, Legal g.pos m → S n (g.next m))

theorem original : Region 11801 ↔ OMA.R_wp_first_move_advantage_in_chess_R2.H2 := Iff.rfl

theorem of_held {k} (h : Held .black k initial) : Region k := by
  refine ⟨Held .black,h,?_⟩
  intro n g mem
  rw [Held] at mem
  refine ⟨mem.1,fun live => mem.2 ?_⟩
  have nm : ¬ Checkmate g.pos := fun mat => live _ (Or.inl ⟨mat,rfl⟩)
  have noDraw : ¬(Stalemate g.pos ∨ Dead g.pos ∨ Repeated 5 g ∨ 150 ≤ g.clock) :=
    fun d => live .draw (Or.inr ⟨nm,rfl,d⟩)
  exact ⟨nm,fun st => noDraw (.inl st),fun rp => noDraw (.inr (.inr (.inl rp))),
    Nat.lt_of_not_ge (fun clk => noDraw (.inr (.inr (.inr clk))))⟩

theorem region_nine : Region 9 := of_held nine

/-- Conditional only. No external test occurs in the proof of region_nine. -/
theorem eleven_bridge (h : Survives 11 initial.pos) : Region 23 :=
  of_held (implies_held rfl h)

#print axioms four_white_moves
#print axioms region_nine
#print axioms original
#print axioms eleven_bridge
end BlackFour
