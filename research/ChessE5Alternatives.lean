import ChessE5Line

namespace ChessE5Alternatives
open OMA.S_wp_first_move_advantage_in_chess ChessCheckingMate ChessMoveDecisions ChessExecutable
open ChessFifthMoveBranches ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- All legal Black replies to 8.Qb5 other than 8...Kc8. -/
def remaining : List Move := [
  ⟨(6,7),(4,6),none⟩,
  ⟨(6,7),(7,5),none⟩,
  ⟨(6,7),(5,5),none⟩,
  ⟨(5,7),(4,6),none⟩,
  ⟨(5,7),(3,5),none⟩,
  ⟨(5,7),(2,4),none⟩,
  ⟨(5,7),(1,3),none⟩,
  ⟨(5,7),(0,2),none⟩,
  ⟨(3,7),(4,6),none⟩,
  ⟨(1,7),(3,6),none⟩,
  ⟨(1,7),(2,5),none⟩,
  ⟨(1,7),(0,5),none⟩,
  ⟨(7,6),(7,5),none⟩,
  ⟨(6,6),(6,5),none⟩,
  ⟨(5,6),(5,5),none⟩,
  ⟨(2,6),(2,5),none⟩,
  ⟨(0,6),(0,5),none⟩,
  ⟨(4,4),(4,3),none⟩,
  ⟨(7,6),(7,4),none⟩,
  ⟨(6,6),(6,4),none⟩,
  ⟨(5,6),(5,4),none⟩,
  ⟨(2,6),(2,4),none⟩,
  ⟨(0,6),(0,4),none⟩]

theorem counts : remaining.length = 23 ∧ (m16 :: remaining).Nodup := by decide

theorem partition (m : Move) : Legal p15 m ↔ m = m16 ∨ m ∈ remaining := by
  rw [← List.mem_cons]
  refine ⟨fun hm => covers (by decide) hm,fun mem => ?_⟩
  have yes : (m16 :: remaining).all (fun a => decide (Legal p15 a)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp yes m mem)

/-- A genuine closed child in the full game tree. Any White target that accepts
a draw now has exactly the same truth value at the parent as its conjunction
across the other 23 moves. -/
theorem twenty_three (P : Outcome → Prop) (draw_ok : P .draw) :
    Guarantees .white P g15 ↔ ∀ m ∈ remaining, Guarantees .white P (g15.next m) := by
  constructor
  · intro w m mem
    cases w with
    | ended ended _ => exact (live15 _ ended).elim
    | claim _ ht _ _ => exact ((by decide : g15.pos.turn ≠ .white) ht).elim
    | move _ _ ht _ _ => exact ((by decide : g15.pos.turn ≠ .white) ht).elim
    | reply _ _ _ all => exact all m ((partition m).mpr (.inr mem))
  · intro all
    apply Guarantees.reply live15 (by decide) (fun _ => draw_ok)
    intro m hm
    rcases (partition m).mp hm with rfl | other
    · rw [next16]
      exact ChessDrawSearch.goal_mono actual_forced_draw (fun _ h => h ▸ draw_ok)
    · exact all m other

#print axioms twenty_three
end ChessE5Alternatives
