import ChessGuardedKnight
import ChessGuardedMixed

/-! A disjoint union allows an entry policy to finish in either of two certified regions. -/
namespace ChessGuardedUnion
open OMA.S_wp_first_move_advantage_in_chess ChessGuardedFortress

def join {I J : Type} (a : Policy I) (b : Policy J) : Policy (Sum I J) where
  defender := a.defender
  state := Sum.elim a.state b.state
  allowed := Sum.elim a.allowed b.allowed
  choice := Sum.elim a.choice b.choice
  successor := fun i m => match i with
    | .inl l => .inl (a.successor l m)
    | .inr r => .inr (b.successor r m)

theorem certified {I J : Type} (a : Policy I) (b : Policy J) (same : a.defender = b.defender)
    (left : ∀ i, check a i = true) (right : ∀ j, check b j = true) :
    ∀ k, check (join a b) k = true := by
  intro k
  cases k with
  | inl i => exact left i
  | inr j =>
    change (if b.allowed j then
      if (b.state j).turn = a.defender then decide (Legal (b.state j) (b.choice j)) && edge b j (b.choice j)
      else ChessPrunedSearch.allMoves (b.state j) (edge b j) else true) = true
    rw [same]
    exact right j

abbrev policy := join ChessGuardedKnight.policy ChessGuardedMixed.policy

theorem checked (k) : check policy k = true :=
  certified ChessGuardedKnight.policy ChessGuardedMixed.policy rfl ChessGuardedKnight.certified ChessGuardedMixed.certified k

#print axioms checked
end ChessGuardedUnion
