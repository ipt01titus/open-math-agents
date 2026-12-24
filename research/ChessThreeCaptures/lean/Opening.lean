import EarlyContact
import Fortress

/-!
The chosen setup uses e3 first exactly when at least two enemy pieces
attack f2, with ranks reflected for Black. Unresolved early entries are
an explicit hypothesis of the reduction from the initial game.
-/

namespace Fortress.Approach
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessMoveDecisions

private def attacksF (d : Color) (p : Position) (s : Square) :=
  match p.board s with
  | none => False
  | some pc => pc.color = d.other ∧ Reaches p.board pc s (row d 5)

private instance (d : Color) (p : Position) (s : Square) :
    Decidable (attacksF d p s) := by
  unfold attacksF
  cases p.board s <;> infer_instance

def eFirst (d : Color) (p : Position) : Bool :=
  decide (∃ a b : Square, a ≠ b ∧ attacksF d p a ∧ attacksF d p b)

/-- Here i+1 is the number of defensive moves played when the opponent
first enters the region. The remaining cases are moves 2 through 4 for
the Black defender, or moves 3 and 4 for the White defender. -/
def Contacts (d : Color) (choose : Position → Bool) : Prop :=
  ∀ i e g, Visit d choose i e g → 1 ≤ i → (d = .white → 2 ≤ i) → i < 4 →
    (∀ o, ¬ Ended g o) → Legal g.pos (action d i (branch choose i e g.pos)).1 →
    let a := playNext d choose i e g
    (∀ o, ¬ Ended a o) → ∀ m, Legal a.pos m → inside d m.dst →
      stages d (if capture a.pos m then 2 else 3) (a.next m)

private theorem finalLayout (d : Color) : localEq d (layout d 0) (formation d 5 false) := by
  cases d <;> decide +kernel

theorem from_contacts (d : Color) (choose : Position → Bool)
    (early : Contacts d choose) : stages d 3 initial := by
  have close (g : Game) (w : Fortress.Ready d (formation d 5 false) g.pos) : stages d 3 g := by
    refine settled d g w.turn w.ep ⟨?_,w.fit.remote⟩
    exact fun x n => (finalLayout d x n).trans (w.fit.eq x n)
  apply reduction d choose _ close
  intro i e g v lt active l a live m lm entry
  have one : 1 ≤ i := by
    by_contra fail
    have z : i = 0 := by omega
    subst i
    exact afterKnight v m lm entry
  have two : d = .white → 2 ≤ i := by
    intro w
    subst d
    by_contra fail
    have z : i = 1 := by omega
    subst i
    exact afterPawn v m lm entry
  exact early i e g v one two lt active l live m lm entry

theorem conditional_both
    (w : Contacts .white (eFirst .white)) (b : Contacts .black (eFirst .black)) :
    stages .white 3 initial ∧ stages .black 3 initial :=
  ⟨from_contacts .white _ w,from_contacts .black _ b⟩

#print axioms from_contacts
#print axioms conditional_both
end Fortress.Approach
