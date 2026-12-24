import ChessHistorySearch
import Mathlib.Data.Nat.Find

/-! Finite forcing trees that end in checkmate of the designated defender.
They respect the 50/75 move rules. Their state carries no repetition history. -/
namespace ChessClockAttack
open OMA.S_wp_first_move_advantage_in_chess ChessFiniteHorizon

def nextClock (p : Position) (m : Move) (k : Nat) : Nat :=
  if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then 0 else k+1

theorem next_mono (p : Position) (m : Move) {a b : Nat} (h : a ≤ b) :
    nextClock p m a ≤ nextClock p m b := by unfold nextClock; split <;> omega

inductive Attack (c : Color) : Position → Nat → Prop where
  | mate {p k} (turn : p.turn = c) (mat : Checkmate p) : Attack c p k
  | own {p k} (m : Move) (turn : p.turn ≠ c) (clk : k < 150) (hm : Legal p m)
      (child : Attack c (play p m) (nextClock p m k)) : Attack c p k
  | reply {p k} (turn : p.turn = c) (haveMove : ∃ m, Legal p m) (clk : k < 100)
      (early : ∀ m, Legal p m → nextClock p m k < 100)
      (children : ∀ m, Legal p m → Attack c (play p m) (nextClock p m k)) : Attack c p k

theorem Attack.mono {c p k} (a : Attack c p k) : ∀ j ≤ k, Attack c p j := by
  induction a with
  | mate t mat => exact fun _ _ => .mate t mat
  | own m t lim hm _ ih => exact fun _ le => .own m t (by omega) hm (ih _ (next_mono _ _ le))
  | reply t has lim soon _ ih =>
    exact fun _ le => .reply t has (by omega)
      (fun m hm => lt_of_le_of_lt (next_mono _ _ le) (soon m hm))
      (fun m hm => ih m hm _ (next_mono _ _ le))

theorem Attack.canMate {c p k} (a : Attack c p k) : ¬ Dead p := by
  classical
  unfold Dead
  rw [not_not]
  induction a with
  | mate t mat => exact ⟨_,.refl,mat⟩
  | own m t lim hm _ ih =>
    obtain ⟨q,path,mat⟩ := ih
    exact ⟨q,path.head ⟨m,hm,rfl⟩,mat⟩
  | reply t has lim soon _ ih =>
    obtain ⟨m,hm⟩ := has
    obtain ⟨q,path,mat⟩ := ih m hm
    exact ⟨q,path.head ⟨m,hm,rfl⟩,mat⟩

noncomputable def credit (c : Color) (p : Position) : Nat := by
  classical
  exact Nat.findGreatest (Attack c p) 150

theorem credit_le (c : Color) (p : Position) : credit c p ≤ 150 := by
  classical
  exact Nat.findGreatest_le (P := Attack c p) 150

theorem le_credit {c p k} (a : Attack c p k) (under : k ≤ 150) : k ≤ credit c p := by
  classical
  exact Nat.le_findGreatest under a

theorem at_credit {c p k} (a : Attack c p k) : Attack c p (credit c p) := by
  classical
  exact Nat.findGreatest_spec (P := Attack c p) (m := 0) (by decide : 0 ≤ 150) (a.mono 0 (Nat.zero_le _))

noncomputable def rank (c : Color) (p : Position) := 151 * (budget p).toNat + (150 - credit c p)

theorem descent {c : Color} {p : Position} {m : Move} (hm : Legal p m)
    (under : credit c p < 150) (child : Attack c (play p m) (nextClock p m (credit c p))) :
    rank c (play p m) < rank c p ∧ nextClock p m (credit c p) ≤ credit c (play p m) := by
  have maxNext : nextClock p m (credit c p) ≤ 150 := by unfold nextClock; split <;> omega
  have more := le_credit child maxNext
  refine ⟨?_,more⟩
  have low := budget_nonnegative (play p m)
  have old := budget_nonnegative p
  have resource := budget_le hm
  have bound := credit_le c p
  have nextBound := credit_le c (play p m)
  unfold rank
  unfold nextClock at more
  split at more
  · rename_i reset
    have := reset_strict hm reset
    omega
  · omega

#print axioms Attack.mono
#print axioms descent
end ChessClockAttack

