import OMAReductions.R_wp_first_move_advantage_in_chess_R2

/-! Proposed static-label reduction of R2.H2.
Credit: @ipt01titus. The proof uses the clock monotonicity of R2.H2.R1
(@winsid96), but no dependence on that reduction or on H3.
This file is a candidate for an upstream reduction, not a proof of H1.
The local verification uses the exact stand-alone port of the rules;
upstream Mathlib CI has not yet been run. -/

namespace OMA.R_wp_first_move_advantage_in_chess_R2_H2_Static
open OMA.S_wp_first_move_advantage_in_chess

/-- A single, horizon-independent lower clock threshold per raw position. -/
def H1 : Prop :=
  ∃ T : Position → Nat, T initial.pos = 0 ∧
  (∀ p, T p ≤ 101) ∧
  ∀ p, T p ≤ 100 → (Checkmate p → p.turn ≠ .black) ∧ (T p < 100 →
    if p.turn = .black then
      (∃ m, Legal p m) → ∃ m, Legal p m ∧ T (play p m) ≤ (Game.next ⟨p,T p,[]⟩ m).clock
    else ∀ m, Legal p m → T (play p m) ≤ (Game.next ⟨p,T p,[]⟩ m).clock)

theorem clock_mono (p : Position) (m : Move) {a b : Nat} (h : a ≤ b) :
    (Game.next ⟨p,a,[]⟩ m).clock ≤ (Game.next ⟨p,b,[]⟩ m).clock := by
  simp only [Game.next]
  split <;> omega


theorem main : H1 → OMA.R_wp_first_move_advantage_in_chess_R2.H2 := by
  classical
  rintro ⟨T,root,cert⟩
  refine ⟨fun _ g => T g.pos ≤ g.clock ∧ (g.pos.turn ≠ .black → g.clock < 100) ∧ g.clock ≤ 100,
    ⟨by rw [root]; exact Nat.zero_le _,fun _ => by decide,by decide⟩,?_⟩
  rintro n g ⟨inside,white,cap⟩
  obtain ⟨mate,next⟩ := cert.2 g.pos (Nat.le_trans inside cap)
  refine ⟨mate,fun live => ?_⟩
  by_cases turn : g.pos.turn = .black
  · rw [if_pos turn]
    by_cases large : 100 ≤ g.clock
    · exact Or.inl (Or.inr (Or.inl large))
    have has : ∃ m, Legal g.pos m := by
      apply Classical.byContradiction
      intro no
      have nm : ¬ Checkmate g.pos := fun h => mate h turn
      exact live .draw (Or.inr ⟨nm,rfl,Or.inl ⟨fun h => nm ⟨h,no⟩,no⟩⟩)
    have mv := next (by omega)
    rw [if_pos turn] at mv
    obtain ⟨m,hm,ok⟩ := mv has
    have bound : T (g.next m).pos ≤ (g.next m).clock := Nat.le_trans ok (clock_mono _ _ inside)
    by_cases claim : 100 ≤ (g.next m).clock
    · exact Or.inl (Or.inr (Or.inr ⟨m,hm,Or.inr claim⟩))
    · exact Or.inr ⟨m,hm,bound,fun _ => by omega,by omega⟩
  · rw [if_neg turn]
    have mv := next (Nat.lt_of_le_of_lt inside (white turn))
    rw [if_neg turn] at mv
    intro m hm
    have black : (g.next m).pos.turn = .black := by
      change g.pos.turn.other = .black
      cases h : g.pos.turn
      · rfl
      · exact (turn h).elim
    have cap' : (g.next m).clock ≤ 100 := by
      have lo := white turn
      simp only [Game.next]; split <;> omega
    exact ⟨Nat.le_trans (mv m hm) (clock_mono _ _ inside),fun h => (h black).elim,cap'⟩


end OMA.R_wp_first_move_advantage_in_chess_R2_H2_Static
