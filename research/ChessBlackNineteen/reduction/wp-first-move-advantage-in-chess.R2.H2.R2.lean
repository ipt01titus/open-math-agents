import OMAReductions.R_wp_first_move_advantage_in_chess_R2

/-! Proposed two-part static threshold reduction.
Each opening group may use its own time-independent table.
Credit: @ipt01titus; clock idea builds on accepted R2.H2.R1 (@winsid96).
The two open hypotheses are NOT proved by this file. -/
namespace OMA.R_wp_first_move_advantage_in_chess_R2_H2_R2
open OMA.S_wp_first_move_advantage_in_chess

/-- All legal first white pawn moves. -/
def H1 : Prop :=
  ∃ T : Position → Nat, ((∀ p, T p ≤ 101) ∧
  ∀ p, T p ≤ 100 → (Checkmate p → p.turn ≠ .black) ∧ (T p < 100 →
    if p.turn = .black then
      (∃ m, Legal p m) → ∃ m, Legal p m ∧ T (play p m) ≤ (Game.next ⟨p,T p,[]⟩ m).clock
    else ∀ m, Legal p m → T (play p m) ≤ (Game.next ⟨p,T p,[]⟩ m).clock)) ∧
  ∀ m, Legal initial.pos m → initial.pos.board m.src = some ⟨.white,.pawn⟩ →
    T (play initial.pos m) ≤ (initial.next m).clock

/-- All remaining legal first white moves. -/
def H2 : Prop :=
  ∃ T : Position → Nat, ((∀ p, T p ≤ 101) ∧
  ∀ p, T p ≤ 100 → (Checkmate p → p.turn ≠ .black) ∧ (T p < 100 →
    if p.turn = .black then
      (∃ m, Legal p m) → ∃ m, Legal p m ∧ T (play p m) ≤ (Game.next ⟨p,T p,[]⟩ m).clock
    else ∀ m, Legal p m → T (play p m) ≤ (Game.next ⟨p,T p,[]⟩ m).clock)) ∧
  ∀ m, Legal initial.pos m → initial.pos.board m.src ≠ some ⟨.white,.pawn⟩ →
    T (play initial.pos m) ≤ (initial.next m).clock

theorem clock_mono (p : Position) (m : Move) {a b : Nat} (h : a ≤ b) :
    (Game.next ⟨p,a,[]⟩ m).clock ≤ (Game.next ⟨p,b,[]⟩ m).clock := by
  simp only [Game.next]
  split <;> omega


theorem main : H1 → H2 → OMA.R_wp_first_move_advantage_in_chess_R2.H2 := by
  classical
  rintro ⟨A,Ac,Afirst⟩ ⟨B,Bc,Bfirst⟩
  let R (T : Position → Nat) (g : Game) : Prop :=
    T g.pos ≤ g.clock ∧ (g.pos.turn ≠ .black → g.clock < 100) ∧ g.clock ≤ 100
  let S (_ : Nat) (g : Game) : Prop := g = initial ∨ R A g ∨ R B g
  have moveStep (T : Position → Nat)
      (cert : ∀ p, T p ≤ 100 → (Checkmate p → p.turn ≠ .black) ∧ (T p < 100 →
    if p.turn = .black then
      (∃ m, Legal p m) → ∃ m, Legal p m ∧ T (play p m) ≤ (Game.next ⟨p,T p,[]⟩ m).clock
    else ∀ m, Legal p m → T (play p m) ≤ (Game.next ⟨p,T p,[]⟩ m).clock))
      (n : Nat) (g : Game) (insideR : R T g)
      (lift : ∀ h, R T h → S n h) :
      (Checkmate g.pos → g.pos.turn ≠ .black) ∧
      ((∀ o, ¬ Ended g o) →
        if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
        else ∀ m, Legal g.pos m → S n (g.next m)) := by
    rcases insideR with ⟨inside,white,cap⟩
    obtain ⟨mate,next⟩ := cert g.pos (Nat.le_trans inside cap)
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
      · exact Or.inr ⟨m,hm,lift _ ⟨bound,fun _ => by omega,by omega⟩⟩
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
      exact lift _ ⟨Nat.le_trans (mv m hm) (clock_mono _ _ inside),fun h => (h black).elim,cap'⟩

  refine ⟨S,Or.inl rfl,?_⟩
  rintro n g (rfl | ha | hb)
  · refine ⟨fun _ => by decide,fun _ => ?_⟩
    have turn : initial.pos.turn ≠ .black := by decide
    rw [if_neg turn]
    intro m hm
    have black : (initial.next m).pos.turn = .black := rfl
    have cap : (initial.next m).clock ≤ 100 := by
      simp only [Game.next]
      split <;> decide
    by_cases pawn : initial.pos.board m.src = some ⟨.white,.pawn⟩
    · exact Or.inr (Or.inl ⟨Afirst m hm pawn,fun h => (h black).elim,cap⟩)
    · exact Or.inr (Or.inr ⟨Bfirst m hm pawn,fun h => (h black).elim,cap⟩)
  · exact moveStep A Ac.2 n g ha (fun _ h => Or.inr (Or.inl h))
  · exact moveStep B Bc.2 n g hb (fun _ h => Or.inr (Or.inr h))

#print axioms main
end OMA.R_wp_first_move_advantage_in_chess_R2_H2_R2
