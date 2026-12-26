import OMAReductions.R_wp_first_move_advantage_in_chess_R2

/-! Candidate Boolean-segment reduction of R2.H2.
Credit: @ipt01titus. The two open hypotheses intentionally use independent
clock-free sets of reset positions. No H3, history-forgetting theorem,
Bellman table, rank, Mathlib finite-board decision or extra axiom is
needed for the sufficient direction.

The main implication is checked against the exact standalone rules port.
An upstream Mathlib CI acceptance is not claimed. -/
namespace OMA.R_wp_first_move_advantage_in_chess_R2_H2_R2
open OMA.S_wp_first_move_advantage_in_chess

def ResetMove (p : Position) (m : Move) : Prop :=
  p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none
instance (p : Position) (m : Move) : Decidable (ResetMove p m) := by
  unfold ResetMove; infer_instance

def Segment (Z : Position → Prop) : Nat → Position → Prop
  | 0, p => Checkmate p → p.turn ≠ .black
  | n+1, p => (Checkmate p → p.turn ≠ .black) ∧
    (if p.turn = .black then (∃ m, Legal p m) →
      ∃ m, Legal p m ∧ (if ResetMove p m then Z (play p m) else Segment Z n (play p m))
    else ∀ m, Legal p m → if ResetMove p m then Z (play p m) else Segment Z n (play p m))

def Closed (Z : Position → Prop) : Prop := ∀ p, Z p → Segment Z 100 p

/-- All opening moves which reset the fifty-move clock. In the actual
initial position these are the 16 pawn opening moves. -/
def H1 : Prop := ∃ Z : Position → Prop, Closed Z ∧
  ∀ m, Legal initial.pos m → ResetMove initial.pos m →
    Z (play initial.pos m)

/-- All quiet opening moves. In the initial position these are the four
knight opening moves. Their first segment has 99, not 100, quiet plies. -/
def H2 : Prop := ∃ Z : Position → Prop, Closed Z ∧
  ∀ m, Legal initial.pos m → ¬ ResetMove initial.pos m →
    Segment Z 99 (play initial.pos m)

def Region (Z : Position → Prop) (g : Game) : Prop :=
  g.clock ≤ 100 ∧ (g.pos.turn ≠ .black → g.clock < 100) ∧
    Segment Z (100-g.clock) g.pos

theorem segment_not_lost (Z : Position → Prop) (p : Position) (n : Nat)
    (h : Segment Z n p) : Checkmate p → p.turn ≠ .black := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem progress (Z : Position → Prop) (closed : Closed Z) (g : Game)
    (inside : Region Z g) :
    (Checkmate g.pos → g.pos.turn ≠ .black) ∧
    ((∀ o, ¬ Ended g o) → if g.pos.turn = .black then
      CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ Region Z (g.next m)
      else ∀ m, Legal g.pos m → Region Z (g.next m)) := by
  classical
  rcases inside with ⟨bound,white,seg⟩
  have safe := segment_not_lost Z g.pos _ seg
  refine ⟨safe,fun live => ?_⟩
  have stepClock (k : Nat) (eq : 100 - g.clock = k+1)
      (m : Move) (h : if ResetMove g.pos m then Z (play g.pos m)
        else Segment Z k (play g.pos m)) :
      (g.next m).clock ≤ 100 ∧ Segment Z (100-(g.next m).clock) (g.next m).pos := by
    by_cases r : ResetMove g.pos m
    · have r' := r
      unfold ResetMove at r'
      have child := closed _ (by simpa [r] using h)
      simpa [Game.next,r'] using child
    · have r' := r
      unfold ResetMove at r'
      have hc : 100-(g.clock+1) = k := by omega
      refine ⟨by simp [Game.next,r']; omega,?_⟩
      simpa [Game.next,r',hc,r] using h
  by_cases turn : g.pos.turn = .black
  · rw [if_pos turn]
    by_cases full : 100 ≤ g.clock
    · exact .inl (.inr (.inl full))
    have has : ∃ m, Legal g.pos m := by
      apply Classical.byContradiction
      intro none
      have nm : ¬ Checkmate g.pos := fun mate => safe mate turn
      exact live .draw (Or.inr ⟨nm,rfl,Or.inl ⟨fun hc => nm ⟨hc,none⟩,none⟩⟩)
    let k := 99-g.clock
    have eq : 100-g.clock = k+1 := by dsimp [k]; omega
    rw [eq] at seg
    have options := seg.2
    rw [if_pos turn] at options
    obtain ⟨m,hm,child⟩ := options has
    obtain ⟨cb,ok⟩ := stepClock k eq m child
    by_cases claim : 100 ≤ (g.next m).clock
    · exact .inl (.inr (.inr ⟨m,hm,.inr claim⟩))
    · exact .inr ⟨m,hm,cb,fun _ => by omega,ok⟩
  · rw [if_neg turn]
    have small := white turn
    let k := 99-g.clock
    have eq : 100-g.clock = k+1 := by dsimp [k]; omega
    rw [eq] at seg
    have options := seg.2
    rw [if_neg turn] at options
    intro m hm
    obtain ⟨cb,ok⟩ := stepClock k eq m (options m hm)
    have black : (g.next m).pos.turn = .black := by
      change g.pos.turn.other = .black
      cases ht : g.pos.turn
      · rfl
      · exact (turn ht).elim
    exact ⟨cb,fun h => (h black).elim,ok⟩

-- This single-certificate implication is also usable without splitting
-- the first White move into groups.
theorem one_certificate (Z : Position → Prop) (closed : Closed Z)
    (root : Z initial.pos) : OMA.R_wp_first_move_advantage_in_chess_R2.H2 := by
  refine ⟨fun _ => Region Z,⟨by decide,fun _ => by decide,closed _ root⟩,?_⟩
  exact fun n g h => progress Z closed g h

theorem main : H1 → H2 → OMA.R_wp_first_move_advantage_in_chess_R2.H2 := by
  classical
  rintro ⟨A,a,firstA⟩ ⟨B,b,firstB⟩
  let S (_ : Nat) (g : Game) : Prop := g = initial ∨ Region A g ∨ Region B g
  have lift (Z : Position → Prop) (closed : Closed Z) (n : Nat) (g : Game)
      (inside : Region Z g) (up : ∀ h, Region Z h → S n h) :
      (Checkmate g.pos → g.pos.turn ≠ .black) ∧
      ((∀ o, ¬ Ended g o) → if g.pos.turn = .black then
        CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
        else ∀ m, Legal g.pos m → S n (g.next m)) := by
    obtain ⟨safe,step⟩ := progress Z closed g inside
    refine ⟨safe,fun live => ?_⟩
    have moves := step live
    by_cases turn : g.pos.turn = .black <;> simp only [turn,↓reduceIte] at moves ⊢
    · rcases moves with claim | ⟨m,hm,ok⟩
      · exact .inl claim
      · exact .inr ⟨m,hm,up _ ok⟩
    · exact fun m hm => up _ (moves m hm)
  refine ⟨S,Or.inl rfl,?_⟩
  intro n g hh
  rcases hh with rfl | ha | hb
  · have turn : initial.pos.turn ≠ .black := by decide
    refine ⟨fun _ => turn,fun _ => ?_⟩
    rw [if_neg turn]
    intro m hm
    have black : (initial.next m).pos.turn = .black := rfl
    by_cases r : ResetMove initial.pos m
    · have r' := r
      unfold ResetMove at r'
      exact .inr (.inl ⟨by simp [Game.next,r'],fun h => (h black).elim,
        by simpa [Game.next,r'] using a _ (firstA m hm r)⟩)
    · have r' := r
      unfold ResetMove at r'
      have clock : (initial.next m).clock = 1 := by
        unfold Game.next
        rw [if_neg r']
        rfl
      exact .inr (.inr ⟨by rw [clock]; decide,fun h => (h black).elim,
        by rw [clock]; exact firstB m hm r⟩)
  · exact lift A a n g ha (fun _ h => .inr (.inl h))
  · exact lift B b n g hb (fun _ h => .inr (.inr h))

end OMA.R_wp_first_move_advantage_in_chess_R2_H2_R2
