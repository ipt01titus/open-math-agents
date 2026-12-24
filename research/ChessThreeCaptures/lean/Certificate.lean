import Strategy

/-!
Capture stages from local invariants. Each certificate refers only to the
position and the number of captures left. Soundness uses the actual game
history and its decreasing horizon, including when both moves are quiet.
-/

namespace ThreeCapture
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessFiniteHorizon

/-- A one-ply certificate. At zero remaining captures we still test the
resulting position for checkmate against the defender. -/
theorem certificate (d : Color) (I : Nat → Position → Prop)
    (zero : ∀ p, I 0 p → p.turn = d → ¬ Checkmate p)
    (step : ∀ n p, I (n+1) p →
      if p.turn = d then
        ∃ m, Legal p m ∧ I (if capture p m then n else n+1) (play p m)
      else
        ∀ m, Legal p m → I (if capture p m then n else n+1) (play p m))
    (g : Game) (n : Nat) (h : I n g.pos) : stages d n g := by
  induction eq : horizon g using Nat.strong_induction_on generalizing g n with
  | h k ih =>
    cases n with
    | zero => exact zero _ h
    | succ n =>
      have next (m : Move) (l : Legal g.pos m) (live : ∀ o, ¬ Ended g o)
          (j : I (if capture g.pos m then n else n+1) (play g.pos m)) :
          stages d (if capture g.pos m then n else n+1) (g.next m) := by
        have lt := horizon_decreases live l
        rw [eq] at lt
        exact ih _ lt _ _ j rfl
      have s := step n _ h
      by_cases t : g.pos.turn = d
      · rw [if_pos t] at s
        obtain ⟨m,l,j⟩ := s
        exact TwoCapture.ownStep t l (fun live => next m l live j)
      · rw [if_neg t] at s
        exact TwoCapture.otherStep t (fun m l live => next m l live (s m l))

/-- After an attack, zero remaining captures means that a check is allowed
but a mate is not. Otherwise a legal defence must restore the invariant
unless it spends the last capture. -/
def Answer (I : Nat → Position → Prop) : Nat → Position → Prop
  | 0, p => ¬ Checkmate p
  | n+1, p => ∃ r, Legal p r ∧
      (if capture p r then n = 0 ∨ I n (play p r) else I (n+1) (play p r))

variable {I : Nat → Position → Prop} {p : Position} {r : Move} {n : Nat}

theorem answer_last (safe : ¬ Checkmate p) : Answer I 0 p := safe

theorem answer_quiet (l : Legal p r) (q : ¬ capture p r)
    (h : I (n+1) (play p r)) : Answer I (n+1) p :=
  ⟨r,l,by rw [if_neg q]; exact h⟩

theorem answer_take (l : Legal p r) (c : capture p r)
    (h : I n (play p r)) : Answer I (n+1) p :=
  ⟨r,l,by rw [if_pos c]; exact .inr h⟩

theorem answer_finish (l : Legal p r) (c : capture p r) : Answer I 1 p :=
  ⟨r,l,by rw [if_pos c]; exact .inl rfl⟩

/-- A two-ply certificate. The invariant is required only when the attacker
is to move and the budget is positive. No hypothesis about I at zero is used. -/
theorem alternating (d : Color) (I : Nat → Position → Prop)
    (step : ∀ n p, I (n+1) p → p.turn = d.other →
      ∀ m, Legal p m → Answer I (if capture p m then n else n+1) (play p m))
    (g : Game) (n : Nat) (turn : g.pos.turn = d.other) (h : I n g.pos) :
    stages d n g := by
  let J := fun k p =>
    if p.turn = d then Answer I k p else k = 0 ∨ I k p
  apply certificate d J _ _ g n
  · have t : g.pos.turn ≠ d := fun e => opp d (turn.symm.trans e)
    exact (if_neg t).mpr (.inr h)
  · intro p j t
    exact (if_pos t).mp j
  · intro k p j
    by_cases t : p.turn = d
    · rw [if_pos t]
      have a : Answer I (k+1) p := (if_pos t).mp j
      obtain ⟨r,l,back⟩ := a
      have next : (play p r).turn ≠ d := fun e => opp d ((congrArg Color.other t).symm.trans e)
      refine ⟨r,l,?_⟩
      dsimp only [J]
      rw [if_neg next]
      by_cases c : capture p r
      · rw [if_pos c] at back ⊢
        exact back
      · rw [if_neg c] at back ⊢
        exact .inr back
    · rw [if_neg t]
      have a : k+1 = 0 ∨ I (k+1) p := (if_neg t).mp j
      have other := opposite t
      intro m l
      have next : (play p m).turn = d := (congrArg Color.other other).trans (opp2 d)
      exact (if_pos next).mpr (step k p (a.resolve_left (Nat.succ_ne_zero k)) other m l)

#print axioms certificate
#print axioms alternating
end ThreeCapture
