import ChessClockRoot
import ChessBlockBudget

/-!
A clock-zero boundary for the perfect-play chess problem.
Credit: @ipt01titus. The two imported developments establish the exact
no-history attack test and the finite pawn-file budget, respectively.
All references to the original conjecture below concern its TYPE only.
-/
namespace ChessResetBlocks
open OMA.S_wp_first_move_advantage_in_chess
open ChessClockAttack ChessClockRegions

abbrev Reset (p : Position) (m : Move) : Prop :=
  p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none

def Edge (S Q : Position → Prop) (p : Position) (m : Move) : Prop :=
  if Reset p m then S (play p m) else Q (play p m)

/-- The only use of S is just after a reset. n is the remaining number
of quiet plies. No repetition list, death oracle or clock label in S.
At zero an attacking last move must not have mated the defender.
A defending last quiet move can instead be announced for a draw. -/
def Block (d : Color) (S : Position → Prop) : Nat → Position → Prop
  | 0, p => p.turn = d → ¬ Checkmate p
  | n+1, p =>
    (p.turn = d → ¬ Checkmate p) ∧
    ((∃ m, Legal p m) →
      if p.turn = d then ∃ m, Legal p m ∧ Edge S (Block d S n) p m
      else ∀ m, Legal p m → Edge S (Block d S n) p m)

def Safe (d : Color) (p : Position) := ¬ Attack d p 0

/-- At the special zero layer we only need exactness when it is
the defender's turn. The other zero-layer queries encode announcements. -/
theorem block_exact (d : Color) (n : Nat) (p : Position) (k : Nat)
    (sum : k + n = 100) (boundary : n = 0 → p.turn = d) :
    Block d (Safe d) n p ↔ ¬ Attack d p k := by
  induction n generalizing p k with
  | zero =>
    rw [Block]
    constructor
    · intro ok a
      cases a with
      | mate t mate => exact ok t mate
      | own m t _ _ _ => exact (t (boundary rfl)).elim
      | reply _ _ low _ _ => omega
    · exact fun safe t mate => safe (.mate t mate)
  | succ n ih =>
    have early : k < 100 := by omega
    have link (m : Move) :
        Edge (Safe d) (Block d (Safe d) n) p m ↔
        (p.turn = d ∧ 100 ≤ nextClock p m k) ∨
          ¬ Attack d (play p m) (nextClock p m k) := by
      by_cases r : Reset p m
      · unfold Edge nextClock
        rw [if_pos r,if_pos r]
        simp [Safe]
      unfold Edge nextClock
      rw [if_neg r,if_neg r]
      by_cases claim : p.turn = d ∧ 100 ≤ k+1
      · have z : n = 0 := by omega
        have other : (play p m).turn ≠ d := by
          change p.turn.other ≠ d
          rw [claim.1]
          cases d <;> decide
        rw [z,Block]
        exact ⟨fun _ => .inl claim,fun _ e => (other e).elim⟩
      rw [or_iff_right claim]
      apply ih _ _ (by omega)
      intro z
      have ne : p.turn ≠ d := fun t => claim ⟨t,by omega⟩
      change p.turn.other = d
      revert ne; cases p.turn <;> cases d <;> decide
    rw [Block]
    constructor
    · rintro ⟨ok,step⟩ a
      cases a with
      | mate t mate => exact ok t mate
      | own m t _ l child =>
        have cont := step ⟨m,l⟩
        rw [if_neg t] at cont
        exact ((link m).mp (cont m l)).elim (fun h => t h.1) (fun h => h child)
      | reply t has _ soon children =>
        have cont := step has
        rw [if_pos t] at cont
        obtain ⟨m,l,edge⟩ := cont
        exact ((link m).mp edge).elim (fun h => (Nat.not_le.mpr (soon m l)) h.2)
          (fun h => h (children m l))
    · intro safe
      obtain ⟨ok,step⟩ := complement_closed d p k safe
      refine ⟨ok, fun has => ?_⟩
      have cont := step (by omega) has
      by_cases t : p.turn = d
      · rw [if_pos t] at cont ⊢
        obtain ⟨m,l,h⟩ := cont.resolve_left (Nat.not_le.mpr early)
        exact ⟨m,l,(link m).mpr (h.imp_left fun high => ⟨t,high⟩)⟩
      · rw [if_neg t] at cont ⊢
        exact fun m l => (link m).mpr (.inr (cont m l))

theorem fixed (d : Color) (p : Position) :
    Block d (Safe d) 100 p ↔ Safe d p :=
  block_exact d 100 p 0 rfl (by intro h; cases h)

open BlockCount.ChessKingsPersist BlockCount.ChessFacingBudget

/-- Only boundary values at strictly smaller budgets can matter.
This stronger local form of monotonicity also compares two partial tables. -/
theorem transfer (d : Color) (S T : Position → Prop) (n : Nat) (p : Position)
    (v : Valid p) (le : ∀ q, Valid q → budget q < budget p → S q → T q) :
    Block d S n p → Block d T n p := by
  induction n generalizing p with
  | zero => rw [Block,Block]; exact id
  | succ n ih =>
    have pass (m : Move) (l : Legal p m) :
        Edge S (Block d S n) p m → Edge T (Block d T n) p m := by
      unfold Edge
      split
      · next r => exact le _ (next_valid v l) (reset_strict v l r)
      · exact ih _ (next_valid v l)
          (fun q w b => le q w (lt_of_lt_of_le b (budget_le v l)))
    rw [Block,Block]
    rintro ⟨nm,step⟩
    refine ⟨nm, fun has => ?_⟩
    have ability := step has
    by_cases t : p.turn = d
    · rw [if_pos t] at ability ⊢
      obtain ⟨m,l,e⟩ := ability
      exact ⟨m,l,pass m l e⟩
    · rw [if_neg t] at ability ⊢
      exact fun m l => pass m l (ability m l)

/-- Evaluating the operator from an initial set A. -/
def layers (d : Color) (A : Position → Prop) : Nat → Position → Prop
  | 0 => A
  | i+1 => Block d (layers d A i) 100

theorem squeeze (d : Color) (A : Position → Prop)
    (base : ∀ p, Valid p → budget p ≤ 2 → A p)
    (i : Nat) (p : Position) (v : Valid p) (bound : budget p ≤ (i : ℤ) + 2) :
    layers d A i p ↔ Safe d p := by
  induction i generalizing p with
  | zero =>
    have small : budget p ≤ 2 := by omega
    have dead := dead_of_material_le_two v ((material_le_budget p).trans small)
    exact ⟨fun _ a => a.canMate dead,fun _ => base p v small⟩
  | succ i ih =>
    rw [layers,← fixed d p]
    exact ⟨transfer d _ _ _ p v (fun q w h => (ih q w (by omega)).mp),
           transfer d _ _ _ p v (fun q w h => (ih q w (by omega)).mpr)⟩

/-- A lower certificate needs only closure, no prescribed terminal values. -/
def Certificate (d : Color) (S : Position → Prop) :=
  ∀ p, S p → Block d S 100 p

theorem sound (d : Color) (S : Position → Prop) (h : Certificate d S)
    (p : Position) (v : Valid p) (mem : S p) : Safe d p := by
  have up : ∀ i q, Valid q → S q → layers d (fun _ => True) i q := by
    intro i
    induction i with
    | zero => exact fun _ _ _ => True.intro
    | succ i ih =>
      intro q w a
      rw [layers]
      exact transfer d _ _ _ _ w (fun x u _ => ih x u) (h q a)
  exact (squeeze d (fun _ => True) (fun _ _ _ => trivial)
    (budget p).toNat p v (by omega)).mp (up _ _ v mem)

theorem cert_iff (d : Color) (p : Position) (v : Valid p) :
    Safe d p ↔ ∃ S : Position → Prop, S p ∧ Certificate d S :=
  ⟨fun a => ⟨Safe d,a,fun q => (fixed d q).mpr⟩,
   fun ⟨S,mem,h⟩ => sound d S h p v mem⟩

theorem root_blocks : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    ∀ d : Color, ∃ S : Position → Prop, S initial.pos ∧ ∀ p, S p → Block d S 100 p := by
  rw [ChessClockRoot.exact_root]
  constructor
  · intro h d
    apply (cert_iff d _ initial_valid).mp
    cases d
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨(cert_iff .white _ initial_valid).mpr (h .white),
      (cert_iff .black _ initial_valid).mpr (h .black)⟩

theorem at_start (d : Color) (A : Position → Prop)
    (base : ∀ p, Valid p → budget p ≤ 2 → A p) :
    layers d A 118 initial.pos ↔ Safe d initial.pos :=
  squeeze d A base 118 _ initial_valid (by rw [budget_initial]; decide)

theorem exact118 : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    layers .white (fun _ => True) 118 initial.pos ∧
    layers .black (fun _ => True) 118 initial.pos := by
  rw [at_start .white _ (fun _ _ _ => trivial),at_start .black _ (fun _ _ _ => trivial)]
  exact ChessClockRoot.exact_root

#print axioms root_blocks
#print axioms exact118
end ChessResetBlocks
