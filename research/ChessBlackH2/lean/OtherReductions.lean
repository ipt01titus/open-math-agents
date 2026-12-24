import BlackH2
import OMAReductions.R_wp_first_move_advantage_in_chess_R1
import OMAReductions.R_wp_first_move_advantage_in_chess_R3
import Prefix

/-! The three Black-side obligations are interchangeable. The White-side
obligations are not assumed. Also connect a refutation to the prefix cost. -/
namespace BlackH2
open OMA.S_wp_first_move_advantage_in_chess OMA.R_wp_first_move_advantage_in_chess_R2
open ChessBoundedSearch ChessClockAttack

theorem exact_R1 : H2 ↔ OMA.R_wp_first_move_advantage_in_chess_R1.H2 := by
  rw [exact_nonloss]
  constructor
  · intro h
    refine ⟨{g | Guarantees .black (nonloss .black) g}, h, ?_⟩
    intro g safe
    change Guarantees .black (nonloss .black) g at safe
    have test := necessary .black 1 safe
    rw [Held] at test
    refine ⟨fun turn mat => test.1 mat turn,?_⟩
    intro live
    cases safe with
    | ended e _ => exact (live _ e).elim
    | claim _ t c _ => exact ⟨fun _ => .inl c,fun w => by rw [t] at w; contradiction⟩
    | move m _ t l child =>
      exact ⟨fun _ => .inr ⟨m,l,child⟩,fun w => by rw [t] at w; contradiction⟩
    | reply _ t _ next => exact ⟨fun b => (t b).elim,fun _ => next⟩
  · rintro ⟨S,root,step⟩
    exact OMA.R_wp_first_move_advantage_in_chess_R1.region_suffices .black S step initial root

theorem exact_R3 : H2 ↔ OMA.R_wp_first_move_advantage_in_chess_R3.H2 := by
  classical
  constructor
  · intro h
    have nonempty (p : Position) : ∃ k : Nat, ¬ Attack .black p k ∨ k = 151 :=
      ⟨151,.inr rfl⟩
    let L (p : Position) := Nat.find (nonempty p)
    have low {p : Position} {k : Nat} (ok : ¬ Attack .black p k) : L p ≤ k :=
      Nat.find_min' (nonempty p) (.inl ok)
    refine ⟨L,Nat.eq_zero_of_le_zero (low (exact_attack.mp h)),
      fun p => Nat.find_min' (nonempty p) (.inr rfl),?_⟩
    intro p bound
    have safe : ¬ Attack .black p (L p) :=
      (Nat.find_spec (nonempty p)).resolve_right (show L p ≠ 151 by omega)
    obtain ⟨ok,step⟩ := ChessClockRegions.complement_closed .black p _ safe
    refine ⟨ok,?_⟩
    intro under has
    have next := step under has
    dsimp only
    by_cases turn : p.turn = .black
    · rw [if_pos turn] at next ⊢
      rcases next with now | ⟨m,l,soon|free⟩
      · exact .inl now
      · exact .inr ⟨m,l,.inl soon⟩
      · exact .inr ⟨m,l,.inr (low free)⟩
    · rw [if_neg turn] at next ⊢
      exact fun m hm => low (next m hm)
  · rintro ⟨L,root,_,step⟩
    apply exact_nonloss.mpr
    apply OMA.R_wp_first_move_advantage_in_chess_R3.threshold_suffices .black L step initial
    rw [root]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩

open WhitePrefix in
theorem counterexample_prefix (h : ¬ H2) (n : Nat) :
    ∃ k, Tree canonical initial n k ∧ cost canonical n initial.pos ≤ k :=
  WhitePrefix.necessary _ _ (exact_counterexample.mp h)

#print axioms exact_R1
#print axioms exact_R3
#print axioms counterexample_prefix
end BlackH2
