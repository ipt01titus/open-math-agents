import DomainIteration

/-! Interface to the already accepted R2.H3 proof. The five budget
premises below correspond to its public lemmas, so this adapter (and
the number 118) does not depend on reimplementing its Mathlib sums.
The standalone file verifies the implication; linking it to the
actual Mathlib modules still requires the official OMA project. -/
namespace ChessStaticThreshold
open ChessB7Rules

theorem exact118_from_budget (bounds : H3)
    (V : Position → Prop) (budget : Position → Int)
    (initValid : V initial.pos)
    (nextValid : ∀ p m, V p → Legal p m → V (play p m))
    (initBudget : budget initial.pos = 120)
    (liveBudget : ∀ p, V p → ¬ Dead p → 3 ≤ budget p)
    (monotone : ∀ p m, V p → Legal p m → budget (play p m) ≤ budget p)
    (strict : ∀ p m, V p → Legal p m → reset p m → budget (play p m) < budget p) :
    H2 ↔ iterate CombinedSeed 118 initial.pos := by
  let B : Position → Nat := fun p => (budget p - 3).toNat
  have rank : DomainRank V CombinedSeed B := by
    refine ⟨nextValid,combined_closed,combined_safe,?_⟩
    intro p m valid live legal nextLive
    have le := monotone p m valid legal
    have min := liveBudget (play p m) (nextValid p m valid legal)
      (fun dead => nextLive (.inl dead))
    refine ⟨?_,fun resetM => ?_⟩
    · dsimp [B]; omega
    · have lt := strict p m valid legal resetM
      dsimp [B]; omega
  apply domain_exact bounds rank initValid
  simp [B,initBudget]

-- With a closed seed, any proof that a start lies in the lower
-- iterate, even before round 118, already suffices without H3.
theorem combined_certificate (k : Nat) (h : iterate CombinedSeed k initial.pos) : H2 :=
  seeded_certificate combined_safe combined_closed k h

#print axioms exact118_from_budget
#print axioms combined_certificate
end ChessStaticThreshold
