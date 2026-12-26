import LandingBudget

/-! Composition for the new acyclic c6/Qc8/Qxb8 certificate.
The source phase may exit into any independent continuation, or into
the next phase at the unchanged budgets. No induction on the number
of uncharged waits is assumed. The actual C++ phase test remains a
separate obligation from this theorem in the true chess rules. -/
namespace ChessStaticThreshold
open ChessB7Rules

theorem handoff_closed (A B : Position → Prop) (d q : Nat)
    (step : PairRule A B d q) (safe : ∀ p, B p → AllRounds p d q) :
    ∀ p, A p → AllRounds p d q := by
  intro p hp
  refine ⟨(step p hp).1,fun n => ?_⟩
  cases n with
  | zero => trivial
  | succ n =>
    intro positive m hm charge
    obtain ⟨nm,rule⟩ := (step p hp).2 positive m hm charge
    refine ⟨nm,fun more has => ?_⟩
    obtain ⟨r,hr,done⟩ := rule more has
    refine ⟨r,hr,?_⟩
    rcases done with ok | ⟨ed,eq,hb⟩
    · exact ok.2 n
    · rw [ed,eq]
      exact (safe _ hb).2 n

theorem two_handoffs (A B C : Position → Prop) (d q : Nat)
    (ab : PairRule A B d q) (bc : PairRule B C d q)
    (last : ∀ p, C p → AllRounds p d q) :
    ∀ p, A p → AllRounds p d q :=
  handoff_closed A B d q ab (handoff_closed B C d q bc last)

-- Variable-budget coinduction for an arbitrary graph of abstract
-- obligations. Every accepted edge may reduce the landing or capture
-- budget, or leave both unchanged. This generalizes the fixed-budget
-- hub and does not require an acyclic graph.
def BudgetRule (A : Position → Nat → Nat → Prop) : Prop :=
  ∀ p d q, A p d q → p.turn = .white ∧
    (0 < d → ∀ m, Legal p m → landingCapture p m ≤ q →
      NotLost (play p m) ∧
      (0 < d-landing m → (∃ r, Legal (play p m) r) →
        ∃ r, Legal (play p m) r ∧
          A (play (play p m) r) (d-landing m) (q-landingCapture p m)))

theorem budget_hub_closed (A : Position → Nat → Nat → Prop)
    (rule : BudgetRule A) : ∀ p d q, A p d q → AllRounds p d q := by
  have inv (n : Nat) : ∀ p d q, A p d q → Rounds n p d q := by
    induction n with
    | zero => intro p d q h; trivial
    | succ n ih =>
      intro p d q h positive m hm charge
      obtain ⟨nm,r⟩ := (rule p d q h).2 positive m hm charge
      refine ⟨nm,fun more has => ?_⟩
      obtain ⟨r,hr,ha⟩ := r more has
      exact ⟨r,hr,ih _ _ _ ha⟩
  exact fun p d q h => ⟨(rule p d q h).1,fun n => inv n p d q h⟩

#print axioms handoff_closed
#print axioms two_handoffs
#print axioms budget_hub_closed
end ChessStaticThreshold
