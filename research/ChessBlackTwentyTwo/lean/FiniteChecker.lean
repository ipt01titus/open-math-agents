import ExactMoves

/-! Executable minimax for exactly the finite landing/capture/wait
budget, linked to the propositions used by the earlier reductions. -/
namespace ChessStaticThreshold
open ChessB7Rules ChessB7Decisions

def everyMove (p : Position) (f : Move → Bool) : Bool :=
  (legalMoves p).all f

theorem everyMove_iff (p : Position) (f : Move → Bool) :
    everyMove p f = true ↔ ∀ m, Legal p m → f m = true := by
  simp only [everyMove,List.all_eq_true,mem_legalMoves]

def someMove (p : Position) (f : Move → Bool) : Bool :=
  (legalMoves p).any f

theorem someMove_iff (p : Position) (f : Move → Bool) :
    someMove p f = true ↔ ∃ m, Legal p m ∧ f m = true := by
  simp only [someMove,List.any_eq_true,mem_legalMoves]

def replyB (p : Position) (f : Move → Bool) : Bool :=
  (legalMoves p).isEmpty || someMove p f

theorem replyB_iff (p : Position) (f : Move → Bool) :
    replyB p f = true ↔ ((∃ m, Legal p m) → ∃ m, Legal p m ∧ f m = true) := by
  classical
  rw [replyB,Bool.or_eq_true,legal_empty,someMove_iff]
  constructor
  · intro h has
    rcases h with no | yes
    · exact (no has).elim
    · exact yes
  · intro h
    by_cases has : ∃ m, Legal p m
    · exact Or.inr (h has)
    · exact Or.inl has

def blackStepB (p : Position) (d : Nat) (f : Move → Bool) : Bool :=
  notLostB p && (if 0 < d then replyB p f else true)

theorem blackStepB_iff (p : Position) (d : Nat) (f : Move → Bool) :
    blackStepB p d f = true ↔ NotLost p ∧ (0 < d → (∃ m, Legal p m) →
      ∃ m, Legal p m ∧ f m = true) := by
  by_cases h : 0 < d
  · simp [blackStepB,h,notLostB_iff,replyB_iff]
  · simp [blackStepB,h,notLostB_iff]

def whiteB : Nat → Position → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | n+1, p, d, q, w =>
    if 0 < d then everyMove p fun m =>
      if landingCapture p m ≤ q ∧ lowerCharge m ≤ w then
        blackStepB (play p m) (d-landing m) fun r =>
          whiteB n (play (play p m) r) (d-landing m)
            (q-landingCapture p m) (w-lowerCharge m)
      else true
    else true

theorem whiteB_iff (n : Nat) (p : Position) (d q w : Nat) :
    whiteB n p d q w = true ↔ BRounds n p d q w := by
  induction n generalizing p d q w with
  | zero => simp [whiteB,BRounds]
  | succ n ih =>
    by_cases h : 0 < d
    · rw [whiteB,if_pos h,everyMove_iff,BRounds]
      constructor
      · intro all _ m hm cap low
        have c := all m hm
        rw [if_pos ⟨cap,low⟩,blackStepB_iff] at c
        refine ⟨c.1,fun pos has => ?_⟩
        obtain ⟨r,hr,proof⟩ := c.2 pos has
        exact ⟨r,hr,(ih _ _ _ _).mp proof⟩
      · intro all m hm
        by_cases charge : landingCapture p m ≤ q ∧ lowerCharge m ≤ w
        · rw [if_pos charge,blackStepB_iff]
          obtain ⟨nm,rule⟩ := all h m hm charge.1 charge.2
          refine ⟨nm,fun pos has => ?_⟩
          obtain ⟨r,hr,proof⟩ := rule pos has
          exact ⟨r,hr,(ih _ _ _ _).mpr proof⟩
        · simp [charge]
    · simp [whiteB,h,BRounds]

def finiteB (p : Position) (d q w : Nat) : Bool := whiteB (d+w) p d q w

theorem finiteB_iff (p : Position) (d q w : Nat) :
    finiteB p d q w = true ↔ FiniteRounds p d q w := whiteB_iff _ _ _ _ _

def blackRootB (p : Position) (d q w : Nat) : Bool :=
  blackStepB p d fun r => finiteB (play p r) d q w

theorem blackRootB_iff (p : Position) (d q w : Nat) :
    blackRootB p d q w = true ↔ BlackRoot p d q w := by
  simp only [blackRootB,blackStepB_iff,BlackRoot,finiteB_iff]

-- A positive answer can be reused componentwise at smaller budgets;
-- a negative answer can be reused at larger budgets.
theorem blackB_down (p : Position) {d e q r w v : Nat}
    (de : d ≤ e) (qr : q ≤ r) (wv : w ≤ v) (h : blackRootB p e r v = true) :
    blackRootB p d q w = true :=
  (blackRootB_iff _ _ _ _).mpr (black_root_mono p de qr wv ((blackRootB_iff _ _ _ _).mp h))

theorem blackB_up_false (p : Position) {d e q r w v : Nat}
    (de : d ≤ e) (qr : q ≤ r) (wv : w ≤ v) (h : blackRootB p d q w = false) :
    blackRootB p e r v = false := by
  cases h' : blackRootB p e r v with
  | false => rfl
  | true => have c := blackB_down p de qr wv h'; simp [h] at c

#print axioms whiteB_iff
#print axioms blackRootB_iff
#print axioms blackB_down
#print axioms blackB_up_false
end ChessStaticThreshold
