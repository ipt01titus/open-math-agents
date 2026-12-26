import PairClosure

/-! Exact meaning of an additional finite allowance on lower-half
White moves. The finite allowance is not confused with unlimited waiting.
Componentwise monotonicity justifies dominance caching in exact search. -/
namespace ChessStaticThreshold
open ChessB7Rules

def lowerCharge (m : Move) : Nat := 1 - landing m
theorem landing_pair (m : Move) :
    (landing m = 1 ∧ lowerCharge m = 0) ∨ (landing m = 0 ∧ lowerCharge m = 1) := by
  unfold lowerCharge landing
  split <;> simp

def BRounds : Nat → Position → Nat → Nat → Nat → Prop
  | 0, _, _, _, _ => True
  | n+1, p, d, q, w => 0 < d → ∀ m, Legal p m →
    landingCapture p m ≤ q → lowerCharge m ≤ w →
      NotLost (play p m) ∧
        (0 < d - landing m → (∃ r, Legal (play p m) r) →
          ∃ r, Legal (play p m) r ∧ BRounds n (play (play p m) r)
            (d-landing m) (q-landingCapture p m) (w-lowerCharge m))

def FiniteRounds (p : Position) (d q w : Nat) : Prop :=
  BRounds (d+w) p d q w

theorem brounds_mono (n : Nat) {d e q r w v : Nat} (p : Position)
    (de : d ≤ e) (qr : q ≤ r) (wv : w ≤ v) :
    BRounds n p e r v → BRounds n p d q w := by
  induction n generalizing p d e q r w v with
  | zero => intro _; trivial
  | succ n ih =>
    intro h pos m legal capture lower
    obtain ⟨nm,step⟩ := h (by omega) m legal (by omega) (by omega)
    refine ⟨nm,fun more has => ?_⟩
    obtain ⟨reply,hr,child⟩ := step (by omega) has
    exact ⟨reply,hr,ih _ (by omega) (by omega) (by omega) child⟩

theorem brounds_depth (n k : Nat) (nk : n ≤ k) (p : Position) (d q w : Nat) :
    BRounds k p d q w → BRounds n p d q w := by
  induction k generalizing n p d q w with
  | zero =>
    have : n = 0 := by omega
    subst n
    exact id
  | succ k ih =>
    cases n with
    | zero => intro _; trivial
    | succ n =>
      intro h pos m legal capture lower
      obtain ⟨nm,step⟩ := h pos m legal capture lower
      refine ⟨nm,fun more has => ?_⟩
      obtain ⟨r,hr,child⟩ := step more has
      exact ⟨r,hr,ih _ (by omega) _ _ _ _ child⟩

theorem finite_mono {d e q r w v : Nat} (p : Position)
    (de : d ≤ e) (qr : q ≤ r) (wv : w ≤ v) :
    FiniteRounds p e r v → FiniteRounds p d q w := by
  intro h
  exact brounds_mono _ p de qr wv (brounds_depth _ _ (by omega) _ _ _ _ h)

theorem rounds_to_bounded (n : Nat) (p : Position) (d q w : Nat) :
    Rounds n p d q → BRounds n p d q w := by
  induction n generalizing p d q w with
  | zero => intro _; trivial
  | succ n ih =>
    intro h pos m legal capture _
    obtain ⟨nm,step⟩ := h pos m legal capture
    refine ⟨nm,fun more has => ?_⟩
    obtain ⟨r,hr,child⟩ := step more has
    exact ⟨r,hr,ih _ _ _ _ child⟩

theorem bounded_to_rounds (n : Nat) (p : Position) (d q w : Nat) (enough : n ≤ w) :
    BRounds n p d q w → Rounds n p d q := by
  induction n generalizing p d q w with
  | zero => intro _; trivial
  | succ n ih =>
    intro h pos m legal capture
    have low : lowerCharge m ≤ w := by
      rcases landing_pair m with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
    obtain ⟨nm,step⟩ := h pos m legal capture low
    refine ⟨nm,fun more has => ?_⟩
    obtain ⟨r,hr,child⟩ := step more has
    have enough' : n ≤ w-lowerCharge m := by
      rcases landing_pair m with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
    exact ⟨r,hr,ih _ _ _ _ enough' child⟩

theorem finite_all_iff (p : Position) (d q : Nat) :
    (∀ w, FiniteRounds p d q w) ↔ ∀ n, Rounds n p d q := by
  constructor
  · intro h n
    exact bounded_to_rounds n p d q n (Nat.le_refl _)
      (brounds_depth n (d+n) (by omega) _ _ _ _ (h n))
  · exact fun h w => rounds_to_bounded _ _ _ _ _ (h (d+w))

-- No separate depth counter is necessary: each allowed White move
-- consumes exactly one unit of the sum d+w.
theorem finite_step (p : Position) (d q w : Nat) :
    FiniteRounds p d q w ↔
      (0 < d → ∀ m, Legal p m → landingCapture p m ≤ q → lowerCharge m ≤ w →
        NotLost (play p m) ∧
          (0 < d-landing m → (∃ r, Legal (play p m) r) →
            ∃ r, Legal (play p m) r ∧ FiniteRounds (play (play p m) r)
              (d-landing m) (q-landingCapture p m) (w-lowerCharge m))) := by
  unfold FiniteRounds
  cases h : d+w with
  | zero =>
    have zd : d=0 := by omega
    simp [BRounds,zd]
  | succ n =>
    simp only [BRounds]
    constructor <;> intro H pos m legal capture lower <;>
      obtain ⟨nm,step⟩ := H pos m legal capture lower <;>
      refine ⟨nm,fun more has => ?_⟩ <;>
      obtain ⟨r,hr,child⟩ := step more has <;>
      refine ⟨r,hr,?_⟩
    all_goals
      have eq : d-landing m+(w-lowerCharge m)=n := by
        rcases landing_pair m with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
      simpa only [eq] using child


-- The exact solver may also cap the capture allowance by the number
-- of upper landings. No legal path can spend more captures than landings.
theorem capture_le_landing (p : Position) (m : Move) :
    landingCapture p m ≤ landing m := by
  unfold landingCapture landing
  split <;> rename_i h
  · have rank := h.1
    simp [rank]
  · split <;> simp

theorem brounds_extra_captures (n : Nat) (p : Position) (d q w : Nat)
    (qd : d ≤ q) : BRounds n p d d w → BRounds n p d q w := by
  induction n generalizing p d q w with
  | zero => intro _; trivial
  | succ n ih =>
    intro h pos m legal _ lower
    have le := capture_le_landing p m
    have one : landing m ≤ 1 := by
      rcases landing_pair m with ⟨hl,_⟩ | ⟨hl,_⟩ <;> omega
    obtain ⟨nm,step⟩ := h pos m legal (by omega) lower
    refine ⟨nm,fun more has => ?_⟩
    obtain ⟨r,hr,child⟩ := step more has
    refine ⟨r,hr,ih _ _ _ _ (by omega) ?_⟩
    exact brounds_mono _ _ (Nat.le_refl _) (by omega) (Nat.le_refl _) child

theorem finite_cap_min (p : Position) (d q w : Nat) :
    FiniteRounds p d (min q d) w ↔ FiniteRounds p d q w := by
  constructor
  · by_cases h : q ≤ d
    · simp [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega : d ≤ q)]
      exact brounds_extra_captures _ _ _ _ _ (by omega)
  · exact finite_mono _ (Nat.le_refl _) (Nat.min_le_left _ _) (Nat.le_refl _)

def BlackRoot (p : Position) (d q w : Nat) : Prop :=
  NotLost p ∧ (0 < d → (∃ m, Legal p m) → ∃ m, Legal p m ∧
    FiniteRounds (play p m) d q w)

theorem black_root_mono {d e q r w v : Nat} (p : Position)
    (de : d ≤ e) (qr : q ≤ r) (wv : w ≤ v) :
    BlackRoot p e r v → BlackRoot p d q w := by
  rintro ⟨nm,step⟩
  refine ⟨nm,fun pos has => ?_⟩
  obtain ⟨m,hm,ok⟩ := step (by omega) has
  exact ⟨m,hm,finite_mono _ de qr wv ok⟩

theorem black_root_cap_min (p : Position) (d q w : Nat) :
    BlackRoot p d (min q d) w ↔ BlackRoot p d q w := by
  constructor <;> rintro ⟨nm,step⟩ <;> refine ⟨nm,fun pos has => ?_⟩ <;>
    obtain ⟨m,hm,ok⟩ := step pos has
  · exact ⟨m,hm,(finite_cap_min _ _ _ _).mp ok⟩
  · exact ⟨m,hm,(finite_cap_min _ _ _ _).mpr ok⟩

#print axioms finite_cap_min
#print axioms black_root_mono
#print axioms black_root_cap_min

#print axioms finite_mono
#print axioms finite_all_iff
#print axioms finite_step
end ChessStaticThreshold
