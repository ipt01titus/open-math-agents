import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! Signed exact-one residuals: incidence equations of the doubled matching graph.
    A sign-normalized bit is the truth of the first occurrence of a variable.
    S, E and O index singletons, equal-sign pairs and opposite-sign pairs. -/
namespace OMA.SATMatchingCore

inductive Port (S E O : Type) where
  | single : S → Port S E O
  | same : E → Bool → Port S E O
  | opp : O → Bool → Port S E O

variable {S E O C : Type}
abbrev P := Port S E O

structure Values (S E O : Type) where
  single : S → Bool
  same : E → Bool
  opp : O → Bool

def external (v : Values S E O) : P (S := S) (E := E) (O := O) → Bool
  | .single i => v.single i
  | .same i _ => v.same i
  | .opp i false => v.opp i
  | .opp i true => !(v.opp i)

/-- The fields select graph edges. ext edges join a clause to its occurrence port;
    twin edges join singleton ports across copies; join and spoke edges are internal. -/
structure Edges (S E O : Type) where
  ext : Bool → Port S E O → Bool
  twin : S → Bool
  join : Bool → E → Bool
  spoke : Bool → O → Bool → Bool

/-- At each port or sign-change center exactly one of its two incident edges is used.
    At a clause vertex rows requires exactly one external edge, or zero at covered rows. -/
def Perfect (rows : (Port S E O → Bool) → Prop) (g : Edges S E O) : Prop :=
  (∀ side, rows (g.ext side)) ∧
  (∀ side i, g.ext side (.single i) = !(g.twin i)) ∧
  (∀ side i j, g.ext side (.same i j) = !(g.join side i)) ∧
  (∀ side i j, g.ext side (.opp i j) = !(g.spoke side i j)) ∧
  (∀ side i, g.spoke side i true = !(g.spoke side i false))

def encode (v : Values S E O) : Edges S E O where
  ext := fun _ => external v
  twin := fun i => !(v.single i)
  join := fun _ i => !(v.same i)
  spoke := fun _ i j => !(external v (.opp i j))

def decode (g : Edges S E O) (side : Bool) : Values S E O where
  single := fun i => g.ext side (.single i)
  same := fun i => g.ext side (.same i false)
  opp := fun i => g.ext side (.opp i false)

theorem encode_perfect (rows : (Port S E O → Bool) → Prop) (v : Values S E O)
    (h : rows (external v)) : Perfect rows (encode v) := by
  refine ⟨fun _ => h, ?_, ?_, ?_, ?_⟩
  · intro s i; simp [encode, external]
  · intro s i j; simp [encode, external]
  · intro s i j; simp [encode]
  · intro s i; simp [encode, external]

theorem decode_side (rows : (Port S E O → Bool) → Prop) (g : Edges S E O)
    (h : Perfect rows g) (side : Bool) : external (decode g side) = g.ext side := by
  obtain ⟨_, _, he, ho, hc⟩ := h
  funext p
  cases p with
  | single i => rfl
  | same i j => exact (he side i false).trans (he side i j).symm
  | opp i j =>
    cases j with
    | false => rfl
    | true =>
      change (!(g.ext side (.opp i false))) = g.ext side (.opp i true)
      rw [ho side i false, ho side i true, hc side i]

theorem sat_iff_perfect (rows : (Port S E O → Bool) → Prop) :
    (∃ v, rows (external v)) ↔ ∃ g, Perfect rows g := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨encode v, encode_perfect rows v h⟩
  · rintro ⟨g,h⟩
    exact ⟨decode g false, (decode_side rows g h false) ▸ h.1 false⟩

/-- List positions count separately, even for signed repeated input literals.
    For the graph interpretation each distinct port is listed once across all rows. -/
def demands (ports : C → List (Port S E O)) (covered : C → Bool)
    (lit : Port S E O → Bool) : Prop :=
  ∀ c, ((ports c).filter lit).length + (covered c).toNat = 1

theorem residual_iff_graph (ports : C → List (Port S E O)) (covered : C → Bool) :
    (∃ v, demands ports covered (external v)) ↔ ∃ g, Perfect (demands ports covered) g :=
  sat_iff_perfect _

def one (a b c : Bool) : Prop := a.toNat + b.toNat + c.toNat = 1

/-- Once parity has forced the c-bits to agree, these four rows alone
    refute the signed cyclic example for every k ≥ 3. -/
theorem signed_core_impossible :
    ∀ c a b d e : Bool,
    ¬ (one (!a) b (!c) ∧ one a (!b) (!c) ∧
       one (!d) (!e) c ∧ one d e c) := by
  unfold one
  decide

theorem positive_row (c a b : Bool) :
    one a b c ↔ (if c then a = false ∧ b = false else b = !a) := by
  unfold one
  revert c a b
  decide


def parity (a b c : Bool) : Prop := ((a.xor b).xor c) = true

private theorem parity_last : ∀ a b c d : Bool, parity a b c → parity a b d → c = d := by
  unfold parity
  decide

private theorem parity_solve : ∀ a b c : Bool, parity a b c ↔ b = (if c then a else !a) := by
  unfold parity
  decide

theorem flip_two : ∀ a b c : Bool,
    (parity (!a) (!b) c ↔ parity a b c) ∧
    (parity (!a) b (!c) ↔ parity a b c) ∧
    (parity a (!b) (!c) ↔ parity a b c) := by
  unfold parity
  decide

variable {I : Type}

def CycleParity (step : I → I) (a b c : I → Bool) : Prop :=
  ∀ i, parity (a i) (b i) (c i) ∧
    parity (a i) (b i) (c (step i)) ∧ parity (a i) (b i) (c (step (step i)))

/-- The parameter q and the free a-bits describe the entire affine relaxation.
    A cyclic shift has the stated orbit property. -/
theorem cycle_parameters (step : I → I) (base : I)
    (orbit : ∀ f : I → Bool, (∀ i, f i = f (step i)) → ∀ i, f i = f base)
    (a b c : I → Bool) :
    CycleParity step a b c ↔
      (∀ i, c i = c base) ∧ (∀ i, b i = (if c base then a i else !(a i))) := by
  constructor
  · intro h
    have hc := orbit c (fun i => parity_last _ _ _ _ (h i).1 (h i).2.1)
    exact ⟨hc, fun i => (hc i) ▸ (parity_solve _ _ _).mp (h i).1⟩
  · rintro ⟨hc,hb⟩ i
    have h := (parity_solve (a i) (b i) (c base)).mpr (hb i)
    simpa only [hc i, hc (step i), hc (step (step i))] using And.intro h (And.intro h h)

/-- Successor visits the whole residue class cycle. -/
theorem zmod_orbit (k : ℕ) [NeZero k] (f : ZMod k → Bool)
    (h : ∀ i, f i = f (i+1)) (i : ZMod k) : f i = f 0 := by
  have hn : ∀ n : ℕ, f (n : ZMod k) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← h]
      exact ih
  simpa only [ZMod.natCast_zmod_val] using hn i.val

abbrev Triple (I : Type) := (I → Bool) × (I → Bool) × (I → Bool)

def Feasible (k : ℕ) := {w : Triple (ZMod k) //
  CycleParity (fun i => i + 1) w.1 w.2.1 w.2.2}

def paramEquiv (k : ℕ) [NeZero k] : Feasible k ≃ Bool × (ZMod k → Bool) where
  toFun w := (w.val.2.2 0, w.val.1)
  invFun x := ⟨(x.2, fun i => if x.1 then x.2 i else !(x.2 i), fun _ => x.1),
    (cycle_parameters _ 0 (zmod_orbit k) ..).mpr ⟨fun _ => rfl, fun _ => rfl⟩⟩
  left_inv := by
    rintro ⟨⟨a,b,c⟩, hw⟩
    obtain ⟨hc,hb⟩ := (cycle_parameters _ 0 (zmod_orbit k) a b c).mp hw
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Prod.ext (funext fun i => (hb i).symm) (funext fun i => (hc i).symm)
  right_inv := by rintro ⟨q,a⟩; rfl

theorem parity_card (k : ℕ) [NeZero k] : Nat.card (Feasible k) = 2^(k+1) := by
  rw [Nat.card_congr (paramEquiv k), Nat.card_eq_fintype_card]
  simp [Fintype.card_pi, pow_succ, Nat.mul_comm]

inductive Twist where | plain | ab | ac | bc

def twisted : Twist → Bool → Bool → Bool → Prop
  | .plain, a,b,c => one a b c
  | .ab, a,b,c => one (!a) (!b) c
  | .ac, a,b,c => one (!a) b (!c)
  | .bc, a,b,c => one a (!b) (!c)

theorem forget_sign_pair (t : Twist) : ∀ a b c : Bool, twisted t a b c → parity a b c := by
  cases t <;> unfold twisted one parity <;> decide

def signedRows (k : ℕ) (a b c : ZMod k → Bool) : Prop :=
  ∀ i, twisted (if i=0 then .ac else if i=1 then .ab else .plain) (a i) (b i) (c i) ∧
       twisted (if i=0 then .bc else .plain) (a i) (b i) (c (i+1)) ∧
       twisted .plain (a i) (b i) (c ((i+1)+1))

theorem signed_cycle_unsat (k : ℕ) [NeZero k] [Nontrivial (ZMod k)] (a b c : ZMod k → Bool) :
    ¬ signedRows k a b c := by
  intro h
  have hp : CycleParity (fun i => i+1) a b c := fun i =>
    ⟨forget_sign_pair _ _ _ _ (h i).1, forget_sign_pair _ _ _ _ (h i).2.1,
     forget_sign_pair _ _ _ _ (h i).2.2⟩
  have hc := ((cycle_parameters _ 0 (zmod_orbit k) a b c).mp hp).1
  apply signed_core_impossible (c 0) (a 0) (b 0) (a 1) (b 1)
  exact ⟨by simpa [twisted] using (h 0).1,
         by simpa [twisted, hc 1] using (h 0).2.1,
         by simpa [twisted, one_ne_zero, hc 1] using (h 1).1,
         by simpa [twisted, one_ne_zero, hc (1+1)] using (h 1).2.1⟩

def positiveRows (k : ℕ) (a b c : ZMod k → Bool) : Prop :=
  ∀ i, one (a i) (b i) (c i) ∧ one (a i) (b i) (c (i+1)) ∧ one (a i) (b i) (c ((i+1)+1))

theorem positive_classification (k : ℕ) [NeZero k] (a b c : ZMod k → Bool) :
    positiveRows k a b c ↔
      (∀ i, c i = false ∧ b i = !(a i)) ∨
      (∀ i, c i = true ∧ a i = false ∧ b i = false) := by
  constructor
  · intro h
    have hp : CycleParity (fun i => i+1) a b c := fun i =>
      ⟨forget_sign_pair .plain _ _ _ (h i).1, forget_sign_pair .plain _ _ _ (h i).2.1,
       forget_sign_pair .plain _ _ _ (h i).2.2⟩
    have hc := ((cycle_parameters _ 0 (zmod_orbit k) a b c).mp hp).1
    cases h0 : c 0 with
    | false =>
      left
      intro i
      have e := (hc i).trans h0
      exact ⟨e, by simpa [e] using (positive_row _ _ _).mp (h i).1⟩
    | true =>
      right
      intro i
      have e := (hc i).trans h0
      exact ⟨e, by simpa [e] using (positive_row _ _ _).mp (h i).1⟩
  · rintro (h|h) i
    · simp [positive_row, (h i).1, (h (i+1)).1, (h ((i+1)+1)).1, (h i).2]
    · simp [positive_row, (h i).1, (h (i+1)).1, (h ((i+1)+1)).1, (h i).2.1, (h i).2.2]

end OMA.SATMatchingCore

#print axioms OMA.SATMatchingCore.encode_perfect
#print axioms OMA.SATMatchingCore.decode_side
#print axioms OMA.SATMatchingCore.sat_iff_perfect
#print axioms OMA.SATMatchingCore.residual_iff_graph
#print axioms OMA.SATMatchingCore.signed_core_impossible
#print axioms OMA.SATMatchingCore.positive_row

#print axioms OMA.SATMatchingCore.flip_two
#print axioms OMA.SATMatchingCore.cycle_parameters
#print axioms OMA.SATMatchingCore.zmod_orbit
#print axioms OMA.SATMatchingCore.parity_card
#print axioms OMA.SATMatchingCore.signed_cycle_unsat
#print axioms OMA.SATMatchingCore.positive_classification
