import Mathlib

/-! Synchronised read-once scans and the semantics of scans in two variable orders. -/
namespace ClockTwoOrders

variable {Q : Type*} [DecidableEq Q]

/-- Every layer reads one fresh bit. A state may be a pair of states of two scanners. -/
def reachable (states : Finset Q) : List (Q → Bool → Q) → Finset Q
  | [] => states
  | f :: fs => reachable ((states.image (fun q => f q false)) ∪
      (states.image (fun q => f q true))) fs

/-- A path includes exactly one bit per transition layer. -/
inductive Path : List (Q → Bool → Q) → Q → Q → Prop where
  | nil (q) : Path [] q q
  | cons (f) (b : Bool) {fs q t} (tail : Path fs (f q b) t) : Path (f :: fs) q t

theorem reach_spec (states : Finset Q) (layers : List (Q → Bool → Q)) (t : Q) :
    t ∈ reachable states layers ↔ ∃ q ∈ states, Path layers q t := by
  induction layers generalizing states with
  | nil =>
    constructor
    · intro h; exact ⟨t, h, .nil t⟩
    · rintro ⟨q, h, p⟩; cases p; exact h
  | cons f fs ih =>
    rw [reachable, ih]
    constructor
    · rintro ⟨r, hr, p⟩
      rcases Finset.mem_union.mp hr with h | h
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
        exact ⟨q, hq, .cons f false p⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
        exact ⟨q, hq, .cons f true p⟩
    · rintro ⟨q, hq, p⟩
      cases p with
      | cons _ b tail =>
        refine ⟨f q b, ?_, tail⟩
        cases b
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)

variable {O V : Type*}
def clausesOK (clauses : List (List O)) (sign w : O → Bool) :=
  clauses.all (fun c => c.any (fun o => w o == sign o))

/-- The second ordering groups all occurrences of the same original variable. -/
def groupOK (w : O → Bool) : List O → Bool
  | [] => true
  | o :: os => os.all (fun i => w i == w o)

theorem group_spec (w : O → Bool) (g : List O) : groupOK w g = true ↔
    ∀ a ∈ g, ∀ b ∈ g, w a = w b := by
  cases g with
  | nil => simp [groupOK]
  | cons o os =>
    simp only [groupOK, List.all_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h a ha b hb
      have hh (i : O) (hi : i = o ∨ i ∈ os) : w i = w o := hi.elim (fun e => e ▸ rfl) (h i)
      exact (hh a ha).trans (hh b hb).symm
    · intro h i hi
      exact h i (Or.inr hi) o (Or.inl rfl)

theorem two_orders_sat (cs : List (List O)) (owner : O → V) (sign : O → Bool)
    (group : V → List O) (covers : ∀ v o, o ∈ group v ↔ owner o = v) :
    (∃ w, clausesOK cs sign w = true ∧ ∀ v, groupOK w (group v) = true) ↔
    ∃ x : V → Bool, clausesOK cs sign (fun o => x (owner o)) = true := by
  classical
  constructor
  · rintro ⟨w, hw, hg⟩
    let x (v : V) := decide (∃ a, owner a = v ∧ w a = true)
    have hx (o : O) : x (owner o) = w o := by
      cases he : w o with
      | true => simpa [x] using (show ∃ a, owner a = owner o ∧ w a = true from ⟨o, rfl, he⟩)
      | false =>
        have hn : ¬∃ a, owner a = owner o ∧ w a = true := by
          rintro ⟨a, ha, hwa⟩
          have eq := (group_spec w _).mp (hg (owner o)) a ((covers _ _).mpr ha)
            o ((covers _ _).mpr rfl)
          simp [hwa, he] at eq
        simp [x, hn]
    exact ⟨x, by simpa only [hx] using hw⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun o => x (owner o), hx, fun v => (group_spec _ _).mpr ?_⟩
    intro a ha b hb
    rw [(covers v a).mp ha, (covers v b).mp hb]

#print axioms reach_spec
#print axioms group_spec
#print axioms two_orders_sat
end ClockTwoOrders
