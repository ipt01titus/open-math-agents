import PNPScanCrossings
/-! Excursions on a writable tape half may take arbitrarily many local steps.
Only the control message crosses the cut. The left/right memories may be infinite types. -/
namespace ScanHalfVisits

inductive Local (H Q : Type)
  | stay (q : Q) (h : H)
  | cross (q : Q) (h : H)
  | stop (b : Bool)

inductive End (H Q : Type)
  | cross (q : Q) (h : H)
  | stop (b : Bool)

inductive Visit {H Q : Type} (step : H → Q → Local H Q → Prop) : H → Q → End H Q → Prop
  | stop {h q b} : step h q (.stop b) → Visit step h q (.stop b)
  | cross {h q q' h'} : step h q (.cross q' h') → Visit step h q (.cross q' h')
  | stay {h q q' h' o} : step h q (.stay q' h') → Visit step h' q' o → Visit step h q o

variable {L R Q : Type} (left : L → Q → Local L Q → Prop) (right : R → Q → Local R Q → Prop)

def Runs (s : Bool) (l : L) (r : R) (q : Q) : List Q → Bool → Prop
  | [], z => if s then Visit left l q (.stop z) else Visit right r q (.stop z)
  | t::ts, z => if s then ∃ l', Visit left l q (.cross t l') ∧ Runs false l' r t ts z
                      else ∃ r', Visit right r q (.cross t r') ∧ Runs true l r' t ts z

theorem mix (s : Bool) (a c : L) (b d : R) (q : Q) (ts : List Q) (z : Bool) :
    Runs left right s a b q ts z → Runs left right s c d q ts z →
    Runs left right s a d q ts z := by
  induction ts generalizing s a b c d q with
  | nil =>
    intro h h'
    cases s
    · exact h'
    · exact h
  | cons t ts ih =>
    cases s <;> simp only [Runs,Bool.false_eq_true,if_false,if_true]
    · rintro ⟨b',_,h⟩ ⟨d',step,h'⟩
      exact ⟨d',step,ih true a c b' d' t h h'⟩
    · rintro ⟨a',step,h⟩ ⟨c',_,h'⟩
      exact ⟨a',step,ih false a' c' b d t h h'⟩

theorem diagonal_injective {X : Type} (a : X → L) (b : X → R) (q : Q)
    (code : X → List Q) (rejects : ∀ i, Runs left right true (a i) (b i) q (code i) false)
    (correct : ∀ i j t, Runs left right true (a i) (b j) q t false → i=j) :
    Function.Injective code := by
  intro i j eq
  exact correct i j _ (mix left right true _ _ _ _ q (code i) false (rejects i) (eq ▸ rejects j))

/-- Each unit movement is chargeable at most once across the chosen boundaries. -/
theorem charge {C : Type} [Fintype C] [DecidableEq C] (moves : List (Option C)) :
    ∑ c : C, moves.count (some c) ≤ moves.length := by
  induction moves with
  | nil => simp
  | cons a xs ih =>
    cases a with
    | none => simpa [List.count_cons] using Nat.le_succ_of_le ih
    | some v =>
      simp only [List.count_cons,List.length_cons,Finset.sum_add_distrib]
      simpa using ih


theorem permutation_time {C : Type} [Fintype C] [DecidableEq C] [Fintype Q]
    (m t : ℕ) (lp : C → L → Q → Local L Q → Prop) (rp : C → R → Q → Local R Q → Prop)
    (a : C → Equiv.Perm (Fin m) → L) (b : C → Equiv.Perm (Fin m) → R) (q : Q)
    (code : C → Equiv.Perm (Fin m) → List Q) (moves : Equiv.Perm (Fin m) → List (Option C))
    (diag : ∀ c i, Runs (lp c) (rp c) true (a c i) (b c i) q (code c i) false)
    (ok : ∀ c i j ts, Runs (lp c) (rp c) true (a c i) (b c j) q ts false → i=j)
    (account : ∀ c i, (code c i).length = (moves i).count (some c))
    (room : Fintype.card C * (Fintype.card Q+1)^t < m.factorial) :
    ∃ i, (∀ c, t ≤ (code c i).length) ∧ Fintype.card C*t ≤ (moves i).length := by
  classical
  have inj := fun c => diagonal_injective (lp c) (rp c) (a c) (b c) q (code c) (diag c) (ok c)
  obtain ⟨i,hi⟩ := ScanCrossings.simultaneously t code inj (by simpa [Fintype.card_perm] using room)
  refine ⟨i,hi,?_⟩
  calc
    _ = ∑ _c : C, t := by simp
    _ ≤ ∑ c, (code c i).length := Finset.sum_le_sum (fun c _ => hi c)
    _ = ∑ c, (moves i).count (some c) := by simp only [account]
    _ ≤ _ := charge (moves i)

#print axioms permutation_time

#print axioms diagonal_injective
#print axioms charge
end ScanHalfVisits
