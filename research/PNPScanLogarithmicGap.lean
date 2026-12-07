import Mathlib

/-! Sparse observables in width three. These lemmas prove the observable split,
the scalar state update, its additive product-term bound and exact contraction.
The accompanying report derives the spectral hypotheses from correlation immunity. -/
namespace ScanLogarithmicGap

/-- If a continuation splits the reached states, one side singles out a state. -/
theorem split_singleton (R U : Finset (Fin 3)) (ha : (R ∩ U).Nonempty)
    (hb : (R \ U).Nonempty) :
    (R ∩ U).card = 1 ∨ (R \ U).card = 1 := by
  have h := Finset.card_sdiff_add_card_inter R U
  have hc : R.card ≤ 3 := Finset.card_le_univ _
  have h1 := Finset.card_pos.mpr ha
  have h2 := Finset.card_pos.mpr hb
  omega

/-- A transition test at the next state needs one known and one carried indicator.
Index zero is the observable, index one the carried state. -/
theorem scalar_step (v : Fin 3 → ℚ) (q : Fin 3) :
    v q = v 2 + (v 0 - v 2) * (if q = 0 then 1 else 0) +
      (v 1 - v 2) * (if q = 1 then 1 else 0) := by
  fin_cases q <;> norm_num
  rfl

/-- After expanding integer coordinate monomials using x=(1-chi)/2, the
terms contributing to any Walsh coefficient share denominator 2^d. Signs
from the expansion may be included in the integer numerator c. -/
theorem dyadic_grid {α : Type*} (s : Finset α) (c : α → ℤ) (k : α → ℕ) (d : ℕ)
    (hd : ∀ i ∈ s, k i ≤ d) :
    ∃ z : ℤ, (2:ℚ)^d * (∑ i ∈ s, (c i : ℚ) / 2^(k i)) = z := by
  refine ⟨∑ i ∈ s, c i * (2:ℤ)^(d - k i), ?_⟩
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : (2:ℚ)^d = 2^(d-k i) * 2^(k i) := by
    rw [← pow_add, Nat.sub_add_cancel (hd i hi)]
  rw [he]
  field_simp

/-- Integer Fourier coefficients on a common dyadic grid cannot have large
support if their total squared energy is bounded. -/
theorem sparse_of_granularity {S : Type*} [Fintype S] (a : S → ℤ) (B : ℕ)
    (h : ∑ s, (a s)^2 ≤ B) :
    ((Finset.univ.filter (fun s => a s ≠ 0)).card : ℤ) ≤ B := by
  classical
  let T := Finset.univ.filter (fun s => a s ≠ 0)
  have entries (i) (hi : i ∈ T) : (1:ℤ) ≤ (a i)^2 := by
    have hn := (Finset.mem_filter.mp hi).2
    have hp := sq_pos_of_ne_zero hn
    omega
  calc
    (T.card : ℤ) = ∑ _i ∈ T, (1:ℤ) := by simp
    _ ≤ ∑ i ∈ T, (a i)^2 := Finset.sum_le_sum entries
    _ ≤ ∑ i, (a i)^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (by intros; positivity)
    _ ≤ B := h

structure Term (ι : Type*) where
  weight : ℚ
  factor : ι → Bool → ℚ

variable {ι : Type*} [Fintype ι]

def value (a : Term ι) (x : ι → Bool) : ℚ := a.weight * ∏ i, a.factor i (x i)

def prodTerm (a b : Term ι) : Term ι :=
  ⟨a.weight*b.weight, fun i v => a.factor i v * b.factor i v⟩

theorem value_prod (a b : Term ι) (x : ι → Bool) :
    value (prodTerm a b) x = value a x * value b x := by
  simp [value, prodTerm, Finset.prod_mul_distrib]
  ring

/-- Contract a pair of terms in physical coordinate order, independent of how
each term was obtained. Pin tests may be included in its unary factors. -/
theorem exact_contraction [DecidableEq ι] (a b : Term ι) :
    (∑ x : ι → Bool, value a x * value b x) =
     (a.weight * b.weight) * ∏ i, ∑ v : Bool, a.factor i v * b.factor i v := by
  simp_rw [← value_prod]
  simp only [value, prodTerm, ← Finset.mul_sum]
  rw [Fintype.prod_sum]

def bitSign (x : Bool) : ℚ := if x then -1 else 1

def character [DecidableEq ι] (S : Finset ι) (x : ι → Bool) : ℚ :=
  ∏ i, if i ∈ S then bitSign (x i) else 1

theorem full_orthogonal [DecidableEq ι] (S : Finset ι) (hs : S ≠ Finset.univ) :
    ∑ x : ι → Bool, character Finset.univ x * character S x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
    by_contra! hc
    exact hs (Finset.eq_univ_of_forall hc)
  simp only [character, Finset.mem_univ, if_true, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k (b : Bool) => bitSign b * (if k ∈ S then bitSign b else 1))]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi, bitSign]

theorem full_square [DecidableEq ι] (x : ι → Bool) :
    character Finset.univ x * character Finset.univ x = 1 := by
  simp only [character, Finset.mem_univ, if_true, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> norm_num [bitSign]

/-- In particular a nonzero signed full parity on a blind prefix of j bits
cannot have a Walsh expansion supported only in degrees below j. -/
theorem blind_depth (j d : ℕ) (family : Finset (Finset (Fin j)))
    (coeff : Finset (Fin j) → ℚ) (scale : ℚ) (hn : scale ≠ 0)
    (deg : ∀ S ∈ family, S.card ≤ d)
    (repr : ∀ x : Fin j → Bool, scale * character Finset.univ x =
        ∑ S ∈ family, coeff S * character S x) : j ≤ d := by
  by_contra! hj
  have hproper (S) (hs : S ∈ family) : S ≠ Finset.univ := by
    rintro rfl
    have := deg _ hs
    simp at this
    omega
  have hr (x : Fin j → Bool) :
      scale = ∑ S ∈ family, coeff S * (character Finset.univ x * character S x) := by
    calc
      scale = character Finset.univ x * (scale * character Finset.univ x) := by
        rw [mul_left_comm, full_square, mul_one]
      _ = _ := by rw [repr, Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; ring
  have hzero : (∑ x : Fin j → Bool, scale) = 0 := by
    calc
      _ = ∑ x : Fin j → Bool, ∑ S ∈ family, coeff S *
          (character Finset.univ x * character S x) := Finset.sum_congr rfl (fun x _ => hr x)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro S hs
        rw [← Finset.mul_sum, full_orthogonal S (hproper S hs), mul_zero]
  simp [hn] at hzero

def expansion (xs : List (Term ι)) (x : ι → Bool) := (xs.map (fun a => value a x)).sum

def attach (a : Term ι) (xs : List (Term ι)) := xs.map (prodTerm a)

theorem expansion_attach (a : Term ι) (xs : List (Term ι)) (x : ι → Bool) :
    expansion (attach a xs) x = value a x * expansion xs x := by
  induction xs with
  | nil => simp [attach, expansion]
  | cons b bs ih =>
    change value (prodTerm a b) x + expansion (attach a bs) x =
        value a x * (value b x + expansion bs x)
    rw [value_prod, ih, mul_add]

structure Row (ι : Type*) where
  base : Term ι
  observe : Term ι
  carry : Term ι
  known : List (Term ι)

def expandStep (r : Row ι) (old : List (Term ι)) :=
  r.base :: (attach r.observe r.known ++ attach r.carry old)

theorem expandStep_value (r : Row ι) (old : List (Term ι)) (x : ι → Bool) :
    expansion (expandStep r old) x = value r.base x +
      value r.observe x * expansion r.known x + value r.carry x * expansion old x := by
  have happ (a b : List (Term ι)) :
      expansion (a ++ b) x = expansion a x + expansion b x := by simp [expansion]
  change value r.base x + expansion (attach r.observe r.known ++ attach r.carry old) x = _
  rw [happ, expansion_attach, expansion_attach, add_assoc]

omit [Fintype ι] in
/-- Number of product terms after an arbitrary sequence of width-three updates. -/
theorem iterated_size (rs : List (Row ι)) (old : List (Term ι)) (K : ℕ)
    (h : ∀ r ∈ rs, r.known.length ≤ K) :
    (rs.foldl (fun acc r => expandStep r acc) old).length ≤ old.length + rs.length * (K+1) := by
  induction rs generalizing old with
  | nil => simp
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht : ∀ u ∈ rs, u.known.length ≤ K := fun u hu => h u (by simp [hu])
    have hi := ih (expandStep r old) ht
    simp only [List.foldl_cons, List.length_cons, Nat.add_mul, one_mul]
    have hs : (expandStep r old).length = r.known.length + old.length + 1 := by
      simp [expandStep, attach]
    rw [hs] at hi
    omega

#print axioms split_singleton
#print axioms scalar_step
#print axioms dyadic_grid
#print axioms sparse_of_granularity
#print axioms value_prod
#print axioms exact_contraction
#print axioms full_orthogonal
#print axioms full_square
#print axioms blind_depth
#print axioms expansion_attach
#print axioms expandStep_value
#print axioms iterated_size
end ScanLogarithmicGap
