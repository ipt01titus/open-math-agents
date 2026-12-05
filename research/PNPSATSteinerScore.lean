import Mathlib.Tactic
import Mathlib.Data.Finset.Prod

/-! Sharp exact-one score bounds from the incidence axioms of a Steiner triple system. -/
namespace OMA.SteinerScore
open Finset
variable {V R : Type} [DecidableEq V] [Fintype R]

structure Design (V R : Type) [DecidableEq V] [Fintype R] where
  row : R → Finset V
  three : ∀ i, (row i).card = 3
  degree : ℕ
  regular : ∀ v, ∑ i, (if v ∈ row i then 1 else 0 : ℕ) = degree
  pair : ∀ p : V × V, p.1 ≠ p.2 →
    ∑ i, (if p ∈ (row i).offDiag then 1 else 0 : ℕ) = 1

namespace Design
variable (D : Design V R)

def hits (T : Finset V) (i : R) := (T ∩ D.row i).card
def count (T : Finset V) (j : ℕ) := ∑ i, (if D.hits T i = j then 1 else 0 : ℕ)

private theorem transpose (s : Finset V) (row : R → Finset V) :
    ∑ i, (s ∩ row i).card = ∑ x ∈ s, ∑ i, (if x ∈ row i then 1 else 0 : ℕ) := by
  classical
  calc
    _ = ∑ i, ∑ x ∈ s, (if x ∈ row i then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
    _ = _ := Finset.sum_comm

theorem point_moment (T : Finset V) : ∑ i, D.hits T i = T.card * D.degree := by
  unfold hits
  rw [transpose]
  simp [D.regular]

theorem pair_moment (T : Finset V) :
    ∑ i, ((T ∩ D.row i).offDiag.card) = T.offDiag.card := by
  simp_rw [Finset.offDiag_inter]
  rw [transpose]
  calc
    _ = ∑ _p ∈ T.offDiag, 1 := by
      apply Finset.sum_congr rfl
      intro p hp
      exact D.pair p (Finset.mem_offDiag.mp hp).2.2
    _ = _ := by simp

private theorem local_identity (h : ℕ) (hh : h ≤ 3) :
    2 * h = (h*h-h) + 2 * (if h=1 then 1 else 0) + 2 * (if h=2 then 1 else 0) := by
  interval_cases h <;> decide

theorem score_identity (T : Finset V) :
    2*(T.card*D.degree) = (T.card*T.card-T.card) + 2*D.count T 1 + 2*D.count T 2 := by
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset R)) rfl (fun i _ =>
    local_identity (D.hits T i) (by
      unfold hits
      exact (Finset.card_le_card Finset.inter_subset_right).trans (D.three i).le))
  have pairs := D.pair_moment T
  simp only [Finset.offDiag_card] at pairs
  change ∑ i, (D.hits T i * D.hits T i - D.hits T i) = _ at pairs
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, D.point_moment, pairs, count] using h

private theorem nat_le_sq (t : ℕ) : t ≤ t*t := by
  cases t <;> nlinarith

/-- Twice the deficit from the ceiling decomposes into two nonnegative terms. -/
theorem gap_identity (T : Finset V) :
    (D.degree : ℤ)*(D.degree+1) - 2*D.count T 1 =
    ((T.card : ℤ)-D.degree)*((T.card : ℤ)-D.degree-1) + 2*D.count T 2 := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (D.score_identity T)
  push_cast [Nat.cast_sub (nat_le_sq _)] at h
  linarith

theorem score_ceiling (T : Finset V) :
    2*D.count T 1 ≤ D.degree*(D.degree+1) := by
  have h := D.gap_identity T
  let z : ℤ := (T.card : ℤ)-D.degree
  change _ = z*(z-1) + _ at h
  have hz : 0 ≤ z*(z-1) := by
    by_cases h0 : z ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h0 (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hc : (0 : ℤ) ≤ D.count T 2 := by positivity
  zify
  linarith

theorem ceiling_iff (T : Finset V) :
    2*D.count T 1 = D.degree*(D.degree+1) ↔
      (T.card = D.degree ∨ T.card = D.degree+1) ∧ D.count T 2 = 0 := by
  have h := D.gap_identity T
  let z : ℤ := (T.card : ℤ)-D.degree
  change _ = z*(z-1) + _ at h
  have hz : 0 ≤ z*(z-1) := by
    by_cases h0 : z ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h0 (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hc : (0 : ℤ) ≤ D.count T 2 := by positivity
  constructor
  · intro he
    zify at he
    have zero : z*(z-1)=0 := by linarith
    rcases mul_eq_zero.mp zero with h0|h1
    · exact ⟨Or.inl (by dsimp [z] at h0; omega), by omega⟩
    · exact ⟨Or.inr (by dsimp [z] at h1; omega), by omega⟩
  · rintro ⟨ht,hc0⟩
    dsimp [z] at h
    rcases ht with ht|ht <;> rw [ht, hc0] at h <;> push_cast at h <;> zify <;> linarith


theorem hit_histogram (T : Finset V) :
    T.card*D.degree = D.count T 1 + 2*D.count T 2 + 3*D.count T 3 := by
  have hh (i : R) : D.hits T i ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (D.three i).le
  have localH (n : ℕ) (hn : n ≤ 3) : n =
      (if n=1 then 1 else 0) + 2*(if n=2 then 1 else 0) + 3*(if n=3 then 1 else 0) := by
    interval_cases n <;> decide
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset R)) rfl (fun i _ =>
    localH (D.hits T i) (hh i))
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, D.point_moment, count] using h

theorem pair_histogram (T : Finset V) :
    T.card*T.card = T.card + 2*D.count T 2 + 6*D.count T 3 := by
  have h := D.hit_histogram T
  have g := D.score_identity T
  have w := Nat.sub_add_cancel (nat_le_sq T.card)
  omega

variable [Fintype V]

private theorem complementary_hits (U : Finset V) (i : R) :
    D.hits Uᶜ i + D.hits U i = 3 := by
  have he : Uᶜ ∩ D.row i = D.row i \ U := by ext x; simp [and_comm]
  unfold hits
  rw [he, Finset.inter_comm U, Finset.card_sdiff_add_card_inter, D.three]

theorem complementary_score (U : Finset V) : D.count Uᶜ 1 = D.count U 2 := by
  apply Finset.sum_congr rfl
  intro i _
  have h := D.complementary_hits U i
  have e : D.hits Uᶜ i = 1 ↔ D.hits U i = 2 := by omega
  simp only [e]

/-- Equality in the ceiling corresponds exactly to a nonzero binary kernel word U.
    The two zero counts say that every block meets U evenly. -/
theorem ceiling_iff_even (U : Finset V) (hr : 0 < D.degree)
    (hv : Fintype.card V = 2*D.degree+1) :
    2*D.count Uᶜ 1 = D.degree*(D.degree+1) ↔
      U.card ≠ 0 ∧ D.count U 1 = 0 ∧ D.count U 3 = 0 := by
  have hm := D.hit_histogram U
  have hp := D.pair_histogram U
  have hc : Uᶜ.card + U.card = 2*D.degree+1 := by
    rw [Finset.card_compl, ← hv]
    exact Nat.sub_add_cancel (Finset.card_le_univ U)
  constructor
  · intro h
    obtain ⟨ht,_⟩ := (D.ceiling_iff Uᶜ).mp h
    rw [D.complementary_score] at h
    have hu : U.card = D.degree+1 := by
      rcases ht with t|t
      · omega
      · have hh : U.card = D.degree := by omega
        rw [hh] at hp
        nlinarith
    rw [hu] at hm
    exact ⟨by omega, by nlinarith, by nlinarith⟩
  · rintro ⟨hu,ha,hc3⟩
    rw [ha,hc3] at hm
    rw [hc3] at hp
    have he : U.card * U.card = U.card * (D.degree+1) := by nlinarith
    have eqR := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hu) he
    rw [eqR] at hm
    rw [D.complementary_score]
    nlinarith


omit [Fintype V] in
/-- The other selected points pair off on the lines through p if no line has two hits. -/
theorem closed_card (T : Finset V) {p : V} (hp : p ∈ T) (h2 : D.count T 2 = 0) :
    ∃ k : ℕ, T.card = 2*k+1 := by
  classical
  let rowP : R → Finset V := fun i => if p ∈ D.row i then D.row i else ∅
  have ht := transpose (T.erase p) rowP
  have rhs : ∑ x ∈ T.erase p, ∑ i, (if x ∈ rowP i then 1 else 0 : ℕ) = (T.erase p).card := by
    calc
      _ = ∑ _x ∈ T.erase p, 1 := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne := (Finset.mem_erase.mp hx).1
        refine Eq.trans ?_ (D.pair (p,x) (Ne.symm hne))
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : p ∈ D.row i <;> simp [rowP, hi, Finset.mem_offDiag, Ne.symm hne]
      _ = _ := by simp
  have noTwo (i : R) : D.hits T i ≠ 2 := by
    intro hi
    have le := Finset.single_le_sum (f := fun j => if D.hits T j=2 then 1 else 0)
      (fun j (_ : j ∈ (Finset.univ : Finset R)) => Nat.zero_le _) (Finset.mem_univ i)
    unfold count at h2
    rw [hi, if_pos rfl, h2] at le
    omega
  let f (i : R) := if p ∈ D.row i ∧ D.hits T i = 3 then 1 else 0
  have localH (i : R) : ((T.erase p) ∩ rowP i).card = 2*f i := by
    by_cases hi : p ∈ D.row i
    · have hp' : p ∈ T ∩ D.row i := Finset.mem_inter.mpr ⟨hp,hi⟩
      have hpos : 0 < D.hits T i := Finset.card_pos.mpr ⟨p,hp'⟩
      have hle : D.hits T i ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (D.three i).le
      have hn := noTwo i
      simp only [rowP, hi, if_true, Finset.erase_inter, Finset.card_erase_of_mem hp', f, true_and]
      change D.hits T i - 1 = 2*(if D.hits T i = 3 then 1 else 0)
      split <;> omega
    · simp [rowP, f, hi]
  rw [rhs] at ht
  simp_rw [localH, ← Finset.mul_sum] at ht
  exact ⟨∑ i, f i, by have h := Finset.card_erase_add_one hp; omega⟩

theorem fifteen_gap (hv : Fintype.card V = 15) (hr : D.degree = 7) (T : Finset V) :
    D.count T 1 ≤ 25 ∨ D.count T 1 = 28 := by
  classical
  by_contra! h
  have hceil := D.score_ceiling T
  have hid := D.score_identity T
  have hpair := D.pair_histogram T
  have hother := D.pair_histogram Tᶜ
  have hcompl := D.complementary_score Tᶜ
  rw [compl_compl] at hcompl
  rw [← hcompl, Finset.card_compl, hv] at hother
  rw [hr] at hceil hid
  have ht := Finset.card_le_univ T
  rw [hv] at ht
  have h6 : T.card = 6 → D.count T 2 ≠ 0 := by
    intro ht6 hz
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    obtain ⟨k,hk⟩ := D.closed_card T hp hz
    omega
  generalize he : T.card = t at *
  interval_cases t <;> norm_num at hid hother hpair hceil <;> omega


omit [Fintype V] in
/-- A list of rows whose binary incidence sum is a unit coordinate forces that
    coordinate out of every even word. This checks elimination certificates. -/
theorem excludes_point (A : Finset R) (p : V) (U : Finset V)
    (cert : ∀ x : V, (∑ i ∈ A, (if x ∈ D.row i then 1 else 0 : ℕ)) % 2 =
      (if x=p then 1 else 0))
    (evenRows : ∀ i, (D.hits U i) % 2 = 0) : p ∉ U := by
  classical
  have hrow (i : R) : D.hits U i = ∑ x ∈ U, (if x ∈ D.row i then 1 else 0 : ℕ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  have swap : ∑ i ∈ A, D.hits U i = ∑ x ∈ U, ∑ i ∈ A, (if x ∈ D.row i then 1 else 0 : ℕ) := by
    simp_rw [hrow]
    exact Finset.sum_comm
  have hleft : (∑ i ∈ A, D.hits U i) % 2 = 0 := by
    rw [Finset.sum_nat_mod]
    simp [evenRows]
  rw [swap, Finset.sum_nat_mod] at hleft
  simp_rw [cert] at hleft
  intro hp
  simp [hp] at hleft

omit [Fintype V] in
theorem even_of_counts (U : Finset V) (h1 : D.count U 1 = 0) (h3 : D.count U 3 = 0) :
    ∀ i, D.hits U i % 2 = 0 := by
  intro i
  have zeroCount (j : ℕ) (h : D.count U j=0) : D.hits U i ≠ j := by
    intro hi
    have le := Finset.single_le_sum (f := fun k => if D.hits U k=j then 1 else 0)
      (fun k (_ : k ∈ (Finset.univ : Finset R)) => Nat.zero_le _) (Finset.mem_univ i)
    unfold count at h
    rw [hi, if_pos rfl, h] at le
    omega
  have hle : D.hits U i ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (D.three i).le
  have h₁ := zeroCount 1 h1
  have h₃ := zeroCount 3 h3
  omega

theorem order15_cert_bound (hv : Fintype.card V = 15) (hr : D.degree = 7)
    (cert : V → Finset R)
    (valid : ∀ p x : V, (∑ i ∈ cert p, (if x ∈ D.row i then 1 else 0 : ℕ)) % 2 =
      (if x=p then 1 else 0)) (T : Finset V) : D.count T 1 ≤ 25 := by
  rcases D.fifteen_gap hv hr T with h|h
  · exact h
  · have eq : 2*D.count (Tᶜ)ᶜ 1 = D.degree*(D.degree+1) := by simp [h,hr]
    have w := (D.ceiling_iff_even Tᶜ (by omega) (by omega)).mp eq
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero w.1)
    exact False.elim (D.excludes_point (cert p) p _ (valid p) (D.even_of_counts _ w.2.1 w.2.2) hp)

end Design
end OMA.SteinerScore

#print axioms OMA.SteinerScore.Design.point_moment
#print axioms OMA.SteinerScore.Design.pair_moment
#print axioms OMA.SteinerScore.Design.score_identity
#print axioms OMA.SteinerScore.Design.gap_identity
#print axioms OMA.SteinerScore.Design.score_ceiling
#print axioms OMA.SteinerScore.Design.ceiling_iff

#print axioms OMA.SteinerScore.Design.ceiling_iff_even
#print axioms OMA.SteinerScore.Design.closed_card
#print axioms OMA.SteinerScore.Design.fifteen_gap
#print axioms OMA.SteinerScore.Design.order15_cert_bound
