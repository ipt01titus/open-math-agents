import Mathlib

/-! Arithmetic of returns for OEIS A262922. The time variable is the modulus.
The lemmas use the exact updates between two proportional lanes. -/

namespace A262922.Returns
open Finset

/-- Reduced slopes a/q and b/r before and after an ordinary update.
The old denominator divides the new one. The new one divides q*m. -/
theorem move (a q b r m : ℕ) (ha : Nat.Coprime a q) (hb : Nat.Coprime b r)
    (step : b*q = (a+q)*r ∨ ∃ g : ℕ, g ∣ m ∧ b*(q*g) = a*r) :
    q ∣ r ∧ r ∣ q*m := by
  rcases step with add | ⟨g,gm,div⟩
  · have ar : q ∣ a*r := by
      have h : q ∣ (a+q)*r := add ▸ (dvd_mul_left q b)
      rw [add_mul] at h
      exact (Nat.dvd_add_iff_left (dvd_mul_right q r)).mpr h
    have rq : r ∣ q := hb.symm.dvd_of_dvd_mul_left (by rw [add]; exact dvd_mul_left _ _)
    exact ⟨ha.symm.dvd_of_dvd_mul_left ar, rq.trans (dvd_mul_right _ _)⟩
  · have qr : q ∣ r := ha.symm.dvd_of_dvd_mul_left (by
      rw [← div]
      exact dvd_mul_of_dvd_right (dvd_mul_right q g) b)
    have rq : r ∣ q*g := hb.symm.dvd_of_dvd_mul_left (by rw [div]; exact dvd_mul_left _ _)
    exact ⟨qr, rq.trans (Nat.mul_dvd_mul_left q gm)⟩

/-- If the new denominator divides the final index j, its growth factor
also divides the distance from this update to j. -/
theorem distance (q r m j : ℕ) (h : r ∣ q*m) (hj : r ∣ j) :
    r ∣ q*(j-m) := by
  rw [Nat.mul_sub]
  exact Nat.dvd_sub (dvd_mul_of_dvd_right hj q) h

/-- q i is the denominator i places BEFORE the reset. A flat start h
places back corresponds to a reset gap of h+1. -/
theorem factorial_bound (j h : ℕ) (q : ℕ → ℕ) (fit : h ≤ j)
    (reset : q 0 ∣ j) (flat : q h = 1)
    (steps : ∀ i < h, q (i+1) ∣ q i ∧ q i ∣ q (i+1)*(j-(i+1))) :
    q 0 ∣ h.factorial := by
  have inv : ∀ k ≤ h, q k ∣ j ∧ q 0 ∣ q k * k.factorial := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨reset, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨kj,prev⟩ := ih (by omega)
      obtain ⟨back,forward⟩ := steps k hk
      have d := distance _ _ _ _ forward kj
      rw [Nat.sub_sub_self (show k+1 ≤ j by omega)] at d
      refine ⟨back.trans kj,prev.trans ?_⟩
      rw [Nat.factorial_succ, ← mul_assoc]
      exact mul_dvd_mul d (dvd_refl _)
  simpa [flat] using (inv h le_rfl).2

/-- The arithmetic obstruction directly in terms of reduced slopes. -/
theorem excursion (j h : ℕ) (a q : ℕ → ℕ) (fit : h ≤ j)
    (red : ∀ i ≤ h, Nat.Coprime (a i) (q i))
    (align : q 0 ∣ a 0 * j) (flat : a h = 0)
    (steps : ∀ i < h, a i*q (i+1) = (a (i+1)+q (i+1))*q i ∨
      ∃ g : ℕ, g ∣ j-(i+1) ∧ a i*(q (i+1)*g) = a (i+1)*q i) :
    q 0 ∣ Nat.gcd j h.factorial := by
  have hj := (red 0 (by omega)).symm.dvd_of_dvd_mul_left align
  refine Nat.dvd_gcd hj (factorial_bound j h q fit hj ?_ ?_)
  · have c := red h le_rfl
    simpa [flat, Nat.Coprime] using c
  · exact fun i hi => move _ _ _ _ _ (red (i+1) hi) (red i (by omega)) (steps i hi)

/-- Large primes of the reset denominator require long gaps. -/
theorem prime_distance {Q h p : ℕ} (support : Q ∣ h.factorial)
    (hp : Nat.Prime p) (hQ : p ∣ Q) : p ≤ h :=
  hp.dvd_factorial.mp (hQ.trans support)

/-- Count the multiples of q in one period, with residue zero included. -/
theorem slots (T q : ℕ) (hq : 0 < q) (hT : q ∣ T) :
    ((range T).filter (fun j => q ∣ j)).card ≤ T / q := by
  rw [← card_range (T/q)]
  apply card_le_card_of_injOn (fun j : ℕ => j / q)
  · intro j hj
    have lt := (mem_filter.mp hj).1
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul hq, Nat.div_mul_cancel hT]
    exact mem_range.mp lt
  · intro i hi j hj eq
    have h := congrArg (fun x : ℕ => x*q) eq
    change i/q*q = j/q*q at h
    rwa [Nat.div_mul_cancel (mem_filter.mp hi).2, Nat.div_mul_cancel (mem_filter.mp hj).2] at h

/-- An exact finite count. S is the set of short reset residues and B
is any finite list covering their possible denominators. -/
theorem short_count (T : ℕ) (S B : Finset ℕ)
    (bounds : ∀ j ∈ S, j < T ∧ ∃ q ∈ B, q ∣ j)
    (support : ∀ q ∈ B, 0 < q ∧ q ∣ T) :
    S.card ≤ ∑ q ∈ B, T/q := by
  let f := fun q : ℕ => (range T).filter (fun j => q ∣ j)
  have incl : S ⊆ B.biUnion f := by
    intro j hj
    obtain ⟨lt,q,hq,d⟩ := bounds j hj
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_range.mpr lt,d⟩⟩
  exact (card_le_card incl).trans (card_biUnion_le.trans
    (sum_le_sum (fun q hq => slots T q (support q hq).1 (support q hq).2)))

#print axioms move
#print axioms distance
#print axioms factorial_bound
#print axioms excursion
#print axioms prime_distance
#print axioms slots
#print axioms short_count
end A262922.Returns
