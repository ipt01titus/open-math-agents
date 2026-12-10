import OMAStatements.S_oeis_a262922

/-! Local arithmetic of an uninterrupted run of gcd divisions. -/
namespace A262922.DivisionRun

/-- Each later input divides each earlier input. -/
theorem later_dvd (b g : ℕ → ℕ) {j : ℕ}
    (step : ∀ i < j, b (i+1) * g i = b i) :
    ∀ i ≤ j, b j ∣ b i := by
  intro i hi
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d with
  | zero => simp
  | succ d ih =>
    have prev : ∀ t < i+d, b (t+1) * g t = b t := fun t ht => step t (by omega)
    have h := ih prev (by omega)
    have hnext : b (i+d+1) ∣ b (i+d) := ⟨g (i+d), (step (i+d) (by omega)).symm⟩
    exact hnext.trans h

/-- A factor at the midpoint must already be charged at earlier multiples. -/
theorem charge (a j : ℕ) (b g : ℕ → ℕ)
    (step : ∀ i < j, b (i+1) * g i = b i)
    (law : ∀ i < j, g i = (b i).gcd (a+i))
    {p i : ℕ} (h : p ∣ b j) (hi : i < j) (hm : p ∣ a+i) : p ∣ g i := by
  rw [law i hi]
  exact Nat.dvd_gcd (h.trans (later_dvd b g step i (by omega))) hm

/-- A divisor charged in the second half must divide the midpoint input. -/
theorem later_charge (j k : ℕ) (b g : ℕ → ℕ)
    (step : ∀ i < k+1, b (i+1) * g i = b i)
    (hjk : j ≤ k) : g k ∣ b j := by
  have h : g k ∣ b k := ⟨b (k+1), by rw [← step k (by omega), Nat.mul_comm]⟩
  exact h.trans (later_dvd b g (j:=k) (fun i hi => step i (by omega)) j hjk)

/-- Product over all earlier multiples, counting every distinct prime still present
at the midpoint. This is the finite divisibility input for the analytic bound. -/
theorem first_half_product (a j : ℕ) (b g : ℕ → ℕ) (P : Finset ℕ)
    (primes : ∀ p ∈ P, Nat.Prime p) (active : ∀ p ∈ P, p ∣ b j)
    (step : ∀ i < j, b (i+1) * g i = b i)
    (law : ∀ i < j, g i = (b i).gcd (a+i)) :
    (∏ i ∈ Finset.range j, ∏ p ∈ P.filter (fun p => p ∣ a+i), p) ∣
      ∏ i ∈ Finset.range j, g i := by
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  apply Finset.prod_primes_dvd
  · intro p hp
    exact Nat.prime_iff.mp (primes p (Finset.mem_filter.mp hp).1)
  · intro p hp
    obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hp
    exact charge a j b g step law (active p hp) (Finset.mem_range.mp hi) hm

open OMA.S_oeis_a262922

/-- The product divisibility for a division run in the stated OEIS sequence itself. -/
theorem sequence_first_half_product (R initial n j : ℕ) (P : Finset ℕ)
    (primes : ∀ p ∈ P, Nat.Prime p)
    (active : ∀ p ∈ P, p ∣ sequence R initial (n+j))
    (run : ∀ i < j, (sequence R initial (n+i)).gcd (n+i+2) ≠ 1) :
    (∏ i ∈ Finset.range j, ∏ p ∈ P.filter (fun p => p ∣ n+i+2), p) ∣
      ∏ i ∈ Finset.range j, (sequence R initial (n+i)).gcd (n+i+2) := by
  let b := fun i => sequence R initial (n+i)
  let g := fun i => (b i).gcd (n+i+2)
  have st : ∀ i < j, b (i+1) * g i = b i := by
    intro i hi
    change sequence R initial ((n+i)+1) * (b i).gcd (n+i+2) = b i
    rw [OMA.S_oeis_a262922.sequence, if_neg (run i hi)]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have law : ∀ i < j, g i = (b i).gcd (n+2+i) := by
    intro i hi
    dsimp [g]
    congr 1
    omega
  have h := first_half_product (n+2) j b g P primes active st law
  simpa only [Nat.add_right_comm n 2, g, b] using h

end A262922.DivisionRun

#print axioms A262922.DivisionRun.charge
#print axioms A262922.DivisionRun.later_charge

#print axioms A262922.DivisionRun.first_half_product

#print axioms A262922.DivisionRun.sequence_first_half_product
