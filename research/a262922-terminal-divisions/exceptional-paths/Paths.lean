import Mathlib

/-! Counting exceptional prime factors in the signed projections of A262922.
The input to the final estimate consists of finite upper bounds on path counts.
The derivation of those inputs is given in the accompanying article. -/
namespace A262922.Paths
open Finset

/-- Two distinct primes above the cutoff cannot both divide a small nonzero value. -/
theorem one_prime {N z a b : ℕ} (pos : 0 < z) (small : z < N*N)
    (pa : Nat.Prime a) (pb : Nat.Prime b) (la : N < a) (lb : N < b)
    (da : a ∣ z) (db : b ∣ z) : a = b := by
  by_contra ne
  have cop : a.Coprime b := (Nat.coprime_primes pa pb).mpr ne
  have h := Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd da db)
  exact (not_le_of_gt small) ((Nat.mul_le_mul la.le lb.le).trans h)

/-- A large factor cannot occur twice in this product, even at one offset. -/
theorem no_square {N z a : ℕ} (pos : 0 < z) (small : z < N*N)
    (la : N < a) (da : a*a ∣ z) : False :=
  (not_le_of_gt small) ((Nat.mul_le_mul la.le la.le).trans (Nat.le_of_dvd pos da))

/-- Different indices in the window require different large primes. -/
theorem different_offsets {u v a : ℕ} (lt : u < v) (near : v-u < a)
    (du : a ∣ u) (dv : a ∣ v) : False :=
  (not_le_of_gt near) (Nat.le_of_dvd (by omega) (Nat.dvd_sub dv du))

/-- A common prime condition at two parameters forces congruence when
the step is invertible. Here c already includes the signed shift. -/
theorem pin_parameter {c s i j l : ℕ} (unit : l.Coprime s)
    (hi : l ∣ c+s*i) (hj : l ∣ c+s*j) : i ≡ j [MOD l] := by
  have eq := (Nat.modEq_zero_iff_dvd.mpr hi).trans (Nat.modEq_zero_iff_dvd.mpr hj).symm
  exact Nat.ModEq.cancel_left_of_coprime unit.gcd_eq_one (Nat.ModEq.add_left_cancel' c eq)

/-- A fixed path with k forced primes has at most M possible starts in
a parameter range of length at most M times the product of those primes. -/
theorem parameter_count (S : Finset ℕ) {D M : ℕ} (hd : 0 < D)
    (span : ∀ i ∈ S, i < M*D)
    (same : ∀ i ∈ S, ∀ j ∈ S, i ≡ j [MOD D]) : S.card ≤ M := by
  rw [← card_range M]
  apply card_le_card_of_injOn (fun i => i/D)
  · intro i hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (span i hi))
  · intro i hi j hj eq
    have e : i%D = j%D := same _ hi _ hj
    have a := Nat.mod_add_div i D
    have b := Nat.mod_add_div j D
    change i/D = j/D at eq
    rw [eq, e] at a
    exact a.symm.trans b

/-- A finite family of paths pins a residue and at most M parameters
per path. This avoids paying once for every possible residue. -/
theorem path_count {ι : Type*} [DecidableEq ι] (S : Finset (ℕ × ℕ))
    (P : Finset ι) (f : ℕ × ℕ → ι) (M : ℕ)
    (maps : ∀ x ∈ S, f x ∈ P)
    (perPath : ∀ b ∈ P, ∃ D : ℕ, 0 < D ∧ (∀ x ∈ S, f x = b → x.2 < M*D) ∧
      (∀ x ∈ S, ∀ y ∈ S, f x = b → f y = b → x.1 = y.1 ∧ x.2 ≡ y.2 [MOD D])) : S.card ≤ M*P.card := by
  apply card_le_mul_card_image_of_maps_to maps
  intro b hb
  obtain ⟨D,hd,span,pin⟩ := perPath b hb
  rw [← card_range M]
  apply card_le_card_of_injOn (fun x : ℕ × ℕ => x.2/D)
  · intro x hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (span _ (mem_filter.mp hx).1 (mem_filter.mp hx).2))
  · intro x hx y hy eq
    obtain ⟨rx,fx⟩ := mem_filter.mp hx
    obtain ⟨ry,fy⟩ := mem_filter.mp hy
    obtain ⟨r,h⟩ := pin x rx y ry fx fy
    have e : x.2%D = y.2%D := h
    have a := Nat.mod_add_div x.2 D
    have c := Nat.mod_add_div y.2 D
    change x.2/D = y.2/D at eq
    rw [eq,e] at a
    exact Prod.ext r (a.symm.trans c)

/-- After the fully divided successors have been removed, there are still
many residues whose sets of missing primes can all be forced. -/
theorem many_cheap {p a b : ℕ} (ha : 2*p ≤ 7*a)
    (hb : 512*b ≤ 43*p) : p ≤ 5*(a-b) := by omega

/-- Geometric series starting at the first deviation. -/
theorem geom_bound (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (cap : 4096*r ≤ 1) :
    4095 * (∑ i ∈ range K, r^(i+1)) ≤ 1 := by
  have bound : 4095 * (∑ i ∈ range K, r^(i+1)) + r^K ≤ 1 := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left cap (pow_nonneg hr k)]
  linarith [pow_nonneg hr K]

/-- Short paths pin the residue. Truncated paths pay for all residues.
These two upper bounds still cannot cover all the selected centers. -/
theorem cannot_cover (r p short tail total : ℝ) (K : ℕ)
    (hr : 0 ≤ r) (cap : 4096*r ≤ 1) (hp : 0 < p)
    (smallTail : 4096 * p * r^K ≤ 1)
    (s : short ≤ 86*p*(∑ i ∈ range K, r^(i+1)))
    (t : tail ≤ 86*p*p*r^K)
    (a : p ≤ 5*total) : short + tail < total := by
  have u := mul_le_mul_of_nonneg_left (geom_bound r K hr cap) hp.le
  have v := mul_le_mul_of_nonneg_left smallTail hp.le
  linarith

#print axioms one_prime
#print axioms no_square
#print axioms different_offsets
#print axioms pin_parameter
#print axioms parameter_count
#print axioms path_count
#print axioms many_cheap
#print axioms geom_bound
#print axioms cannot_cover
end A262922.Paths
