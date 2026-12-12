import Mathlib

namespace A262922.PrimitiveClock

/-- Bezout coprimality excludes a common prime divisor. -/
theorem no_common_prime {a b : ℤ} (h : IsCoprime a b)
    {l : ℕ} (hl : l.Prime) (ha : (l : ℤ) ∣ a) (hb : (l : ℤ) ∣ b) : False := by
  obtain ⟨u, v, huv⟩ := h
  have hd : (l : ℤ) ∣ (1 : ℤ) := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)
  exact hl.not_dvd_one (Int.natCast_dvd_natCast.mp hd)

/-- It suffices to exclude a common prime divisor. -/
theorem coprime_of_no_common_prime {a b : ℤ}
    (h : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ a → (l : ℤ) ∣ b → False) :
    IsCoprime a b := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hg
  obtain ⟨l, hl, hlg⟩ := Nat.exists_prime_and_dvd hg
  have hd : (l : ℤ) ∣ (Int.gcd a b : ℤ) := Int.natCast_dvd_natCast.mpr hlg
  exact h l hl (hd.trans (Int.gcd_dvd_left a b))
    (hd.trans (Int.gcd_dvd_right a b))

/-- Exact prime criterion for a primitive affine pair along every integer
translate of a stride. This includes a zero determinant. -/
theorem primitive_clock (a b p q v : ℤ)
    (base : IsCoprime a b) (direction : IsCoprime p q) :
    (∀ k : ℤ, IsCoprime (a+k*v*p) (b+k*v*q)) ↔
      ∀ l : ℕ, l.Prime → (l : ℤ) ∣ q*a-p*b → (l : ℤ) ∣ v := by
  constructor
  · intro all l hl hD
    by_contra hv
    have cv : IsCoprime (l : ℤ) v := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact (hl.coprime_iff_not_dvd.mpr (by rwa [← Int.natCast_dvd])).gcd_eq_one
    obtain ⟨u, w, hw⟩ := cv
    obtain ⟨α, β, hα⟩ := direction
    let W := α*a+β*b
    let k := -w*W
    have hW : (l : ℤ) ∣ W+k*v := by
      refine ⟨u*W, ?_⟩
      dsimp [k]
      linear_combination -W*hw
    have ha : (l : ℤ) ∣ a+k*v*p := by
      have he : a+k*v*p=p*(W+k*v)+β*(q*a-p*b) := by
        dsimp [W]
        linear_combination -a*hα
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_right hW p) (dvd_mul_of_dvd_right hD β)
    have hb : (l : ℤ) ∣ b+k*v*q := by
      have he : b+k*v*q=q*(W+k*v)-α*(q*a-p*b) := by
        dsimp [W]
        linear_combination -b*hα
      rw [he]
      exact dvd_sub (dvd_mul_of_dvd_right hW q) (dvd_mul_of_dvd_right hD α)
    exact no_common_prime (all k) hl ha hb
  · intro primes k
    apply coprime_of_no_common_prime
    intro l hl ha hb
    have hD : (l : ℤ) ∣ q*a-p*b := by
      have h := dvd_sub (dvd_mul_of_dvd_right ha q) (dvd_mul_of_dvd_right hb p)
      have he : q*a-p*b=q*(a+k*v*p)-p*(b+k*v*q) := by ring
      rw [he]
      exact h
    have hv := primes l hl hD
    have hka : (l : ℤ) ∣ k*v*p := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv k) p
    have hkb : (l : ℤ) ∣ k*v*q := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv k) q
    have ha0 : (l : ℤ) ∣ a := by
      have h := dvd_sub ha hka
      simpa using h
    have hb0 : (l : ℤ) ∣ b := by
      have h := dvd_sub hb hkb
      simpa using h
    exact no_common_prime base hl ha0 hb0

/-- Testing a tail of a pair of integer affine forms is equivalent to testing
every integer translate. A bad prime residue always recurs on the tail. -/
theorem tail_iff_all (a b P Q : ℤ) (N : ℕ) :
    (∀ n : ℕ, N ≤ n → IsCoprime (a+n*P) (b+n*Q)) ↔
      ∀ k : ℤ, IsCoprime (a+k*P) (b+k*Q) := by
  constructor
  · intro tail k
    apply coprime_of_no_common_prime
    intro l hl ha hb
    let z := k % (l : ℤ) + (N : ℤ)*l
    have hl0 : (0 : ℤ) < l := by exact_mod_cast hl.pos
    have hl1 : (1 : ℤ) ≤ l := by exact_mod_cast hl.one_le
    have hN0 : (0 : ℤ) ≤ N := by positivity
    have hz : (N : ℤ) ≤ z := by
      have hm := Int.emod_nonneg k (by omega : (l : ℤ) ≠ 0)
      dsimp [z]
      nlinarith
    have hz0 : 0 ≤ z := hN0.trans hz
    have hcast : (z.toNat : ℤ)=z := Int.toNat_of_nonneg hz0
    have hNz : N ≤ z.toNat := by exact_mod_cast (show (N : ℤ) ≤ (z.toNat : ℤ) by simpa [hcast])
    have hd : (l : ℤ) ∣ z-k := by
      have h := dvd_add (Int.dvd_emod_sub_self (x := k) (m := (l : ℤ)))
        (Int.dvd_mul_left (N : ℤ) l)
      have he : z-k=(k % (l : ℤ)-k)+(N : ℤ)*l := by dsimp [z]; ring
      rw [he]
      exact h
    have ha' : (l : ℤ) ∣ a+(z.toNat : ℤ)*P := by
      rw [hcast]
      have he : a+z*P=(a+k*P)+(z-k)*P := by ring
      rw [he]
      exact dvd_add ha (dvd_mul_of_dvd_left hd P)
    have hb' : (l : ℤ) ∣ b+(z.toNat : ℤ)*Q := by
      rw [hcast]
      have he : b+z*Q=(b+k*Q)+(z-k)*Q := by ring
      rw [he]
      exact dvd_add hb (dvd_mul_of_dvd_left hd Q)
    exact no_common_prime (tail z.toNat hNz) hl ha' hb'
  · intro all n _
    exact all n

/-- Exact clock criterion applies to an eventual affine tail, not only to a
two-sided family. -/
theorem primitive_tail_clock (a b p q v : ℤ) (N : ℕ)
    (base : IsCoprime a b) (direction : IsCoprime p q) :
    (∀ n : ℕ, N ≤ n → IsCoprime (a+n*v*p) (b+n*v*q)) ↔
      ∀ l : ℕ, l.Prime → (l : ℤ) ∣ q*a-p*b → (l : ℤ) ∣ v := by
  rw [← primitive_clock a b p q v base direction]
  simpa only [mul_assoc] using tail_iff_all a b (v*p) (v*q) N

/-- Scaled form used for an ordinary fixed-gcd lane. -/
theorem scaled_tail_clock (a b p q v : ℤ) (g N : ℕ) (hg : 0 < g)
    (base : IsCoprime a b) (direction : IsCoprime p q) :
    (∀ n : ℕ, N ≤ n →
      Int.gcd ((g : ℤ)*(a+n*v*p)) ((g : ℤ)*(b+n*v*q))=g) ↔
      ∀ l : ℕ, l.Prime → (l : ℤ) ∣ q*a-p*b → (l : ℤ) ∣ v := by
  rw [← primitive_tail_clock a b p q v N base direction]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro _
  rw [Int.gcd_mul_left, Int.natAbs_natCast, Int.isCoprime_iff_gcd_eq_one]
  constructor
  · intro h
    nlinarith
  · intro h
    simp [h]

/-- A fixed gcd divides both increments. A primitive rational direction then
forces the whole stride to contain the factor q*g. -/
theorem stride_factor (p q S T g : ℤ) (hg : g ≠ 0)
    (direction : IsCoprime p q) (slope : q*S=p*T)
    (hS : g ∣ S) (hT : g ∣ T) :
    ∃ v : ℤ, T=g*q*v ∧ S=g*p*v := by
  obtain ⟨s, rfl⟩ := hS
  obtain ⟨t, rfl⟩ := hT
  obtain ⟨α, β, hα⟩ := direction
  have relation : q*s=p*t := by
    apply mul_left_cancel₀ hg
    linear_combination slope
  refine ⟨α*s+β*t, ?_, ?_⟩
  · linear_combination -g*t*hα-g*α*relation
  · linear_combination -g*s*hα+g*β*relation

/-- Any eventual constant-gcd family has gcd-divisible increments. -/
theorem increments_divisible (B M S T : ℤ) (g N : ℕ)
    (tail : ∀ n : ℕ, N ≤ n → Int.gcd (B+n*S) (M+n*T)=g) :
    (g : ℤ) ∣ S ∧ (g : ℤ) ∣ T := by
  have h0 := tail N le_rfl
  have h1 := tail (N+1) (by omega)
  have left0 : (g : ℤ) ∣ B+(N : ℤ)*S := by rw [← h0]; exact Int.gcd_dvd_left _ _
  have left1 : (g : ℤ) ∣ B+((N+1 : ℕ) : ℤ)*S := by rw [← h1]; exact Int.gcd_dvd_left _ _
  have right0 : (g : ℤ) ∣ M+(N : ℤ)*T := by rw [← h0]; exact Int.gcd_dvd_right _ _
  have right1 : (g : ℤ) ∣ M+((N+1 : ℕ) : ℤ)*T := by rw [← h1]; exact Int.gcd_dvd_right _ _
  have heS : (B+((N+1 : ℕ) : ℤ)*S)-(B+(N : ℤ)*S)=S := by push_cast; ring
  have heT : (M+((N+1 : ℕ) : ℤ)*T)-(M+(N : ℤ)*T)=T := by push_cast; ring
  exact ⟨by simpa only [heS] using dvd_sub left1 left0,
    by simpa only [heT] using dvd_sub right1 right0⟩

/-- Full exact fixed-gcd criterion, with no stride divisibility assumed.
The initial pair has gcd g and its direction p/q is primitive. -/
theorem lane_tail_clock (a b p q S T : ℤ) (g N : ℕ) (hg : 0 < g)
    (base : IsCoprime a b) (direction : IsCoprime p q) (slope : q*S=p*T) :
    (∀ n : ℕ, N ≤ n → Int.gcd ((g : ℤ)*a+n*S) ((g : ℤ)*b+n*T)=g) ↔
      ∃ v : ℤ, T=(g : ℤ)*q*v ∧ S=(g : ℤ)*p*v ∧
        ∀ l : ℕ, l.Prime → (l : ℤ) ∣ q*a-p*b → (l : ℤ) ∣ v := by
  have normalize (v : ℤ) :
      (∀ n : ℕ, N ≤ n →
        Int.gcd ((g : ℤ)*a+n*((g : ℤ)*p*v)) ((g : ℤ)*b+n*((g : ℤ)*q*v))=g) ↔
        ∀ l : ℕ, l.Prime → (l : ℤ) ∣ q*a-p*b → (l : ℤ) ∣ v := by
    have ha (n : ℕ) : (g : ℤ)*a+n*((g : ℤ)*p*v)=(g : ℤ)*(a+n*v*p) := by ring
    have hb (n : ℕ) : (g : ℤ)*b+n*((g : ℤ)*q*v)=(g : ℤ)*(b+n*v*q) := by ring
    simp_rw [ha, hb]
    exact scaled_tail_clock a b p q v g N hg base direction
  constructor
  · intro tail
    obtain ⟨hS, hT⟩ := increments_divisible ((g : ℤ)*a) ((g : ℤ)*b) S T g N tail
    obtain ⟨v, eqT, eqS⟩ := stride_factor p q S T g (by exact_mod_cast (ne_of_gt hg))
      direction slope hS hT
    refine ⟨v, eqT, eqS, ?_⟩
    apply (normalize v).mp
    simpa only [← eqT, ← eqS] using tail
  · rintro ⟨v, eqT, eqS, primes⟩
    have tail := (normalize v).mpr primes
    simpa only [← eqT, ← eqS] using tail

#print axioms primitive_clock
#print axioms tail_iff_all
#print axioms primitive_tail_clock
#print axioms scaled_tail_clock
#print axioms stride_factor
#print axioms increments_divisible
#print axioms lane_tail_clock

end A262922.PrimitiveClock
