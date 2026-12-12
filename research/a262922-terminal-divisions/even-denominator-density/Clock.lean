import Mathlib

/-! A constant-denominator block and finite witnesses for a changing gcd.
Here b = q*(w+1) is shifted up so that natural numbers suffice for w >= -1. -/
namespace A262922.Clock

/-- b+q*x = C*n+q where C=m+R-1. When d | n, the congruence b = q mod d detects d | x.
The clock uses gcd(|b-q|, m, n). -/
theorem reduced_test {m x n q b C d : ℕ}
    (id : b + q*x = C*n + q) (red : n.Coprime q)
    (cancel : x.gcd m ∣ n) :
    d ∣ x.gcd m ↔ d ∣ m ∧ d ∣ n ∧ b % d = q % d := by
  constructor
  · intro hd
    have dn := hd.trans cancel
    have dx := hd.trans (Nat.gcd_dvd_left _ _)
    have hz := congrArg (fun z => z % d) id
    have qx := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right dx q)
    have cn := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right dn C)
    change (b+q*x) % d = (C*n+q) % d at hz
    rw [Nat.add_mod, qx, add_zero, Nat.mod_mod, Nat.add_mod, cn, zero_add,
      Nat.mod_mod] at hz
    exact ⟨hd.trans (Nat.gcd_dvd_right _ _),dn,hz⟩
  · rintro ⟨dm,dn,db⟩
    have cq : d.Coprime q := Nat.Coprime.of_dvd_left dn red
    have cn : d ∣ C*n := dvd_mul_of_dvd_right dn C
    have hq : b ≡ q [MOD d] := db
    have h : b + q*x ≡ b + 0 [MOD d] := by
      rw [id, add_zero]
      exact ((Nat.modEq_zero_iff_dvd.mpr cn).add_right q).trans
        (by simpa using hq.symm)
    have dx := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' b h)
    exact Nat.dvd_gcd (cq.dvd_of_dvd_mul_left dx) dm

/-- The state update with the shifted variable. -/
theorem update {C n q x y b b' g n' : ℕ}
    (id : b+q*x = C*n+q) (id' : b'+q*y = (C+1)*n'+q)
    (step : (y = x+C+1 ∧ n' = n+q ∧ g = 1) ∨ (x = g*y ∧ n = g*n')) :
    g*b' + q = b+n+g*q := by
  rcases step with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · nlinarith
  · nlinarith [congrArg (fun z => g*z) id']

/-- A common prime factor divides the determinant. Both signs are included
to avoid truncation of subtraction on natural numbers. -/
theorem det_bound {a b c d t p : ℕ}
    (ha : p ∣ a+c*t) (hb : p ∣ b+d*t) :
    p ∣ (a*d - b*c) ∧ p ∣ (b*c - a*d) := by
  have u := dvd_mul_of_dvd_left ha d
  have v := dvd_mul_of_dvd_left hb c
  rw [add_mul, mul_right_comm c t d] at u
  rw [add_mul, mul_right_comm d t c, mul_comm d c] at v
  constructor
  · simpa only [Nat.add_sub_add_right] using Nat.dvd_sub u v
  · simpa only [Nat.add_sub_add_right] using Nat.dvd_sub v u

/-- A common prime factor is witnessed at a translate of index less than p. -/
theorem replay {a c t p : ℕ} (h : p ∣ a+c*t) :
    p ∣ a+c*(t%p) := by
  apply Nat.dvd_of_mod_eq_zero
  have hz := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, Nat.mul_mod] at hz
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  exact hz

/-- The finite verification implication for each lane.
The determinant bound K may be replaced by a sharper bound on possible primes. -/
theorem all_translates {a b c d K : ℕ}
    (bound : ∀ t p : ℕ, Nat.Prime p → p ∣ a+c*t → p ∣ b+d*t → p ≤ K)
    (initial : ∀ t < K, (a+c*t).Coprime (b+d*t)) :
    ∀ t, (a+c*t).Coprime (b+d*t) := by
  intro t
  by_contra h
  obtain ⟨p,hp,e,f⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have lt := lt_of_lt_of_le (Nat.mod_lt t hp.pos) (bound _ _ hp e f)
  exact hp.not_dvd_one (by
    have dv := Nat.dvd_gcd (replay e) (replay f)
    rwa [(initial _ lt).gcd_eq_one] at dv)

/-- Finite test using the sharper invariant q*x-n*m, after removing g.
The slopes of the two linear forms have ratio n/q. -/
theorem finite_lane {a b c d n q K : ℕ} (parallel : c*n = d*q)
    (label : a*n ≠ b*q) (upper : a*n ≤ b*q+K) (lower : b*q ≤ a*n+K)
    (initial : ∀ t < K, (a+c*t).Coprime (b+d*t)) :
    ∀ t, (a+c*t).Coprime (b+d*t) := by
  apply all_translates _ initial
  intro t p _ ha hb
  have u := dvd_mul_of_dvd_left ha n
  have v := dvd_mul_of_dvd_left hb q
  rw [add_mul, mul_right_comm c t n, parallel] at u
  rw [add_mul, mul_right_comm d t q] at v
  rcases lt_or_gt_of_ne label with h | h
  · have dv : p ∣ b*q-a*n := by
      simpa only [Nat.add_sub_add_right] using Nat.dvd_sub v u
    exact (Nat.le_of_dvd (by omega) dv).trans (by omega)
  · have dv : p ∣ a*n-b*q := by
      simpa only [Nat.add_sub_add_right] using Nat.dvd_sub u v
    exact (Nat.le_of_dvd (by omega) dv).trans (by omega)

#print axioms finite_lane
#print axioms reduced_test
#print axioms update
#print axioms det_bound
#print axioms replay
#print axioms all_translates
end A262922.Clock
