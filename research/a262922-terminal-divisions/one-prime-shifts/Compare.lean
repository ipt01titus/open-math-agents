import Mathlib

/-! Integer tests for two distinct first reset offsets with the same
signed seed. The path data at i are G_i (divisor product) and A_i
(additive contribution), with G_i*s_i=s_1+A_i. -/
namespace A262922.Compare

/-- Reset alignment recovers the initial slope exactly by cross multiplication. -/
theorem recover (G A j y u v n q : ℕ)
    (transport : G*n*v = (u+A*v)*q) (align : y*q = j*n) (hq : 0 < q) :
    (G*y)*v = j*(u+A*v) := by
  apply mul_right_cancel₀ hq.ne'
  calc
    G*y*v*q = G*(y*q)*v := by ring
    _ = j*(G*n*v) := by rw [align]; ring
    _ = j*(u+A*v)*q := by rw [transport]; ring

/-- Two distinct reduced slopes on the same initial word are separated at
the earlier reset by the reciprocal product of the reset distances. -/
theorem separation {G j J a b : ℕ} (small : G * (a*J) < G * (b*j) + 6*(j*J))
    (small' : G * (b*j) < G * (a*J) + 6*(j*J)) (diff : a*J ≠ b*j) :
    G < 6*(j*J) := by
  rcases lt_or_gt_of_ne diff with h | h
  · have low := Nat.mul_le_mul_left G (show a*J+1 ≤ b*j by omega)
    rw [mul_add, mul_one] at low
    omega
  · have low := Nat.mul_le_mul_left G (show b*j+1 ≤ a*J by omega)
    rw [mul_add, mul_one] at low
    omega

/-- If every fourth step divides, the common product is large.
A block is counted by its final transition. -/
theorem block_product (G : ℕ → ℕ) (k : ℕ) (one : 1 ≤ G 0)
    (blocks : ∀ t < k, 2*G (4*t) ≤ G (4*(t+1))) : 2^k ≤ G (4*k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ (ih fun t h => blocks t (by omega))).trans
      (blocks k (by omega))

/-- Discard the endpoints of a residue interval: each remaining residue
gives an entire neighborhood with no p-multiple. -/
theorem clear_window {B p r H i : ℕ} (hr : B%p = r) (lo : H < r)
    (hi : r+H < p) (idx : i ≤ H) : ¬ p ∣ B+i ∧ ¬ p ∣ B-i := by
  have hp : 0 < p := by omega
  have low : r ≤ B := hr ▸ Nat.mod_le B p
  constructor
  · intro d
    have h := Nat.mod_eq_zero_of_dvd d
    rw [Nat.add_mod, hr, Nat.mod_eq_of_lt (show i < p by omega),
      Nat.mod_eq_of_lt (show r+i < p by omega)] at h
    omega
  · intro d
    have e := (Nat.modEq_zero_iff_dvd.mpr d).add_right i
    rw [Nat.sub_add_cancel (show i ≤ B by omega), zero_add] at e
    change B%p = i%p at e
    rw [hr,Nat.mod_eq_of_lt (show i < p by omega)] at e
    omega

/-- Potential at the preceding addition bounds the inverse initial slope.
Here t,w are the slope and potential at -1, u is the projected input
at the origin, and v is the inverse slope just after that division. -/
theorem inverse_window (R t w u v : ℚ) (nonneg : 0 ≤ t)
    (upper : w - 5*t < 6) (lower : -1 < w)
    (projection : u = (R-1)*(t+1)-(w+t)) (division : v*(t+1) = u) :
    R-7 < v ∧ v < R := by
  have h : 0 < t+1 := by linarith
  constructor
  · apply (mul_lt_mul_iff_left₀ h).mp
    nlinarith
  · apply (mul_lt_mul_iff_left₀ h).mp
    nlinarith

/-- The inverse-slope bound, in integer form, forces a large denominator. -/
theorem narrow {R q n : ℕ} (hn : 0 < n)
    (low : R*n < q + 7*n) (high : q < R*n) :
    R ≤ q + 6 ∧ 0 < R*n-q ∧ R*n-q < 7*n := by
  refine ⟨?_, by omega, by omega⟩
  by_contra! h
  have h' := Nat.mul_le_mul_right n (show q+7 ≤ R by omega)
  have wider : q ≤ q*n := Nat.le_mul_of_pos_right q hn
  rw [Nat.add_mul] at h'
  omega

/-- A scaled slope n/q, reduced, whose product with B and with B+F
is integral has q dividing F. Here B may have factors in common with q. -/
theorem end_denom {B F q n : ℕ} (cop : n.Coprime q)
    (left : q ∣ B*n) (right : q ∣ (B+F)*n) : q ∣ F := by
  rw [add_mul] at right
  exact cop.symm.dvd_of_dvd_mul_right ((Nat.dvd_add_iff_right left).mpr right)

/-- The total cost of a single congruence class at each positive
depth b=1,...,a is bounded by the geometric sum. -/
theorem pin_count (p a : ℕ) (hp : 1 < p) :
    (p-1) * (∑ b ∈ Finset.range a, p^b) + 1 = p^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have h : (p-1)*p^a+p^a = p^a*p := by
      rw [← Nat.succ_mul, show (p-1).succ = p by omega,
        mul_comm]
    omega

#print axioms end_denom
#print axioms pin_count
#print axioms inverse_window
#print axioms narrow
#print axioms recover
#print axioms separation
#print axioms block_product
#print axioms clear_window
end A262922.Compare
