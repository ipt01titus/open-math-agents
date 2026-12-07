import Mathlib

/-! Counting and gluing lemmas for cubic exact-cover scanners. -/
namespace ScanCubicQuotient

/-- Three copies of every chosen variable must exactly cover all rows. -/
theorem cover_size (n selected portOn : ℕ)
    (hv : portOn = 3*selected) (hr : portOn = n) : n = 3*selected := by omega

/-- Exchange one Boolean incidence on the two sides of a cubic cut. -/
theorem splice_bit (leftSize coverSize a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (balance : 3*coverSize+b = 3*leftSize+a) : a = b := by omega

theorem no_single_bridge (a b : ℕ) : 3*a ≠ 3*b+1 := by omega

/-- Every even parity triple is determined by any two of its coordinates. -/
theorem third_bit (x y z : Bool) (h : xor (xor x y) z = false) : z = xor x y := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem pair_volume (m a b c : ℕ) (hab : m ≤ a*b) (hac : m ≤ a*c) (hbc : m ≤ b*c) :
    m^3 ≤ (a*b*c)^2 := by
  calc
    m^3 = (m*m)*m := by ring
    _ ≤ (a*b*(a*c))*(b*c) := Nat.mul_le_mul (Nat.mul_le_mul hab hac) hbc
    _ = _ := by ring

/-- The independent choices of selected and inactive labels cannot give a
contribution above one to the expected kernel size for this fixed weight type. -/
theorem type_volume (u v m a e b c : ℕ) (hu : u^3 ≤ a) (hv : v^3 ≤ e)
    (hm : m^3 ≤ (a*b*c)^2) (hbc : b*c ≤ e) : u*v*m ≤ a*e := by
  have cub : (u*v*m)^3 ≤ (a*e)^3 := by
    calc
      _ = u^3*v^3*m^3 := by ring
      _ ≤ (a*e)*(a*b*c)^2 := Nat.mul_le_mul (Nat.mul_le_mul hu hv) hm
      _ = (a*e)*(a*(b*c))^2 := by ring
      _ ≤ (a*e)*(a*e)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hbc) _)
      _ = _ := by ring
  by_contra! h
  exact (not_lt_of_ge cub) (Nat.pow_lt_pow_left h (by decide))

/-- The derivative of the exchange exponent is nonpositive after taking logs. -/
theorem exchange_ratio (x : ℝ) : 8*x*(1-x) ≤ (2-x)^2 := by
  nlinarith [sq_nonneg (3*x-2)]

def fitsRows (v : ℕ) (rows : List (ℕ × ℕ × ℕ)) : Bool :=
  rows.all fun (a,b,c) =>
    (v.testBit a).toNat + (v.testBit b).toNat + (v.testBit c).toNat == 1

def capRows : List (ℕ × ℕ × ℕ) :=
  [(2,4,5),(1,2,5),(0,1,3),(0,3,5),(1,2,4),(0,3,4)]

def uniqueRows : List (ℕ × ℕ × ℕ) :=
  [(1,3,5),(2,4,5),(0,2,5),(0,2,3),(0,1,4),(1,3,4)]

theorem cap_exact : ∀ v : Fin 64, fitsRows v.val capRows = decide (v.val=5 ∨ v.val=12) := by
  decide

theorem unique_exact : ∀ v : Fin 64, fitsRows v.val uniqueRows = decide (v.val=6) := by
  decide

/-- In a twin group a single true c-coordinate forces all adjacent c-coordinates. -/
theorem twin_propagates (a b c d : ℕ) (hc : a+b+c=1) (hd : a+b+d=1) :
    c=d ∧ (c=1 → a=0 ∧ b=0) := by omega

theorem fixed_density (n s : ℕ) (h : n ≤ s) : n+6+3*s ≤ 4*s+6 := by omega

#print axioms cover_size
#print axioms splice_bit
#print axioms no_single_bridge
#print axioms third_bit
#print axioms pair_volume
#print axioms type_volume
#print axioms exchange_ratio
#print axioms cap_exact
#print axioms unique_exact
#print axioms twin_propagates
#print axioms fixed_density
end ScanCubicQuotient
