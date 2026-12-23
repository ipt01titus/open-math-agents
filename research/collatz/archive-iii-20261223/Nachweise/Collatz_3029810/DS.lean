import Std
namespace DS
theorem dsMesh (d u v : Nat) (h : u+3*d ≤ v) (_g : 6*d ≤ v) : u ≤ v := by omega
theorem dsRun (x y l : Nat) (h : y+1 = 3^l*(x+1)) : 3^l ≤ y+1 := by
  rw [h, Nat.mul_add, Nat.mul_one]
  omega

-- Extract a bit height bound from the product deficit.
theorem height (n b h : Nat) (h1 : n ≤ 2*(b+h)) (h2 : 4*b ≤ n) :
    n ≤ 4*h := by omega

-- If product deficit in bits is q/2, height H in bits at most 3N,
-- then the desired q/(8N) plus rounding q/(32N) fits.
theorem slack (q H N : Nat) (hh : H ≤ 3*N) :
    5*(q*H) ≤ 16*(q*N) := by
  have t := Nat.mul_le_mul_left q hh
  rw [Nat.mul_left_comm q 3 N] at t
  omega

-- Absolute change of two rounded values, scaled by the denominator.
theorem roundOne (a b m x y t : Nat)
    (ha : m*x ≤ a) (_ha' : a < m*x+m)
    (hb : m*y ≤ b) (hb' : b < m*y+m)
    (hc : a ≤ b+t) : m*(x-y) ≤ t+m := by
  rw [Nat.mul_sub]
  omega

theorem totalVariation (d r V : Nat) (hr : d ≤ r)
    (hv : V ≤ 32*(97*r)+d) : V ≤ 4096*r := by omega

theorem signedCount : 2*3*4097 < 2^15 := by decide
theorem exponent : 47*3+18*64 < 4096/3 := by decide
#print axioms slack
#print axioms roundOne
end DS
