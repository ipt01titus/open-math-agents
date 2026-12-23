import Std
namespace DW

theorem front (a u v c : Nat) (h : 2^a*v = 3*u+1)
    (hc : 2^a = c+2) :
    2^a*(v+1) = 3*(u+1)+c := by
  rw [Nat.mul_add, Nat.mul_one, h, hc]
  omega

-- u and v are forward input and output minus one.
theorem back (a u v : Nat) (h : 2^a*(v+1) = 3*(u+1)+1) :
    3*u+4 = 2^a*v + 2^a := by
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem accumulate (q p a z w r t : Nat)
    (step : q*w+r = p*z+t) :
    a*(q*w)+a*r = p*(a*z)+a*t := by
  rw [← Nat.mul_add, step, Nat.mul_add, Nat.mul_left_comm a p z]

theorem roundLoss (d : Nat) (hd : 2 ≤ d) :
    1000*(2*d-1)+11*d ≤ 185*11*d := by omega

theorem grid : 12^24 < 2^10*11^22 := by decide

theorem ratios (l h gap : Nat) (pos : 0 < h)
    (b : (1000*l ≤ 2171*h ∧ 1000*gap ≥ 414*h) ∨
         (1000*l ≤ 2417*h ∧ 1000*gap ≥ 1168*h)) :
    119*l ≤ 100*(l+gap) := by omega

theorem absorb (y S T W : Nat) (hy : 65536 ≤ y)
    (ts : 2*T ≤ 5*S)
    (err : y*S+y ≤ y*W+6*(T+2)) :
    (y-15)*S ≤ y*W := by
  rw [Nat.sub_mul]
  omega

theorem invert (y : Nat) (hy : 65536 ≤ y) :
    y*y ≤ (y-15)*(y+16) := by
  rw [Nat.sub_mul, Nat.mul_add y y 16, Nat.mul_comm y 16]
  omega
end DW
#print axioms DW.front
#print axioms DW.back
#print axioms DW.accumulate
#print axioms DW.roundLoss
#print axioms DW.grid
#print axioms DW.ratios
#print axioms DW.absorb
#print axioms DW.invert
