import Mathlib

/-! Algebraic and finite lemmas for the linear SAT reduction, the punctured matching
patch and the rate comparison. Do not import any conjecture from the target module. -/
namespace ScanGirthMaxima

def one (a b c : Bool) : Prop := a.toNat + b.toNat + c.toNat = 1

instance (a b c : Bool) : Decidable (one a b c) := inferInstanceAs
  (Decidable (a.toNat + b.toNat + c.toNat = 1))

def selectors (a b c : Bool) : Prop :=
  ∃ i j k u v w : Bool, one i j k ∧ one i (!a) u ∧ one j (!b) v ∧ one k (!c) w

theorem selector_exact (a b c : Bool) : selectors a b c ↔ (a || b || c) = true := by
  cases a <;> cases b <;> cases c <;> unfold selectors <;> decide

theorem one_hub (a b x y z : ℕ) (hx : a+b+x=1) (hy : a+b+y=1)
    (hz : a+b+z=1) : x=y ∧ y=z := by omega

theorem cubic_size (m : ℕ) : 3*m+3*(6*m)=21*m ∧ 9*m+2*(6*m)=21*m := by omega

/-- Three missing occurrences in a balanced patch must be all zero or all one. -/
theorem three_ports (n k a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (total : 3*n+a+b+c = 3*k) :
    (a=0 ∧ b=0 ∧ c=0) ∨ (a=1 ∧ b=1 ∧ c=1) := by omega

theorem lift_size (r : ℕ) : 3*r + 6*r*15 = 93*r ∧ 9*r+6*r*14=93*r := by omega

theorem lift_cover_factor (r k : ℕ) (hr : r=3*k) :
    (2:ℕ)^(6*k)*4^(6*(r-k)) = 2^(10*r) := by
  subst r
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
  congr 1
  omega

theorem lift_parity_factor (r d : ℕ) : (16:ℕ)^(6*r)*2^d = 2^(d+24*r) := by
  rw [show (16:ℕ) = 2^4 by decide, ← pow_mul, ← pow_add]
  congr 1
  omega

/-- A passage through a patch needs six internal edges; distinct external
attachment vertices rule out returning in only two more edges. -/
theorem mixed_cycle_length (inside outside : ℕ) (hi : 6 ≤ inside)
    (ho : 4 ≤ outside) : 10 ≤ inside+outside := by omega

/-- Compensation for an arbitrary fixed linear size expansion in a budget stage. -/
theorem linear_stage (k q r n b : ℕ) (h : r ≤ q*n) (hb : k*(q*b) ≤ r)
    (hq : 0 < q) : k*b ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    q*(k*b) = k*(q*b) := by ring
    _ ≤ r := hb
    _ ≤ q*n := h

/-- The original padding produces R=4r+6. Every literal, its leading tag and
a rounded time allowance fit the displayed linear ceiling for r≥1. -/
theorem literal_ceiling (r e : ℕ) (hr : 1 ≤ r) (he : e ≤ 3*(4*r+6)+3) :
    (3*(4*r+6)+2)+1+e ≤ 66*r := by omega

#print axioms selector_exact
#print axioms one_hub
#print axioms cubic_size
#print axioms three_ports
#print axioms lift_size
#print axioms lift_cover_factor
#print axioms lift_parity_factor
#print axioms mixed_cycle_length
#print axioms linear_stage
#print axioms literal_ceiling
end ScanGirthMaxima
