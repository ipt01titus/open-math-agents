import Mathlib

/-! Periods of a nonempty product factor. An even-parity padding space
preserves the underlying decision task and multiplies its witness count. -/
namespace ScanVisiblePeriods
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def Period (p : G → Prop) (u : G) := ∀ x, p x ↔ p (x+u)
def Both (p : G → Prop) (q : H → Prop) (z : G × H) := p z.1 ∧ q z.2

theorem product_period (p : G → Prop) (q : H → Prop) (hp : ∃ x, p x) (hq : ∃ y, q y)
    (u : G) (v : H) :
    Period (Both p q) (u,v) ↔ Period p u ∧ Period q v := by
  obtain ⟨x₀,hx⟩ := hp
  obtain ⟨y₀,hy⟩ := hq
  constructor
  · intro h
    obtain ⟨hu,hv⟩ := (h (x₀,y₀)).mp ⟨hx,hy⟩
    constructor
    · intro x
      exact ⟨fun px => ((h (x,y₀)).mp ⟨px,hy⟩).1,fun px => ((h (x,y₀)).mpr ⟨px,hv⟩).1⟩
    · intro y
      exact ⟨fun qy => ((h (x₀,y)).mp ⟨hx,qy⟩).2,fun qy => ((h (x₀,y)).mpr ⟨hu,qy⟩).2⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩
    exact and_congr (a x) (b y)

theorem subspace_period (S : AddSubgroup H) (v : H) :
    Period (fun y => y ∈ S) v ↔ v ∈ S := by
  constructor
  · intro h
    simpa using (h 0).mp S.zero_mem
  · intro hv y
    constructor
    · exact fun h => S.add_mem h hv
    · intro h
      simpa using S.sub_mem h hv

theorem missing_one (bad u : G) :
    Period (fun x => x ≠ bad) u ↔ u=0 := by
  constructor
  · intro h
    have e : bad + u = bad := by simpa using (h bad).not.mp (not_not.mpr rfl)
    exact (add_eq_left.mp e)
  · rintro rfl x
    simp

def jointEquiv (p q : G → Prop) (S : AddSubgroup H) :
    {z : G × H // Both p (fun y => y ∈ S) z ∧ Both q (fun y => y ∈ S) z} ≃
      {x : G // p x ∧ q x} × ↥S where
  toFun z := (⟨z.val.1,z.property.1.1,z.property.2.1⟩,⟨z.val.2,z.property.1.2⟩)
  invFun v := ⟨(v.1.val,v.2.val),⟨v.1.property.1,v.2.property⟩,⟨v.1.property.2,v.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Numerical part of the near-logarithmic padding construction. -/
theorem envelope (r H : ℕ) (fits : H ≤ r * 2^r) :
    H ≤ Nat.log2 (2 ^ (2 ^ r)) * Nat.log2 (Nat.log2 (2 ^ (2 ^ r))) := by
  simpa [Nat.log2_two_pow, Nat.mul_comm] using fits

theorem previous_scale (r H : ℕ) (small : (r+1) * 2^(r+1) < H) :
    (r+1) * 2^(r+2) < 2 * H := by
  have bound := Nat.mul_lt_mul_of_pos_left small (by decide : 0 < 2)
  calc
    _ = 2 * ((r+1) * 2^(r+1)) := by rw [show r+2 = (r+1)+1 by omega, pow_succ]; ring
    _ < _ := bound

/-- For every constant c, sufficiently large core lengths H admit a padding
exponent at most H/c. Searching from 1 to the first successful exponent
therefore uses subexponential padding for any constructible growing factor. -/
theorem arbitrary_slack (g : ℕ → ℕ) (mono : Monotone g) (unbounded : ∀ t, ∃ j, t ≤ g j)
    (c : ℕ) (hc : 0 < c) : ∃ start, ∀ H ≥ start,
      ∃ l, 0 < l ∧ l*c ≤ H ∧ H ≤ l * g (2^l) := by
  obtain ⟨j,hj⟩ := unbounded (2*c)
  refine ⟨(j+1)*c, ?_⟩
  intro H large
  let l := H / c
  have lower : j+1 ≤ l := (Nat.le_div_iff_mul_le hc).mpr large
  have lp : 0 < l := by omega
  have upper : l*c ≤ H := Nat.div_mul_le_self H c
  have later : j ≤ 2^l := (show j ≤ l by omega).trans (Nat.le_of_lt (Nat.lt_two_pow_self))
  have strong := hj.trans (mono later)
  have rem : H % c < c := Nat.mod_lt H hc
  have divsum := Nat.mod_add_div H c
  have Hlt : H < l*c + c := by
    change H < H/c*c+c
    rw [Nat.mul_comm (H/c) c]
    omega
  refine ⟨l,lp,upper,?_⟩
  calc
    H ≤ l*c + c := Hlt.le
    _ ≤ l*c + l*c := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ lp) _
    _ = l*(2*c) := by ring
    _ ≤ l*g (2^l) := Nat.mul_le_mul_left _ strong

#print axioms arbitrary_slack
#print axioms envelope
#print axioms previous_scale
#print axioms product_period
#print axioms subspace_period
#print axioms missing_one
#print axioms jointEquiv
end ScanVisiblePeriods
