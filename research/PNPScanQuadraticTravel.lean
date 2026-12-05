import PNPScanHalfVisits
/-! Quantitative quadratic travel from factorially many distinguishable permutations. -/
namespace ScanQuadraticTravel
open Finset

def rows (k : ℕ) := 8 * 2^k
def width (k : ℕ) := k+4
def cells (k : ℕ) := 2*width k+1+2*rows k*(width k+12)
def cuts (k : ℕ) := 4*2^k*(width k+12)
def information (k : ℕ) := k*2^k

theorem factorial_entropy (k : ℕ) :
    2 ^ information k ≤ (2*2^k).factorial := by
  let r := 2^k
  have powBound : r^r ≤ (r+1).ascFactorial r :=
    (Nat.pow_le_pow_left (Nat.le_succ r) r).trans (Nat.pow_succ_le_ascFactorial _ _)
  have fpos := Nat.factorial_pos r
  calc
    _ = r^r := by simp [information,r,pow_mul]
    _ ≤ _ := powBound
    _ ≤ r.factorial*(r+1).ascFactorial r := Nat.le_mul_of_pos_left _ fpos
    _ = _ := by rw [Nat.factorial_mul_ascFactorial]; simp [r,two_mul]

theorem proportions (k : ℕ) (large : 16 ≤ k) :
    cells k ≤ 5*cuts k ∧ cells k ≤ 40*information k := by
  have hp : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  dsimp [cells,cuts,rows,width,information]
  constructor <;> nlinarith [Nat.mul_le_mul_right (2^k) large, Nat.mul_le_mul_left k hp]

theorem travel {Q : Type} [Fintype Q] (k d : ℕ) (hk : 16 ≤ k) (hd : 0 < d)
    (alq : Fintype.card Q + 1 ≤ 2^d) (big : 4*d ≤ information k)
    (code : Fin (cuts k) → Equiv.Perm (Fin (2*2^k)) → List Q)
    (inj : ∀ c, Function.Injective (code c)) :
    ∃ p, (cells k)^2 ≤ 1600*d*(∑ c, (code c p).length) := by
  classical
  let a := information k
  let t := a/(2*d)
  have hd2 : 0 < 2*d := by omega
  have eu := Nat.mod_add_div a (2*d)
  have rem := Nat.mod_lt a hd2
  change a % (2*d) + 2*d*t = a at eu
  have largeA : 4*d ≤ a := big
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le hd2).mpr (by simp; omega)
  have dt : 2*d ≤ 2*d*t := Nat.le_mul_of_pos_right _ ht
  have near : a ≤ 4*d*t := by nlinarith
  have productPos : 0 < d*t := Nat.mul_pos hd ht
  have productLe : 2*d*t ≤ a := by omega
  have exponent : d*t+1 ≤ a := by nlinarith
  let K := Fintype.card (Equiv.Perm (Fin (2*2^k)))
  let B := (Fintype.card Q+1)^t
  have half : 2*B ≤ K := by
    calc
      _ ≤ 2*(2^d)^t := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left alq _)
      _ = 2^(d*t+1) := by rw [pow_succ,pow_mul,Nat.mul_comm]
      _ ≤ 2^a := Nat.pow_le_pow_right (by decide) exponent
      _ ≤ _ := by simpa [K,Fintype.card_perm,a] using factorial_entropy k
  have hK : 0 < K := Fintype.card_pos
  obtain ⟨p,hp⟩ := ScanCrossings.one_input_many_cuts t code inj
  change Fintype.card (Fin (cuts k))*((K-B)*t) ≤ K * ∑ c, (code c p).length at hp
  rw [Fintype.card_fin] at hp
  have split : K ≤ 2*(K-B) := by omega
  have time : cuts k*t ≤ 2*∑ c, (code c p).length := by
    apply Nat.le_of_mul_le_mul_left _ hK
    calc
      K*(cuts k*t) ≤ (2*(K-B))*(cuts k*t) := Nat.mul_le_mul_right _ split
      _ = 2*(cuts k*((K-B)*t)) := by ring
      _ ≤ 2*(K*∑ c, (code c p).length) := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  obtain ⟨cBound,nBound⟩ := proportions k hk
  have n2 : cells k ≤ 40*(4*d*t) := nBound.trans (Nat.mul_le_mul_left 40 near)
  refine ⟨p,?_⟩
  calc
    _ = cells k*cells k := by ring
    _ ≤ (5*cuts k)*(40*(4*d*t)) := Nat.mul_le_mul cBound n2
    _ = 800*d*(cuts k*t) := by ring
    _ ≤ 800*d*(2*∑ c, (code c p).length) := Nat.mul_le_mul_left _ time
    _ = _ := by ring

#print axioms travel
end ScanQuadraticTravel
