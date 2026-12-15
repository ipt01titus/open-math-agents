import PNPNandShiftGuard

/-!
# An unbounded parameter range for the nested-marker error theorem

Research with @ipt01titus. The asymptotic comparison is internal to Lean.
-/

namespace ResetScan.Shift.Nested
open Synthesis FreeScan NandCube Erasure OrderedScan

variable {k L P d T : ℕ}

lemma hundred (hk : 16 ≤ k) : 100*(k+1) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ]; omega

lemma chargeBound (hk : 16 ≤ k) (hL : L ≤ 2^(16*k+8)) : charge L ≤ 2^(2^k) := by
  let R := 16*k+8
  have pos : 0 < (2:ℕ)^R := by positivity
  have h : L+1 ≤ 2*2^R := by change L ≤ 2^R at hL; omega
  have hm := Nat.pow_le_pow_left h 2
  have large := hundred hk
  calc
    charge L ≤ 2*(1+(2*2^R)^2) := by unfold charge; omega
    _ ≤ 2^(2*R+4) := by
      rw [pow_add (2:ℕ) (2*R) 4, mul_comm 2 R, pow_mul (2:ℕ) R 2]
      nlinarith [Nat.mul_self_le_mul_self pos]
    _ ≤ 2^(2^k) := Nat.pow_le_pow_right (by decide) (by unfold R; omega)

lemma affordable (hk : 16 ≤ k) (hP : 8*P ≤ 2^k) (hd : d+T ≤ 2^k)
    (hL : L ≤ 2^(16*k+8)) :
    2 ^ (P*(2^(3*k)+1)) * (charge L ^ d * 2 ^ T) < 2 ^ (2 ^ (4*k)) := by
  have pos : 0 < (2:ℕ)^(3*k) := by positivity
  have one : 1 ≤ (2:ℕ)^k := by exact Nat.one_le_two_pow
  have first : 4*(P*(2^(3*k)+1)) ≤ 2^(4*k) := by
    calc
      _ ≤ (8*P)*2^(3*k) := by nlinarith [Nat.mul_le_mul_left P pos]
      _ ≤ 2^k*2^(3*k) := Nat.mul_le_mul_right _ hP
      _ = 2^(4*k) := by rw [← pow_add]; ring_nf
  have rest : 2*(2^k*d+T) ≤ 2^(4*k) := by
    calc
      _ ≤ 2*(2^k*(d+T)) := by nlinarith [Nat.mul_le_mul_right T one]
      _ ≤ 2*(2^k*2^k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
      _ = 2^(k+k+1) := by rw [pow_succ,pow_add]; ring
      _ ≤ 2^(4*k) := Nat.pow_le_pow_right (by decide) (by omega)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (chargeBound hk hL) d)))
  rw [← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have nz : 0 < (2:ℕ)^(4*k) := by positivity
  omega

variable {I : Type} [Fintype I] [AddCommGroup I]

omit [AddCommGroup I] in
lemma gateRange (hk : 16 ≤ k) (hq : Fintype.card I = 2*k) :
    let G := gates (2*k) 1 1 2 1 + added I
    (16*k+8)+2+G < 2^(4*((16*k+8)+1)) ∧ 8*G ≤ (32*k+16)^3 := by
  have eq : gates (2*k) 1 1 2 1 + added I = 56*k^2 + 64*k + 24 := by
    unfold gates added extra
    rw [hq,show cost 1 1 2 1 = 28 by decide]
    ring
  dsimp only
  rw [eq]
  constructor
  · calc
      _ ≤ (100*(k+1))^2 := by nlinarith
      _ ≤ (2^k)^2 := Nat.pow_le_pow_left (hundred hk) _
      _ < 2^(4*((16*k+8)+1)) := by
        rw [← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
  · nlinarith [Nat.zero_le (k^3)]

omit [AddCommGroup I] in
theorem layouts (hq : Fintype.card I = 2*k) :
    Nonempty (Ports I (16*k+8) (10*k+7)) ∧
    Nonempty (Ports I (10*k+7) (4*k+6)) ∧ Nonempty (Locks (4*k+6) (4*k)) := by
  refine ⟨⟨Fintype.equivOfCardEq ?_⟩, ⟨Fintype.equivOfCardEq ?_⟩, ⟨Fintype.equivOfCardEq ?_⟩⟩ <;>
    simp [hq] <;> omega

/-- At every scale k ≥ 31250. The number of menu entries may be almost
2^(2k), and both the probe counts and the query lengths may be exponential. -/
theorem rangeErrors {α : Type} {m : ℕ} (hk : 31250 ≤ k) (hq : Fintype.card I = 2*k)
    (e : Ports I (16*k+8) (10*k+7)) (f : Ports I (10*k+7) (4*k+6)) (p : Locks (4*k+6) (4*k))
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (simulate : ∀ X : Block (16*k+8), Resistant I X →
      ∃ (menu : Fin m → Obs (Bits (16*k+8))) (proxy : Block (16*k+8) → α),
        Tree menu P L d T proxy ∧ (∀ j, Allowed (embedded e f p).fill (menu j)) ∧
        ∀ Y, Resistant I Y → SameInfo I X Y → proxy Y = blockState start step (16*k+8) Y)
    (few : m < 2^(2*k)) (hP : 8*P ≤ 2^k) (hd : d+T ≤ 2^k) (hL : L ≤ 2^(16*k+8)) :
    let n := 32*k+16
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ v ∈ W, v.length = 2^n ∧ ¬(out (v.foldl step start) = true ↔ Fits n ((n+1)^4) v) := by
  have big : 16 ≤ k := by omega
  obtain ⟨room,cap⟩ := gateRange big hq
  apply errors e f p (g := 2*k) (a := 1) (b := 1) (u := 0) (B := 2) (s := 1)
    (n := 32*k+16) (K := 2*k) (w := k) (h := 2^(3*k))
    (by omega) (by omega) start step out simulate (by omega) (by decide)
    room cap (by omega) _ _ few (affordable big hP hd hL)
  · rw [← pow_add, show k+3*k = 4*k by omega]
  · norm_num
    omega

end ResetScan.Shift.Nested

