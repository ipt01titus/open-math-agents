import RCChecker
namespace RamseyCensus

def repeatPlane (n a : Nat) := (a % (2^(2^n))) ||| (a <<< (2^n))

theorem repeat_low {n a m : Nat} (h : m < 2^n) :
    (repeatPlane n a).testBit m = a.testBit m := by
  simp [repeatPlane, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h, Nat.not_le.mpr h]

theorem repeat_high {n a m : Nat} (h : 2^n ≤ m) :
    (repeatPlane n a).testBit m = a.testBit (m-2^n) := by
  simp [repeatPlane, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h, Nat.not_lt.mpr h]

theorem liftBasis {n : Nat} {pos neg P N : Array Nat} (old : Basis n pos neg)
    (lo : ∀ i : Fin n, atAxis P i = repeatPlane n (atAxis pos i) ∧ atAxis N i = repeatPlane n (atAxis neg i))
    (top : atAxis P n = allMarks n <<< (2^n) ∧ atAxis N n = allMarks n) : Basis (n+1) P N := by
  intro i m
  have bound : m.val < 2^n + 2^n := by simpa only [pow_succ, Nat.mul_two] using m.isLt
  by_cases ii : i.val < n
  · obtain ⟨hp,hn⟩ := lo ⟨i.val,ii⟩
    change atAxis P i.val = _ at hp
    change atAxis N i.val = _ at hn
    rw [hp,hn]
    by_cases small : m.val < 2^n
    · rw [repeat_low small,repeat_low small]
      exact old ⟨i,ii⟩ ⟨m,small⟩
    · have large : 2^n ≤ m.val := by omega
      have l : m.val-2^n < 2^n := by omega
      have bit : m.val.testBit i.val = (m.val-2^n).testBit i.val := by
        simpa [Nat.add_sub_of_le large] using Nat.testBit_two_pow_add_gt ii (m.val-2^n)
      rw [repeat_high large,repeat_high large,bit]
      exact old ⟨i,ii⟩ ⟨m.val-2^n,l⟩
  · have eq : i.val=n := by have := i.isLt; omega
    rw [eq,top.1,top.2]
    by_cases small : m.val < 2^n
    · simp [Nat.testBit_shiftLeft, allMarks, Nat.not_le.mpr small, small, Nat.testBit_lt_two_pow small]
    · have large : 2^n ≤ m.val := by omega
      have l : m.val-2^n < 2^n := by omega
      have high : m.val.testBit n = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt large m.isLt
      simp [Nat.testBit_shiftLeft, allMarks, large, small, l, high]
end RamseyCensus
