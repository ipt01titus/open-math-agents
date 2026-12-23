import Std
namespace DT

theorem dtTail (n q w a : Nat) (h : w ≤ n+q) (g : a ≤ w) : a ≤ n+q := by omega
theorem dtIncidence (u k v : Nat) (h : k*u ≤ v) (g : 0 < k) : u ≤ v :=
  Nat.le_trans (Nat.le_mul_of_pos_left u g) h

-- Grammar for a gap. Each one with a zero immediately to its
-- right can be paired with that zero in every suffix containing the one.
inductive Gap : List Bool → Nat → Prop
 | nil : Gap [] 0
 | zero {w r} : Gap w r → Gap (false :: w) r
 | paired {w r} : Gap w r → Gap (true :: false :: w) r
 | rise {w r} : Gap w r → Gap (true :: w) (r+1)

-- Signed score for any suffix. The empty suffix contributes zero.
def score (a b : Nat) : List Bool → Int
 | [] => 0
 | true :: w => (a : Int) + score a b w
 | false :: w => score a b w - (b : Int)

theorem suffixBound {w : List Bool} {r : Nat} (g : Gap w r)
    (a b : Nat) (h : a ≤ b) (i : Nat) :
    score a b (w.drop i) ≤ (r : Int) * a := by
  induction g generalizing i with
  | nil => simp [score]
  | zero _ ih =>
    cases i with
    | zero =>
      have u := ih 0
      simp only [List.drop_zero, score] at *
      omega
    | succ i => exact ih i
  | paired _ ih =>
    cases i with
    | zero =>
      have u := ih 0
      simp only [List.drop_zero, score] at *
      omega
    | succ i =>
      cases i with
      | zero =>
        have u := ih 0
        simp only [List.drop_succ_cons, List.drop_zero, score] at *
        omega
      | succ i => exact ih i
  | rise _ ih =>
    simp only [Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul, Int.one_mul]
    cases i with
    | zero =>
      have u := ih 0
      simp only [List.drop_zero, score] at *
      omega
    | succ i =>
      have u := ih i
      simp only [List.drop_succ_cons]
      omega

theorem quarter (m R F L : Nat) (hm : 0 < m)
    (rises : 415*m ≤ 1000*R)
    (small : 1024*L ≤ m)
    (concentrated : 1024*F ≤ 257*m)
    (gap : 128000*R ≤ 128*1585*F + 128000*L + 1585*m) : False := by
  omega

set_option exponentiation.threshold 400 in
theorem constants : 415*10000 > 2618*1585 ∧ 3^200 < 2^317 := by decide
#print axioms suffixBound
#print axioms quarter
end DT

namespace DT
-- The first retained start bounds the earlier endpoint, and the sum of
-- the retained starts pays k times that same cutoff.
theorem cutBound (s lastEnd : Nat) (starts : List Nat)
    (sep : lastEnd < s) (h : ∀ u ∈ starts, s ≤ u) :
    lastEnd < s ∧ starts.length * s ≤ starts.sum := by
  refine ⟨sep, ?_⟩
  induction starts with
  | nil => simp
  | cons u us ih =>
    have hu := h u (by simp)
    have ht := ih (fun v hv => h v (by simp [hv]))
    simp only [List.length_cons, Nat.succ_mul, List.sum_cons]
    omega
#print axioms cutBound
end DT
