import Mathlib
/-! A least-cost sequence of column restrictions on a finite-state monitor.
Transitions act on a reachable-set state; pinning a column costs one. -/
namespace ScanMaskMin
variable {S : Type*}
abbrev Step (S : Type*) := S → Bool → S

def run (q : S) (fs : List (Step S)) (bs : List Bool) : S :=
  match fs,bs with
  | f::gs,b::cs => run (f q b) gs cs
  | _,_ => q

def cost (fee : S → ℕ) (q : S) : List (Step S) → ℕ
  | [] => fee q
  | f::fs => min (cost fee (f q false) fs) (1 + cost fee (f q true) fs)

theorem lower (fee : S → ℕ) (q : S) (fs : List (Step S)) (bs : List Bool)
    (len : fs.length = bs.length) : cost fee q fs ≤ bs.count true + fee (run q fs bs) := by
  induction fs generalizing q bs with
  | nil => cases bs <;> simp_all [cost,run]
  | cons f fs ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have h := ih (f q b) bs (by simpa using len)
      cases b <;> simp [cost,run] at * <;> omega

theorem attained (fee : S → ℕ) (q : S) (fs : List (Step S)) :
    ∃ bs, bs.length = fs.length ∧ cost fee q fs = bs.count true + fee (run q fs bs) := by
  induction fs generalizing q with
  | nil => exact ⟨[],rfl,by simp [cost,run]⟩
  | cons f fs ih =>
    by_cases h : cost fee (f q false) fs ≤ 1 + cost fee (f q true) fs
    · obtain ⟨bs,len,eqn⟩ := ih (f q false)
      exact ⟨false::bs,by simp [len], by rw [cost,min_eq_left h]; simpa [run] using eqn⟩
    · obtain ⟨bs,len,eqn⟩ := ih (f q true)
      refine ⟨true::bs,by simp [len],?_⟩
      rw [cost,min_eq_right (by omega : 1 + cost fee (f q true) fs ≤ cost fee (f q false) fs)]
      simp [run,eqn]; omega

#print axioms lower
#print axioms attained
end ScanMaskMin
