import KoATMachineBridge

/-! Exact lengths of prefixes in the counter model from PR 226955, head
7fb0817abe1734785cd9e09322aaa9a7afb8f140. The imported definitions are the
unmodified research/KoATMachineBridge.lean of that commit. -/
namespace KoATAudit
open KoAT

theorem reduceRun (n k : ℕ) (s : ℤ) (hs : 0 ≤ s) :
    Run (2*k) (.reduce n 0 k s 0 0 0) (.reduce n 0 0 s 0 0 0) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    have go : Step (.reduce n 0 (k+1 : ℕ) s 0 0 0) (.merge n 0 (k+1 : ℕ) s 0 0 0) := by
      apply Step.reduce_to_merge <;> omega
    have back : Step (.merge n 0 (k+1 : ℕ) s 0 0 0) (.reduce n 0 k s 0 0 0) := by
      convert (@Step.merge_to_reduce n 0 ((k+1 : ℕ) : ℤ) s 0 0 0 rfl) using 1
      simp
    simpa [Nat.mul_add] using Run.cons go (Run.cons back ih)

theorem boundRun (n k : ℕ) (s : ℤ) (hs : 0 ≤ s) :
    ∃ v, Run (k+1+2*n) (.bound n 0 k s 0 0 0) v := by
  induction k generalizing s with
  | zero =>
    have hr := Run.cons (@Step.bound_to_reduce n 0 0 s 0 0 0 rfl) (reduceRun n n s hs)
    exact ⟨_, by simpa [Nat.add_comm] using hr⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih (3*s) (by linarith)
    have go : Step (.bound n 0 (k+1 : ℕ) s 0 0 0) (.bound n 0 k (3*s) 0 0 0) := by
      convert (@Step.bound_loop n 0 ((k+1 : ℕ) : ℤ) s 0 0 0 (by omega)) using 1
      simp
    have hr := Run.cons go hv
    exact ⟨v, (by omega : (k + 1 + 1 + 2*n) = (k + 1 + 2*n + 1)) ▸ hr⟩

theorem fullRun (n : ℕ) :
    ∃ v, Run (3*n+2) (.start n 0 0 0 0 0 0) v := by
  obtain ⟨v,hv⟩ := boundRun n n 1 (by decide)
  have go := @Step.start_to_bound n 0 0 0 0 0 0 (by positivity) (by decide)
  have hr := Run.cons go hv
  exact ⟨v, (by omega : 3*n+2 = n+1+2*n+1) ▸ hr⟩

theorem prefixRun {total : ℕ} {u v : State} (hr : Run total u v)
    (l : ℕ) (le : l ≤ total) : ∃ w, Run l u w := by
  induction hr generalizing l with
  | nil u =>
    obtain rfl : l = 0 := by omega
    exact ⟨_, .nil _⟩
  | cons step _ ih =>
    cases l with
    | zero => exact ⟨_, .nil _⟩
    | succ l =>
      obtain ⟨w, hw⟩ := ih l (by omega)
      exact ⟨w, .cons step hw⟩

theorem lengthsIff (n l : ℕ) :
    (∃ v, Run l (.start n 0 0 0 0 0 0) v) ↔ l ≤ 3*n+2 := by
  constructor
  · rintro ⟨v,h⟩
    exact_mod_cast linear_bound (n : ℤ) 0 0 0 0 0 0 l v (by positivity) h
  · intro h
    obtain ⟨_, full⟩ := fullRun n
    exact prefixRun full l h

/-- Instantiating t with the adapter's M.time captures its exact hRun premise. -/
theorem simulationPremiseIff (t : ℕ → ℕ) :
    (∀ n : ℕ, ∃ v, Run (t n) (.start n 0 0 0 0 0 0) v) ↔
      ∀ n : ℕ, t n ≤ 3*n+2 :=
  forall_congr' fun n => lengthsIff n (t n)

end KoATAudit
