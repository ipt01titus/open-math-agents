import UniversalMeeting
namespace IndexReturns
open UniversalMeeting NinthStep EveryCell
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def stride := 2^85*3^63

private theorem linear_meet (t s k l a b : Nat)
    (somePath : (pair t (stride*a) (family k)).isSome=true)
    (agree : pair t (stride*a) (family k)=pair s (stride*b) (family l))
    (j : Nat) : F t (family (k+a*j))=F s (family (l+b*j)) := by
  cases eq : pair t (stride*a) (family k) with
  | none => simp [eq] at somePath
  | some val =>
    obtain ⟨m,n⟩ := val
    have one := sound _ _ _ _ _ j eq
    have two := sound _ _ _ _ _ j (agree.symm.trans eq)
    have form (k a : Nat) : family (k+a*j)=(stride*a)*j+family k := by
      change 50815+stride*(k+a*j)=stride*a*j+(50815+stride*k); grind only
    rw [form,form,one,two]

/-- First type of within-family collision at the global first clock. -/
theorem first_branch (j : Nat) :
    let k := 480940+1048576*j
    let l := 360705+786432*j
    4*l=3*k ∧ l<k ∧ F 161 (family k)=F 158 (family l) := by
  exact ⟨by omega,by omega,linear_meet _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) j⟩

/-- Second type. The smaller index uses the longer clock. -/
theorem second_branch (j : Nat) :
    let k := 1134093+1572864*j
    let l := 756062+1048576*j
    3*l=2*k ∧ l<k ∧ F 159 (family k)=F 161 (family l) := by
  exact ⟨by omega,by omega,linear_meet _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) j⟩

private theorem base_avoids (s : Nat) : F s (family 0)≠80 := by
  by_cases small : s<277
  · have table : ∀ i : Fin 277, F i.val (family 0)≠80 := by decide +kernel
    exact table ⟨s,small⟩
  · have cycle (j : Nat) : F j 1=1 ∨ F j 1=4 ∨ F j 1=2 := by
      induction j with
      | zero => simp [F]
      | succ j ih => rw [F]; rcases ih with h|h|h <;> rw [h] <;> decide
    rw [show s=277+(s-277) by omega,compose,seed_finishes]
    have h := cycle (s-277); omega

/-- The first positive index has earliest target time 1379 even when the
index-zero orbit is given arbitrarily many ordinary steps. -/
theorem first_index :
    F 1379 (family 1)=40 ∧ F 269 (family 0)=40 ∧ F 1387 (family 1)=1 ∧
    ∀ t, t<1379 → ∀ s, F t (family 1)≠F s (family 0) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro t ht s hit
  apply base_avoids (s+(1378-t))
  rw [compose,←hit,←compose,show t+(1378-t)=1378 by omega]
  decide +kernel

/-- An inhomogeneous contraction also applies to indices coprime to 6. -/
theorem shifted_branch (j : Nat) :
    let k := 1+2^831*j
    let l := 2^85*3^364*j
    10^50*l<k ∧ F 1379 (family k)=F 269 (family l) := by
  have sm := Nat.mul_le_mul_right j (by decide +kernel : 10^50*(2^85*3^364)≤2^831)
  refine ⟨?_,?_⟩
  · change 10^50*(2^85*3^364*j)<1+2^831*j
    rw [←Nat.mul_assoc]; omega
  · simpa only [Nat.zero_add] using linear_meet 1379 269 1 0 (2^831) (2^85*3^364)
      (by decide +kernel) (by decide +kernel) j

theorem finish
    (rest : ∀ k, 0<k →
      (∀ j, k≠480940+1048576*j) → (∀ j, k≠1134093+1572864*j) →
      (∀ j, k≠1+2^831*j) → IndexDrops k) :
    ∀ n, 0<n → ∃ t, F t n=1 := by
  apply characterization.mpr
  intro k kp
  by_cases one : ∃ j, k=480940+1048576*j
  · obtain ⟨j,rfl⟩ := one
    exact ⟨_,161,158,(first_branch j).2⟩
  by_cases two : ∃ j, k=1134093+1572864*j
  · obtain ⟨j,rfl⟩ := two
    exact ⟨_,159,161,(second_branch j).2⟩
  by_cases three : ∃ j, k=1+2^831*j
  · obtain ⟨j,rfl⟩ := three
    obtain ⟨lt,meet⟩ := shifted_branch j
    have small : 2^85*3^364*j ≤ 10^50*(2^85*3^364*j) := Nat.le_mul_of_pos_left _ (by decide)
    exact ⟨_,1379,269,Nat.lt_of_le_of_lt small lt,meet⟩
  exact rest k kp (fun j h=>one ⟨j,h⟩) (fun j h=>two ⟨j,h⟩) (fun j h=>three ⟨j,h⟩)

#print axioms first_index
#print axioms shifted_branch
#print axioms finish
end IndexReturns
