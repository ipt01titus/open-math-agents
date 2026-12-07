import IndexWords

namespace FirstIndexObstruction
open NinthStep IndexWords UniversalMeeting

/-- Inspect a finite forward orbit without recomputing earlier iterates. -/
def omits (v : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | m+1,x => decide (x≠v) && omits v m (T x)

theorem omits_sound {v m x : Nat} (ok : omits v m x=true) (i : Nat) (h : i<m) : F i x≠v := by
  induction m generalizing x i with
  | zero => omega
  | succ m ih =>
    simp only [omits,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases i with
    | zero => exact ok.1
    | succ i =>
      rw [show i+1=1+i by omega,compose]; exact ih ok.2 _ (by omega)

def oddSteps : Nat → Nat → Nat
  | 0,_ => 0
  | t+1,x => x%2+oddSteps t (T x)

theorem count_add (a b x : Nat) :
    oddSteps (a+b) x=oddSteps a x+oddSteps b (F a x) := by
  induction a generalizing x with
  | zero => simp [oddSteps,F]
  | succ a ih =>
    rw [Nat.succ_add,oddSteps,oddSteps,ih]
    have eq : F (a+1) x=F a (T x) := by rw [show a+1=1+a by omega,compose]; rfl
    rw [eq]; omega

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem omits_forever (v endTime x : Nat) (test : omits v endTime x=true)
    (fin : F endTime x=1) (v1 : v≠1) (v2 : v≠2) (v4 : v≠4) (t : Nat) : F t x≠v := by
  by_cases early : t<endTime
  · exact omits_sound test _ early
  · have cycle (j : Nat) : F j 1=1 ∨ F j 1=2 ∨ F j 1=4 := by
      induction j with
      | zero => simp [F]
      | succ j ih => rw [F]; rcases ih with h|h|h <;> rw [h] <;> decide
    rw [show t=endTime+(t-endTime) by omega,compose,fin]
    have h := cycle (t-endTime); omega

/-- The separate minima on the two anchor arms, with unrestricted time
on the opposite arm. They are attained simultaneously at 40. -/
theorem exact_cost :
    F 1241 (anchor 1)=40 ∧ F 131 (anchor 0)=40 ∧
    oddSteps 131 (anchor 0)=47 ∧ oddSteps 1241 (anchor 1)=411 ∧
    ∀ t s, F t (anchor 1)=F s (anchor 0) → 1241≤t ∧ 131≤s ∧
      411≤oddSteps t (anchor 1) ∧ 47≤oddSteps s (anchor 0) := by
  have no13 := omits_forever 13 1249 (anchor 1) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide)
  have no80 := omits_forever 80 139 (anchor 0) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide)
  have c0 : oddSteps 131 (anchor 0)=47 := by decide +kernel
  have c1 : oddSteps 1241 (anchor 1)=411 := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,c0,c1,?_⟩
  intro t s hit
  have ct : 1241≤t := by
    by_cases good : 1241≤t
    · exact good
    · apply False.elim (no80 (s+(1240-t)) ?_)
      rw [compose,←hit,←compose,show t+(1240-t)=1240 by omega]; decide +kernel
  have cs : 131≤s := by
    by_cases good : 131≤s
    · exact good
    · apply False.elim (no13 (t+(130-s)) ?_)
      rw [compose,hit,←compose,show s+(130-s)=130 by omega]; decide +kernel
  refine ⟨ct,cs,?_,?_⟩
  · rw [show t=1241+(t-1241) by omega,count_add,c1]; omega
  · rw [show s=131+(s-131) by omega,count_add,c0]; omega

/-- The power-of-two normalization alone can miss every smaller partner
forever on an index which actually converges. -/
theorem no_halving_witness (t e l : Nat) (small : l<1) :
    anchor l≠2^e*walk t (anchor 1) := by
  have zero : l=0 := by omega
  rw [zero]
  intro h
  have hit := halves e (walk t (anchor 1))
  rw [←h,←ordinary] at hit
  have costs := exact_cost.2.2.2.2 _ _ hit.symm
  have ep : 0<e := by omega
  have de : e=(e-1)+1 := by omega
  have ev : anchor 0%2=0 := by
    rw [h,de,Nat.pow_succ,show 2^(e-1)*2*walk t (anchor 1)=2*(2^(e-1)*walk t (anchor 1)) by ac_rfl]
    simp
  have odd : anchor 0%2=1 := by decide
  omega

#print axioms exact_cost
#print axioms no_halving_witness
end FirstIndexObstruction
