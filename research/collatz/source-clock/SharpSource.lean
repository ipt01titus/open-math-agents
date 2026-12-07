import FirstIndexObstruction

namespace SharpSource
open NinthStep UniversalMeeting FirstIndexObstruction
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The only possible first entrance from outside {1,2,4,8} is 16 -> 8. -/
theorem before_one (n m : Nat) (h : F m n=1) :
    n=1 ∨ n=2 ∨ n=4 ∨ n=8 ∨ ∃ t, F t n=16 := by
  induction m generalizing n with
  | zero => exact Or.inl h
  | succ m ih =>
    rw [show m+1=1+m by omega,compose] at h
    rcases ih (T n) h with e|e|e|e|⟨t,hit⟩
    all_goals try
      unfold T at e
      by_cases p : n%2=0
      · rw [if_pos p] at e
        by_cases s : n=16
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,s⟩)))
        · omega
      · rw [if_neg p] at e; omega
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1+t,by rw [compose]; exact hit⟩)))

def CappedSource (cap budget k : Nat) : Prop :=
  ∃ l t s, l<k ∧ s≤cap ∧ oddSteps s (family l)≤budget ∧ F t (family k)=F s (family l)

theorem seed : F 273 (family 0)=16 ∧ oddSteps 273 (family 0)=101 := by decide +kernel

/-- No bound is placed on the orbit whose index is undergoing induction. -/
theorem characterization :
    (∀ n, 0<n → ∃ t, F t n=1) ↔ ∀ k, 0<k → CappedSource 273 101 k := by
  constructor
  · intro all k kp
    obtain ⟨m,h⟩ := all (family k) (by unfold family; omega)
    have reach : ∃ t, F t (family k)=16 := by
      rcases before_one _ _ h with e|e|e|e|yes
      all_goals first | exact yes | unfold family at e; omega
    obtain ⟨t,hit⟩ := reach
    exact ⟨0,t,273,kp,Nat.le_refl _,by rw [seed.2]; exact Nat.le_refl _,hit.trans seed.1.symm⟩
  · intro down
    apply UniversalMeeting.characterization.mpr
    intro k kp
    obtain ⟨l,t,s,lk,_,_,hit⟩ := down k kp
    exact ⟨l,t,s,lk,hit⟩

-- Last clock before odd departure 101, on each of the smaller arms.
private def cut (l : Nat) := [272,280,273,297,277,276,270,276,278,299,291,310,
  268,286,268,280,262,288,261,274,270,296,286,277,284,273,266,275,264,281,
  281,281,285,275,273][l]?.getD 0

private def absent (v : Nat) : Bool :=
  omits v 1255 (family 35) && decide (v≠1 ∧ v≠2 ∧ v≠4)

private theorem abs_sound {v : Nat} (h : absent v=true) (t : Nat) : F t (family 35)≠v := by
  unfold absent at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact omits_forever v 1255 (family 35) h.1 (by decide +kernel) h.2.1 h.2.2.1 h.2.2.2 t

private theorem ledger (l : Fin 35) :
    absent (F 272 (family l.val))=true ∧
    absent (F (cut l.val) (family l.val))=true ∧
    oddSteps (cut l.val+1) (family l.val)=101 := by
  revert l; decide +kernel

/-- Both lower bounds are unconditional and hold with arbitrary target time. -/
theorem lower (l t s : Nat) (lk : l<35) (hit : F t (family 35)=F s (family l)) :
    273≤s ∧ 101≤oddSteps s (family l) := by
  obtain ⟨a,b,c⟩ := ledger ⟨l,lk⟩
  have exclude (r : Nat) (abs : absent (F r (family l))=true) : r<s := by
    by_cases yes : r<s
    · exact yes
    · apply False.elim (abs_sound abs (t+(r-s)) ?_)
      rw [compose,hit,←compose,show s+(r-s)=r by omega]
  have lo := exclude 272 a
  have oc := exclude (cut l) b
  refine ⟨lo,?_⟩
  rw [show s=(cut l+1)+(s-(cut l+1)) by omega,count_add,c]
  omega

theorem attained : F 1251 (family 35)=F 273 (family 0) ∧ F 273 (family 0)=16 ∧
    oddSteps 273 (family 0)=101 := by decide +kernel

-- For every smaller positive index the seed is already met at its value 5.
private def visitFive (i : Nat) := [1382,1489,1350,1353,1524,1550,1372,1354,
  1349,1388,1321,1551,1820,1373,1523,1554,1288,1549,1438,1526,1203,1322,
  1720,1384,1454,1821,1547,1498,1449,1524,1568,1387,1320,1700][i]?.getD 0

theorem earlier (k : Nat) (pos : 0<k) (small : k<35) : CappedSource 272 100 k := by
  have tab : ∀ i : Fin 34, F (visitFive i.val) (family (i.val+1))=5 := by decide +kernel
  have hit := tab ⟨k-1,by omega⟩
  simp only [show k-1+1=k by omega] at hit
  refine ⟨0,visitFive (k-1),272,pos,by decide,by decide +kernel,?_⟩
  exact hit.trans (by decide +kernel : 5=F 272 (family 0))

#print axioms characterization
#print axioms lower
#print axioms earlier
end SharpSource
