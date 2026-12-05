import CollatzSwitchCore
namespace CollatzGuardedSwitch
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Least positive ancestor of 2d that uses at most two odd operations. -/
def minTwo (d : Int) : Int :=
  if d%9=8 then (4*d-5)/9 else
  if d%9=4 then (8*d-5)/9 else
  if d%3=2 then (2*d-1)/3 else
  if d%3=1 then (4*d-1)/3 else 2*d

theorem upper_slope (t : Nat) (x : Int) (pos : 0<x) :
    (2:Int)^(E t x)*F t x ≤ (4:Int)^(P t x)*x := by
  induction t generalizing x with
  | zero => simp [F,P,E]
  | succ t ih =>
    have a := ih (step x) (pos_step _ pos)
    by_cases h : x%2=0
    · simp [P,E,F,h,Int.pow_succ]
      have eq : 2*step x=x := by simp [step,h]; omega
      calc
        _ = 2*((2:Int)^(E t (step x))*F t (step x)) := by grind only
        _ ≤ 2*((4:Int)^(P t (step x))*step x) := Int.mul_le_mul_of_nonneg_left a (by decide)
        _ = (4:Int)^(P t (step x))*(2*step x) := by grind only
        _ = _ := by rw [eq]
    · simp [P,E,F,h,Int.pow_succ]
      have st : step x ≤ 4*x := by simp [step,h]; omega
      calc
        _ ≤ _ := a
        _ ≤ (4:Int)^(P t (step x))*(4*x) := Int.mul_le_mul_of_nonneg_left st (Int.pow_nonneg (by decide))
        _ = _ := by grind only

theorem clock_two (t : Nat) (x : Int) (pos : 0<x) (grow : x<F t x) (p : P t x ≤ 2) : t≤5 := by
  have high := upper_slope t x pos
  have pa : (4:Int)^(P t x)≤16 := by
    have cs : P t x=0 ∨ P t x=1 ∨ P t x=2 := by omega
    rcases cs with a|a|a <;> rw [a] <;> decide
  have lim := Int.mul_le_mul_of_nonneg_right pa (Int.le_of_lt pos)
  have ecap : E t x<4 := by
    apply Classical.byContradiction
    intro hn
    have exp : E t x=4+(E t x-4) := by omega
    have v : 1≤(2:Int)^(E t x-4) := Int.pow_pos (by decide)
    have eb : 16≤(2:Int)^(E t x) := by
      conv => rhs; rw [exp,Int.pow_add]
      change 16≤16*((2:Int)^(E t x-4)); omega
    have bad := Int.mul_le_mul_of_nonneg_right eb (by omega : 0≤F t x)
    omega
  have := halving_count t x
  omega

theorem minTwo_self (d : Int) (hd : 0<d) : 0<minTwo d ∧ minTwo d≤2*d := by
  unfold minTwo
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- A fixed short word supplies each row. -/
theorem minTwo_attains (d : Int) (_hd : 0<d) :
    ∃ t, F t (minTwo d)=2*d ∧ P t (minTwo d)≤2 := by
  unfold minTwo
  split
  · refine ⟨3,?_⟩
    simp only [F,P,step]
    grind
  · split
    · refine ⟨4,?_⟩
      simp only [F,P,step]
      grind
    · split
      · refine ⟨1,?_⟩
        simp only [F,P,step]
        grind
      · split
        · refine ⟨2,?_⟩
          simp only [F,P,step]
          grind
        · exact ⟨0,rfl,by simp [P]⟩

private theorem fixed_clock (d x : Int) (hd : 0<d) (hx : 0<x) (t : Nat) (ht : t≤5)
    (out : F t x=2*d) (cap : P t x≤2) : minTwo d≤x := by
  have casesT : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases casesT with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [F,P,step] at out cap <;> unfold minTwo <;> grind

theorem minTwo_lower (d x : Int) (hd : 0<d) (hx : 0<x) (t : Nat)
    (out : F t x=2*d) (cap : P t x≤2) : minTwo d≤x := by
  by_cases growing : x<2*d
  · exact fixed_clock d x hd hx t (clock_two t x hx (by omega) cap) out cap
  · have := minTwo_self d hd; omega

#print axioms minTwo_lower
#print axioms minTwo_attains
end CollatzGuardedSwitch
