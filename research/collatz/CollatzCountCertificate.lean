import CollatzCountCrossing
namespace CollatzGuardedSwitch.CountCrossing
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Boolean finite replay up to the first prediction. -/
def replay : Nat → Int → Int → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | k+1, n, y, v, u =>
    let w := weights y
    if w.1*v<w.2*u then decide (((w.1:Int)*y)<(w.2:Int)*n)
    else if y%2=0 then replay k n (step y) v (2*u)
    else replay k n (step y) (3*v) u

/-- Semantic invariant of a replay with exact current powers. -/
private theorem sound_at (fuel : Nat) (n : Int) (np : 0<n) (start : Nat)
    (ok : replay fuel n (F start n) (3^(P start n)) (2^(E start n))=true) :
    ∃ j, start≤j ∧ crossing n j ∧ smaller n (F j n) ∧
      ∀ i, start≤i → i<j → ¬crossing n i := by
  induction fuel generalizing start with
  | zero => simp [replay] at ok
  | succ k ih =>
    let y := F start n
    have pos (j : Nat) (x : Int) (hx : 0<x) : 0<F j x := by
      induction j generalizing x with
      | zero => exact hx
      | succ j ih => exact ih _ (pos_step _ hx)
    by_cases c : crossing n start
    · refine ⟨start,Nat.le_refl _,c,?_,by omega⟩
      apply (smaller_iff _ _ (pos start n np)).mpr
      unfold crossing at c
      simpa [replay,c] using ok
    · have hF : F (start+1) n=step y := by rw [time_add]; rfl
      have hP := odds_add start 1 n
      change P (start+1) n=P start n+P 1 y at hP
      have hE := halving_count start n
      have next := halving_count (start+1) n
      have later : replay k n (F (start+1) n) (3^(P (start+1) n)) (2^(E (start+1) n))=true := by
        unfold crossing at c
        simp only [replay,if_neg c] at ok
        rw [hF]
        by_cases even : y%2=0
        · have p : P (start+1) n=P start n := by simpa [P,even] using hP
          have e : E (start+1) n=E start n+1 := by omega
          rw [p,e,Nat.pow_succ,Nat.mul_comm _ 2]
          change (if y%2=0 then _ else _)=true at ok
          rwa [if_pos even] at ok
        · have p : P (start+1) n=P start n+1 := by simpa [P,even] using hP
          have e : E (start+1) n=E start n := by omega
          rw [p,e,Nat.pow_succ,Nat.mul_comm _ 3]
          change (if y%2=0 then _ else _)=true at ok
          rwa [if_neg even] at ok
      obtain ⟨j,lb,yes,s,early⟩ := ih (start+1) later
      exact ⟨j,by omega,yes,s,fun i hi hj => by
        by_cases eq : i=start
        · rwa [eq]
        · exact early i (by omega) hj⟩

def replayInitial (n : Nat) : Bool := replay 256 (n:Int) (n:Int) 1 1

theorem small_first (n : Nat) (np : 0<n) (ok : replayInitial n=true) (t : Nat)
    (ct : crossing n t) (first : ∀ i<t, ¬crossing n i) : smaller n (F t n) := by
  obtain ⟨j,_,jc,w,ear⟩ := sound_at 256 n (by omega) 0 (by exact ok)
  by_cases eq : t=j
  · rwa [eq]
  by_cases lt : t<j
  · exact False.elim (ear t (by omega) lt ct)
  · exact False.elim (first j (by omega) jc)

def chunk (f : Nat → Bool) : Nat → Nat → Bool
  | 0, a => f a
  | d+1, a => chunk f d a && chunk f d (a+2^d)

theorem chunk_sound (f : Nat → Bool) (d a : Nat) (h : chunk f d a=true)
    (n : Nat) (lo : a≤n) (hi : n<a+2^d) : f n=true := by
  induction d generalizing a with
  | zero =>
    have eq : n=a := by simp at hi; omega
    simpa [chunk,eq] using h
  | succ d ih =>
    simp only [chunk,Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hi
    by_cases b : n<a+2^d
    · exact ih a h.1 lo b
    · exact ih (a+2^d) h.2 (by omega) (by omega)

theorem conditional_first (n : Nat) (np : 0<n) (t : Nat) (large : threshold (P t n)≤n)
    (ct : crossing n t) (first : ∀ i<t, ¬crossing n i) : smaller n (F t n) := by
  have floor (i : Nat) (lt : i<t) : (n:Int)≤F i n := by
    apply Classical.byContradiction
    intro low
    have yes := witness_implies_count n (by omega : 0<(n:Int)) i (Or.inl (by omega))
    exact first i lt (Int.ofNat_lt.mp yes)
  exact (certified_crossing n np t floor large).mp ct

#print axioms small_first
end CollatzGuardedSwitch.CountCrossing
