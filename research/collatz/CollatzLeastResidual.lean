import CollatzClimbSieve

/-! Exact two-step decision and the residual strong-induction problem. -/
namespace CollatzLeastClimb
open CollatzClockObstruction CollatzRefinement CollatzTargets

private theorem climb_count (k : ℕ) (w : ℤ) : odds k (2^k*w-1)=k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    have odd : (2^(k+1)*w-1)%2≠0 := by
      rw [pow_succ,show (2:ℤ)^k*2*w=2*(2^k*w) by ring]; omega
    have eq : step (2^(k+1)*w-1)=2^k*(3*w)-1 := by
      unfold step; rw [if_neg odd]
      have h : 3*(2^(k+1)*w-1)+1=2*(2^k*(3*w)-1) := by ring
      rw [h]; omega
    rw [odds,if_neg odd,eq,ih]

private theorem two_even (u : ℤ) :
    orbit 2 (4*u)=u ∧ odds 2 (4*u)=0 := by
  have e (z : ℤ) : step (2*z)=z := by simp [step]
  rw [show 4*u=2*(2*u) by ring]
  simp [orbit,odds,e]

private theorem even_odd (u : ℤ) :
    orbit 2 (4*u+2)=3*u+2 ∧ odds 2 (4*u+2)=1 := by
  have e : step (4*u+2)=2*u+1 := by simp [step]; omega
  have o : step (2*u+1)=3*u+2 := by simp [step]; omega
  simp [orbit,odds,e,o]; omega

/-- At the second shortcut after the summit, the mod-four rule is
necessary and sufficient when any number of steps and any smaller source
are allowed but its odd-step count cannot exceed the input's count. -/
theorem first_two_decision (k m : ℕ) (hk : 0<k) (hm : m%2=1) :
    (∃ x t : ℕ, 0<x ∧ x<start (k+1) m ∧
      orbit t (x:ℤ)=orbit (k+1+2) (seed (k+1) m) ∧
      odds t x≤odds (k+1+2) (seed (k+1) m)) ↔ (3^(k+1)*m)%4=1 := by
  have mp : 0<m := by omega
  let V := 3^k*m
  have odd : V%2=1 := by
    have H := (show (3:ℕ)≡1 [MOD 2] by decide).pow k
    change (3^k*m)%2=1
    rw [Nat.mul_mod,hm]; simpa [Nat.ModEq] using H
  have expr : 3^(k+1)*m=3*V := by dsimp [V]; ring
  have high : orbit (k+1+2) (seed (k+1) m)=orbit 2 (3*(V:ℤ)-1) := by
    dsimp [seed]; rw [orbit_add,odd_run]; dsimp [V]; ring_nf
  have count : odds (k+1+2) (seed (k+1) m)=k+1+odds 2 (3*(V:ℤ)-1) := by
    dsimp [seed]; rw [odds_add,climb_count,odd_run]; dsimp [V]; ring_nf
  rw [expr,high,count]
  by_cases hv : V%4=3
  · have eq : (3*V)%4=1 := by omega
    refine ⟨fun _ => eq,fun _ => ?_⟩
    let d := V/4
    have di : (V:ℤ)=4*(d:ℤ)+3 := by exact_mod_cast (show V=4*d+3 by dsimp [d]; omega)
    have hhigh : 3*(V:ℤ)-1=4*(3*(d:ℤ)+2) := by rw [di]; ring
    have hlow : (3:ℤ)^k*(m:ℤ)-1=4*(d:ℤ)+2 := by
      have eq : (V:ℤ)=(3:ℤ)^k*(m:ℤ) := by exact_mod_cast (show V=3^k*m by rfl)
      rw [←eq,di]; ring
    have pos : 0<start k m := by
      have hh := Nat.mul_le_mul_left ((2:ℕ)^k) (show 1≤m by omega)
      have hp := one_lt_pow₀ (by decide : (1:ℕ)<2) (show k≠0 by omega)
      dsimp [start]; omega
    refine ⟨start k m,k+2,pos,strict_seed (by decide : 0<1) mp,?_,?_⟩
    · rw [start_cast mp]; dsimp [seed]
      rw [orbit_add,odd_run,hlow,hhigh,(even_odd _).1,(two_even _).1]
    · rw [start_cast mp]; dsimp [seed]
      rw [odds_add,climb_count,odd_run,hlow,hhigh,(even_odd _).2,(two_even _).2]
  · have h1 : V%4=1 := by omega
    have hn : (3*V)%4≠1 := by omega
    refine ⟨?_,fun h => False.elim (hn h)⟩
    rintro ⟨x,t,_,hx,hit,ct⟩
    let d := V/4
    have di : (V:ℤ)=4*(d:ℤ)+1 := by exact_mod_cast (show V=4*d+1 by dsimp [d]; omega)
    have eq : 3*(V:ℤ)-1=4*(3*(d:ℤ))+2 := by rw [di]; ring
    rw [eq,(even_odd _).1] at hit
    rw [eq,(even_odd _).2] at ct
    have hw : 3^(k+1)*m+1=2^(1+1)*(3*d+1) := by rw [expr]; dsimp [d]; omega
    have nn : start (k+1) m+1=2^(k+1)*m := by
      have h : 0<(2:ℕ)^(k+1)*m := by positivity
      dsimp [start]; omega
    have hh := one_even_surplus (k+1) 1 m (3*d+1) _ x t (by omega) hx nn hw (by
      push_cast; convert hit using 1; ring)
    omega

/-- If all the remaining cofactor cases converge then the original
ordinary positive-integer Collatz conjecture follows by strong induction. -/
theorem iff_remaining :
    (∀ n : ℕ, 0<n → Good n) ↔
    (∀ k m : ℕ, 2≤k → k≤3 → m%2=1 → (3^k*m)%4≠1 → Good (start k m)) ∧
    (∀ u m : ℕ, 0<u → m%2=1 →
      (∀ c∈rows, ¬((c.base:ℤ)≡3^u*(m:ℤ) [ZMOD 2^c.bits])) → Good (start (u+3) m)) := by
  have pos (k m : ℕ) (hk : 0<k) (hm : m%2=1) : 0<start k m := by
    have hh := Nat.mul_le_mul_left ((2:ℕ)^k) (show 1≤m by omega)
    have hp := one_lt_pow₀ (by decide : (1:ℕ)<2) (show k≠0 by omega)
    dsimp [start]; omega
  constructor
  · intro all
    exact ⟨fun k m hk _ hm _ => all _ (pos k m (by omega) hm),
      fun u m _ hm _ => all _ (pos (u+3) m (by omega) hm)⟩
  rintro ⟨low,high⟩ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_contra fail
    have least : IsLeastFailure n := ⟨hn,fail,fun x xp lt => ih x lt xp⟩
    by_cases one : n=1
    · exact fail ⟨0,by simpa using one⟩
    by_cases ev : Even n
    · have he := Nat.even_iff.mp ev
      obtain ⟨t,hit⟩ := ih (n/2) (by omega) (by omega)
      exact fail ⟨t+1,by simpa [Function.iterate_succ_apply,ordinary,ev] using hit⟩
    obtain ⟨k,m,hm,hnm⟩ := Nat.exists_eq_two_pow_mul_odd (show n+1≠0 by omega)
    have odd : m%2=1 := Nat.odd_iff.mp hm
    have en : n=start k m := by dsimp [start]; omega
    cases k with
    | zero => simp at hnm; have := Nat.even_iff.not.mp ev; omega
    | succ k =>
      by_cases zk : k=0
      · subst k
        have h1 : n%4=1 := by norm_num at hnm; omega
        have eq : ordinary^[3] n=(3*n+1)/4 := by
          have ev' : Even (3*n+1) := Nat.even_iff.mpr (by omega)
          have ev'' : Even ((3*n+1)/2) := Nat.even_iff.mpr (by omega)
          change ordinary (ordinary (ordinary n))=_
          simp only [ordinary,if_neg ev,if_pos ev',if_pos ev'']; omega
        obtain ⟨t,hit⟩ := ih ((3*n+1)/4) (by omega) (by omega)
        exact fail ⟨t+3,by rw [Function.iterate_add_apply,eq,hit]⟩
      by_cases sm : k+1≤3
      · by_cases cl : (3^(k+1)*m)%4=1
        · obtain ⟨x,t,xp,xn,hit,_⟩ := (first_two_decision k m (by omega) odd).mpr cl
          apply (smaller_meeting xp xn (i:=k+1+2) (j:=t) ?_) (en ▸ least)
          rw [start_cast (show 0<m by omega)]; exact hit.symm
        · exact fail (en ▸ low _ _ (by omega) sm odd cl)
      · let u := k+1-3
        have ku : k+1=u+3 := by dsimp [u]; omega
        rw [ku] at en
        by_cases exclude : ∃ c∈rows, (c.base:ℤ)≡3^u*(m:ℤ) [ZMOD 2^c.bits]
        · obtain ⟨c,hc,hit⟩ := exclude
          exact sieve_excludes u m (by dsimp [u]; omega) (by omega) hc hit (en ▸ least)
        · exact fail (en ▸ high u m (by dsimp [u]; omega) odd (by intro c hc h; exact exclude ⟨c,hc,h⟩))

end CollatzLeastClimb
#print axioms CollatzLeastClimb.iff_remaining
#print axioms CollatzLeastClimb.first_two_decision
