import CollatzLeastClimb

/-! The second odd run and the first opportunity for a smaller source
using no more odd shortcuts than the original prefix. -/
namespace CollatzLeastClimb
open CollatzClockObstruction CollatzRefinement CollatzTargets

private theorem next_nonneg {x : ℤ} (hx : 0≤x) : 0≤step x := by unfold step; split <;> omega

private theorem word_caps (t : ℕ) (x : ℤ) (hx : 0≤x) :
    let p := odds t x
    let y := orbit t x
    2^p*(y+1)≤3^p*(x+1) ∧ (p<t → 2^(p+1)*(y+1)≤3^p*(x+2)) ∧
    (p=t → 2^t*(y+1)=3^t*(x+1)) := by
  induction t generalizing x with
  | zero => simp [odds,orbit]
  | succ t ih =>
    obtain ⟨hl,he,ho⟩ := ih (step x) (next_nonneg hx)
    let p := odds t (step x)
    change 2^p*(orbit t (step x)+1)≤3^p*(step x+1) at hl
    by_cases h : x%2=0
    · have eq : 2*step x=x := by simp [step,h]; omega
      have hh := congrArg (fun z : ℤ => 3^p*z) eq
      simp only [odds,orbit,h,if_true,Nat.add_zero]
      change _ ∧ (p<t+1 → _) ∧ (p=t+1 → _)
      have hp : p≤t := by
        dsimp [p]; exact odds_count_le _ _
      refine ⟨?_,fun _ => ?_,fun h => by omega⟩
      · have := mul_le_mul_of_nonneg_left (show step x+1≤x+1 by omega) (show (0:ℤ)≤3^p by positivity)
        exact hl.trans this
      · change 2^(p+1)*_≤3^p*_; rw [pow_succ]; linarith only [hl,hh]
    · have eq : 2*(step x+1)=3*(x+1) := by simp [step,h]; omega
      have hh := congrArg (fun z : ℤ => 3^p*z) eq
      simp only [odds,orbit,h,if_false]
      change 2^(p+1)*_≤3^(p+1)*_ ∧ (p+1<t+1 → _) ∧ (p+1=t+1 → _)
      refine ⟨?_,fun hs => ?_,fun ha => ?_⟩
      · rw [pow_succ,pow_succ]; linarith only [hl,hh]
      · have H := he (show p<t by omega)
        change 2^(p+1)*(orbit t (step x)+1)≤3^p*(step x+2) at H
        change 2^(p+1+1)*(orbit t (step x)+1)≤3^(p+1)*(x+2)
        rw [pow_succ (2:ℤ) (p+1),pow_succ (3:ℤ)]
        linarith only [H,hh,show (0:ℤ)≤3^p by positivity]
      · have pt : p=t := by omega
        have H := ho pt
        have hh' := congrArg (fun z : ℤ => 3^t*z) eq
        rw [pow_succ,pow_succ]; linarith only [H,hh']

private theorem double_pow (k : ℕ) (hk : 2≤k) : 2*(2:ℤ)^k≤3^k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add,pow_add]; norm_num
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℤ)≤2) (by norm_num : (2:ℤ)≤3) s
  nlinarith only [hh,show (0:ℤ)≤3^s by positivity]

private theorem cashout (t P : ℕ) (x y : ℤ) (hx : 0≤x) (meet : orbit t x=y)
    (budget : odds t x≤P) (hasEven : odds t x<t) : 2^(P+1)*(y+1)≤3^P*(x+2) := by
  let p := odds t x
  have he := (word_caps t x hx).2.1 hasEven
  rw [meet] at he
  change 2^(p+1)*(y+1)≤3^p*(x+2) at he
  let d := P-p
  have pp : P=p+d := by dsimp [d,p]; omega
  have ec : 2^(P+1)=((2:ℤ)^(p+1))*2^d := by rw [←pow_add]; congr 1; omega
  have powcmp := pow_le_pow_left₀ (by norm_num : (0:ℤ)≤2) (by norm_num : (2:ℤ)≤3) d
  rw [ec,pp,pow_add (3:ℤ)]
  have H := mul_le_mul_of_nonneg_left he (show (0:ℤ)≤2^d by positivity)
  have H' := mul_le_mul_of_nonneg_right powcmp (show (0:ℤ)≤3^p*(x+2) by positivity)
  linarith only [H,H']

/-- The ceiling applies to all source words, including arbitrarily many
halvings. The target lies ell odd shortcuts beyond the first halving. -/
theorem one_even_surplus (k ell m w n x t : ℕ) (hk : 2≤k) (hx : x<n)
    (hn : n+1=2^k*m) (hw : 3^k*m+1=2^(ell+1)*w)
    (meet : orbit t x=3^ell*(w:ℤ)-1) : k+ell<odds t x := by
  by_contra! h
  have ni : (n:ℤ)+1=2^k*(m:ℤ) := by exact_mod_cast hn
  have wi : (3:ℤ)^k*(m:ℤ)+1=2^(ell+1)*(w:ℤ) := by exact_mod_cast hw
  have xi : (x:ℤ)<n := by exact_mod_cast hx
  by_cases ev : odds t x<t
  · have H := cashout t (k+ell) x _ (Nat.cast_nonneg _) meet h ev
    have B : (x:ℤ)+2≤(n:ℤ)+1 := by omega
    have H' := mul_le_mul_of_nonneg_left B (show (0:ℤ)≤3^(k+ell) by positivity)
    rw [ni,pow_add] at H'
    rw [show k+ell+1=k+(ell+1) by omega,pow_add,pow_add (3:ℤ)] at H
    have factor := congrArg (fun z : ℤ => 2^k*3^ell*z) wi
    have pos : (0:ℤ)<2^k*3^ell := by positivity
    linarith only [H,H',factor,pos]
  · have H := (word_caps t (x:ℤ) (Nat.cast_nonneg _)).2.2
      (show odds t x=t by have := odds_count_le t x; omega)
    rw [meet] at H; ring_nf at H
    have Hn : (2:ℕ)^t*(3^ell*w)=3^t*(x+1) := by exact_mod_cast (show
      (2:ℤ)^t*(3^ell*(w:ℤ))=3^t*((x:ℤ)+1) by linarith only [H])
    have div : 3^t ∣ 2^t*(3^ell*w) := Hn ▸ dvd_mul_right _ _
    have cop : Nat.Coprime (3^t) (2^t) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    have dvd := cop.dvd_of_dvd_mul_left div
    have wu : ¬3∣w := by
      intro wd
      have hd : 3∣(3:ℕ)^k := dvd_pow_self 3 (by omega)
      have h1 := dvd_mul_of_dvd_left hd m
      have h2 := dvd_mul_of_dvd_right wd (2^(ell+1))
      rw [←hw] at h2
      omega
    have te : t≤ell := by
      by_contra! gt
      have hdiv : 3^(ell+1) ∣ 3^ell*w := (pow_dvd_pow 3 gt).trans dvd
      rw [pow_succ] at hdiv
      exact wu (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<(3:ℕ)^ell) hdiv)
    have W : (x:ℤ)+1=2^t*(3^(ell-t)*(w:ℤ)) := by
      apply mul_left_cancel₀ (show (3:ℤ)^t≠0 by positivity)
      rw [show 3^t*(2^t*(3^(ell-t)*(w:ℤ)))=2^t*((3^t*3^(ell-t))*(w:ℤ)) by ring,
        ←pow_add,show t+(ell-t)=ell by omega]
      exact_mod_cast Hn.symm
    have cp := pow_le_pow_left₀ (by norm_num : (0:ℤ)≤2) (by norm_num : (2:ℤ)≤3) (ell-t)
    have cap := mul_le_mul_of_nonneg_right cp (show (0:ℤ)≤2^t*(w:ℤ) by positivity)
    have deq : (2:ℤ)^t*2^(ell-t)=2^ell := by rw [←pow_add,show t+(ell-t)=ell by omega]
    have low : (2:ℤ)^ell*(w:ℤ)≤(x:ℤ)+1 := by rw [W,←deq]; linarith only [cap]
    have hh := mul_le_mul_of_nonneg_right (double_pow k hk) (Nat.cast_nonneg (α:=ℤ) m)
    rw [pow_succ] at wi
    linarith only [hh,wi,ni,xi,low]

end CollatzLeastClimb
#print axioms CollatzLeastClimb.one_even_surplus
