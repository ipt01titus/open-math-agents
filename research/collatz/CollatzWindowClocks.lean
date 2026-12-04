import CollatzWindows

/-! First-visit times of synchronized convergent blocks in one narrow interval. -/
namespace CollatzWindows
open CollatzClockObstruction CollatzRefinement CollatzTargets

private theorem odd_pairs (q n m : ℕ) (hn : n+1=2^q*m) :
    ordinary^[2*q] n+1=3^q*m := by
  induction q generalizing n m with
  | zero => simpa using hn
  | succ q ih =>
    have H : n+1=2*(2^q*m) := by rw [hn,pow_succ]; ring
    have ho : ¬Even n := by rintro ⟨i,hi⟩; omega
    have he : Even (3*n+1) := Nat.even_iff.mpr (by omega)
    have h2 : ordinary^[2] n+1=2^q*(3*m) := by
      change ordinary (ordinary n)+1=_
      simp only [ordinary,if_neg ho,if_pos he]
      rw [show 2^q*(3*m)=3*(2^q*m) by ring]; omega
    have hh := ih _ _ h2
    rw [show 2*(q+1)=2*q+2 by omega,Function.iterate_add_apply,hh,pow_succ]; ring

private theorem cycle_bound (t : ℕ) : ordinary^[t] 1=1 ∨ ordinary^[t] 1=4 ∨ ordinary^[t] 1=2 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with H | H | H <;> rw [H] <;> decide

private theorem before_one {x J t : ℕ} (ht : ordinary^[t] x=1) (hJ : 4<ordinary^[J] x) : J<t := by
  by_contra! h
  rw [show J=(J-t)+t by omega,Function.iterate_add_apply,ht] at hJ
  rcases cycle_bound (J-t) with hh | hh | hh <;> omega

/-- A convergent unit target whose first-visit time has arbitrarily
large excess over the elementary halving lower bound. -/
theorem delayed_target (M : ℕ) : ∃ b s : ℕ, 4<b ∧ b%3≠0 ∧ FirstAt 1 s b ∧ M*b<2^s := by
  let q := M+1
  obtain ⟨_,all⟩ := uniform_target_blocks 1 q (2^q-1) 5
  obtain ⟨b,s,hb,_,_,hc,h3,hits⟩ := all 1 (by decide) (by decide)
  have f : FirstAt 1 s b := by simpa using (hits 0 (by decide)).1
  have powpos : 0<(2:ℕ)^q := by positivity
  have hc' := hc.add_right 1
  rw [Nat.sub_add_cancel (by omega)] at hc'
  have he : (b+1)%2^q=0 := by simpa [Nat.ModEq] using hc'
  obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero he
  have endpt := odd_pairs q b m hm
  have hlarge : b≤ordinary^[2*q] b := by
    have hp := Nat.mul_le_mul_right m (Nat.pow_le_pow_left (by decide : 2≤3) q)
    omega
  have later := before_one f.1 (show 4<ordinary^[2*q] b by omega)
  have suff : ordinary^[s-2*q] (ordinary^[2*q] b)=1 := by
    rw [←Function.iterate_add_apply,show s-2*q+2*q=s by omega]; exact f.1
  have lower := before_lower (s-2*q) (ordinary^[2*q] b)
  rw [suff,mul_one] at lower
  have Mq : M<2^(2*q) := by
    have H := Nat.lt_two_pow_self (n:=2*q)
    dsimp [q] at H ⊢; omega
  have hm' := Nat.mul_lt_mul_of_pos_right Mq (show 0<b by omega)
  have upper := Nat.mul_le_mul_left (2^(2*q)) (hlarge.trans lower)
  rw [←pow_add,show 2*q+(s-2*q)=s by omega] at upper
  exact ⟨b,s,by omega,by omega,f,hm'.trans_le upper⟩

private theorem concatenate_first {x b t s : ℕ} (hb : 4<b)
    (ht : ordinary^[t] x=b) (hs : FirstAt 1 s b) : FirstAt 1 (t+s) x := by
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,ht]; exact hs.1
  · intro j hj hit
    have ltj := before_one hit (ht ▸ hb : 4<ordinary^[t] x)
    rw [show j=(j-t)+t by omega,Function.iterate_add_apply,ht] at hit
    exact hs.2 _ (by omega) hit

/-- The window, origin constraints and block length can be specified before
the desired separation between the two common first-visit times. -/
theorem separated_first_clocks (k h a d m : ℕ) (hd : 0<d) :
    ∃ L : ℕ, ∀ X ≥ L, ∃ n₁ n₂ t₁ t₂ : ℕ, t₁+m<t₂ ∧
    (∀ nt ∈ [(n₁,t₁),(n₂,t₂)], 0<nt.1 ∧ X≤nt.1 ∧ d*(nt.1-X)≤X ∧
      nt.1 ≡ a [MOD 2^h] ∧ nt.1%3=2 ∧ ∀ i≤k,
      FirstAt 1 nt.2 (nt.1+i) ∧ FirstAt 1 nt.2 (6*(nt.1+i)+1)) := by
  obtain ⟨K,D,windows⟩ := relative_windows (k+1) h a d hd
  obtain ⟨b,s,hb,hu,cert,huge⟩ := delayed_target (2^m*D)
  refine ⟨K*b+K+1,fun X hX => ?_⟩
  obtain ⟨u,t,up,ux,ug,ut,ur,u3,ub⟩ := windows 1 (by decide) (by decide) X (by simpa using (show K≤X by omega))
  obtain ⟨v,j,vp,vx,vg,_,vr,v3,vb⟩ := windows b (by omega) hu X (by omega)
  have hv : ordinary^[j] v=b := by simpa using (vb 0 (by omega)).1.1
  have vl := before_lower j v
  rw [hv] at vl
  have tgap : t+m<j+s := by
    apply (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).lt_iff_lt.mp
    rw [pow_add,pow_add]
    have f := Nat.mul_le_mul_left (2^m) (show 2^t≤D*X by simpa using ut)
    have g := Nat.mul_le_mul_left (2^m*D) (vx.trans vl)
    have r := Nat.mul_lt_mul_of_pos_left huge (show 0<(2:ℕ)^j by positivity)
    nlinarith only [f,g,r]
  refine ⟨u,v,t,j+s,tgap,fun nt hn => ?_⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hn
  rcases hn with rfl | rfl
  · exact ⟨up,ux,ug,ur,u3,fun i hi => ub i (by omega)⟩
  · refine ⟨vp,vx,vg,vr,v3,fun i hi => ?_⟩
    obtain ⟨l,r⟩ := vb i (by omega)
    exact ⟨concatenate_first hb l.1 cert,concatenate_first hb r.1 cert⟩

private def firstOneCheck (n : ℕ) : ℕ → Bool
  | 0 => n==1
  | t+1 => n != 1 && firstOneCheck (ordinary n) t

private theorem check_sound (n t : ℕ) (h : firstOneCheck n t=true) : FirstAt 1 t n := by
  induction t generalizing n with
  | zero =>
    have hn : n=1 := by simpa [firstOneCheck] using h
    exact ⟨hn,fun _ h => by omega⟩
  | succ t ih =>
    obtain ⟨hn,hh⟩ := Bool.and_eq_true_iff.mp h
    have ne : n≠1 := by simpa using hn
    obtain ⟨endpt,first⟩ := ih (ordinary n) hh
    refine ⟨by simpa only [Function.iterate_succ_apply] using endpt,fun u hu => ?_⟩
    cases u with
    | zero => exact ne
    | succ u => simpa only [Function.iterate_succ_apply] using first u (by omega)

set_option maxRecDepth 8192 in
/-- Twelve direct kernel-reduced first-visit certificates in one interval. -/
theorem billion_example :
    ∀ nt ∈ ([(1000054685,105),(1000025213,498)] : List (ℕ × ℕ)),
      ∀ i : Fin 3, FirstAt 1 nt.2 (nt.1+i.val) ∧ FirstAt 1 nt.2 (6*(nt.1+i.val)+1) := by
  have cert : ∀ nt ∈ ([(1000054685,105),(1000025213,498)] : List (ℕ × ℕ)), ∀ i : Fin 3,
      firstOneCheck (nt.1+i.val) nt.2=true ∧ firstOneCheck (6*(nt.1+i.val)+1) nt.2=true := by
    intro nt h i
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl <;> fin_cases i <;> decide
  intro nt ht i
  exact ⟨check_sound _ _ (cert nt ht i).1,check_sound _ _ (cert nt ht i).2⟩

end CollatzWindows

#print axioms CollatzWindows.separated_first_clocks
#print axioms CollatzWindows.billion_example
