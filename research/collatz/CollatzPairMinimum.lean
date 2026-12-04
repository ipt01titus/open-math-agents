import CollatzTargets

/-! Exact minimum common first-hitting time for two consecutive starts. -/
namespace CollatzTargets
open CollatzRefinement

private def gain : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1,n => gain j (ordinary n)*(if n%2=0 then 1 else 6)

private theorem ordinary_shift (n q : ℕ) :
    ordinary (n+2*q)=ordinary n+(if n%2=0 then 1 else 6)*q := by
  unfold ordinary
  simp only [Nat.even_iff]
  split <;> split <;> omega

private theorem affine_ordinary (j n q : ℕ) :
    ordinary^[j] (n+2^j*q)=ordinary^[j] n+gain j n*q := by
  induction j generalizing n q with
  | zero => simp [gain]
  | succ j ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
      show (2:ℕ)^(j+1)*q=2*(2^j*q) by ring,ordinary_shift]
    rw [show (if n%2=0 then 1 else 6)*(2^j*q)=2^j*((if n%2=0 then 1 else 6)*q) by ring,
      ih,gain]; ring

/-- Different residues cannot merge by time four. Endpoint order and slope
order on the two arms certify this with a finite table of 16 rows. -/
private theorem four_forces (n : ℕ) (H : ordinary^[4] n=ordinary^[4] (n+1)) :
    n%8=4 := by
  let r : Fin 16 := ⟨n%16,Nat.mod_lt _ (by decide)⟩
  let q := n/16
  have hn : n=r.val+2^4*q := Nat.mod_add_div n 16 |>.symm
  have h0 := affine_ordinary 4 r.val q
  have h1 := affine_ordinary 4 (r.val+1) q
  rw [← hn] at h0
  rw [show r.val+1+2^4*q=n+1 by omega] at h1
  have table : ∀ a : Fin 16, a.val%8≠4 →
      (ordinary^[4] a.val<ordinary^[4] (a.val+1) ∧ gain 4 a.val≤gain 4 (a.val+1)) ∨
      (ordinary^[4] (a.val+1)<ordinary^[4] a.val ∧ gain 4 (a.val+1)≤gain 4 a.val) := by
    decide +kernel
  by_contra hn4
  have hr : r.val%8≠4 := by omega
  rcases table r hr with ⟨v,s⟩ | ⟨v,s⟩ <;>
    have h := Nat.mul_le_mul_right q s <;> omega

private theorem even_step (n : ℕ) : ordinary (2*n)=n := by simp [ordinary]
private theorem odd_step (n : ℕ) : ordinary (2*n+1)=6*n+4 := by
  have h : ¬ Even (2*n+1) := by rw [Nat.even_iff]; omega
  simp [ordinary,h]; ring

/-- Values at the first four ordinary steps on the only possible class. -/
private theorem path (t : ℕ) :
    (ordinary^[1] (8*t+4)=4*t+2 ∧ ordinary^[1] (8*t+5)=24*t+16) ∧
    (ordinary^[2] (8*t+4)=2*t+1 ∧ ordinary^[2] (8*t+5)=12*t+8) ∧
    (ordinary^[3] (8*t+4)=6*t+4 ∧ ordinary^[3] (8*t+5)=6*t+4) ∧
    (ordinary^[4] (8*t+4)=3*t+2 ∧ ordinary^[4] (8*t+5)=3*t+2) := by
  have h1 : ordinary (8*t+4)=4*t+2 := by rw [show 8*t+4=2*(4*t+2) by ring,even_step]
  have h2 : ordinary (8*t+5)=24*t+16 := by rw [show 8*t+5=2*(4*t+2)+1 by ring,odd_step]; ring
  have h3 : ordinary (4*t+2)=2*t+1 := by rw [show 4*t+2=2*(2*t+1) by ring,even_step]
  have h4 : ordinary (24*t+16)=12*t+8 := by rw [show 24*t+16=2*(12*t+8) by ring,even_step]
  have h5 := odd_step t
  have h6 : ordinary (12*t+8)=6*t+4 := by rw [show 12*t+8=2*(6*t+4) by ring,even_step]
  have h7 : ordinary (6*t+4)=3*t+2 := by rw [show 6*t+4=2*(3*t+2) by ring,even_step]
  change (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _)
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,h1,h2,h3,h4,h5,h6,h7,
    true_and]

def pairMinimum (b : ℕ) : ℕ :=
  if b=1 then 7 else if b=2 then 6 else if b=4 then 5
  else if b%6=4 then 3 else if b%3=2 then 4 else 5

private theorem time_three (t : ℕ) (ht : 0<t) :
    FirstAt (6*t+4) 3 (8*t+4) ∧ FirstAt (6*t+4) 3 (8*t+5) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,_⟩ := path t
  refine ⟨⟨e,?_⟩,⟨f,?_⟩⟩ <;> intro i hi <;>
    have H : i=0 ∨ i=1 ∨ i=2 := by omega
  all_goals rcases H with rfl | rfl | rfl <;> (try simp only [Function.iterate_zero_apply]) <;> omega

private theorem time_four (t : ℕ) (ht : 0<t) :
    FirstAt (3*t+2) 4 (8*t+4) ∧ FirstAt (3*t+2) 4 (8*t+5) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩ := path t
  refine ⟨⟨g,?_⟩,⟨h,?_⟩⟩ <;> intro i hi <;>
    have H : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  all_goals rcases H with rfl | rfl | rfl | rfl <;> (try simp only [Function.iterate_zero_apply]) <;> omega

private theorem time_five (t : ℕ) (ht : 0<t) :
    FirstAt (6*t+1) 5 (8*(4*t)+4) ∧ FirstAt (6*t+1) 5 (8*(4*t)+5) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩ := path (4*t)
  have he : ordinary (3*(4*t)+2)=6*t+1 := by rw [show 3*(4*t)+2=2*(6*t+1) by ring,even_step]
  have p : ordinary^[5] (8*(4*t)+4)=6*t+1 := by rw [Function.iterate_succ_apply',g,he]
  have q : ordinary^[5] (8*(4*t)+5)=6*t+1 := by rw [Function.iterate_succ_apply',h,he]
  refine ⟨⟨p,?_⟩,⟨q,?_⟩⟩ <;> intro i hi <;>
    have H : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  all_goals rcases H with rfl | rfl | rfl | rfl | rfl <;> (try simp only [Function.iterate_zero_apply]) <;> omega

private theorem small_check (b j : ℕ) (h : ∀ n : Fin 129, ∀ t : Fin 7, t.val<j →
    ¬ ((ordinary^[t.val] n.val=b ∧ ∀ u : Fin 7, u.val<t.val → ordinary^[u.val] n.val≠b) ∧
       (ordinary^[t.val] (n.val+1)=b ∧ ∀ u : Fin 7, u.val<t.val → ordinary^[u.val] (n.val+1)≠b)))
    (bound : ∀ t<j, 2^t*b<129 ∧ t<7) :
    ∀ n t : ℕ, FirstAt b t n → FirstAt b t (n+1) → j≤t := by
  intro n t H H1
  by_contra! hlt
  obtain ⟨hn,ht⟩ := bound t hlt
  have hl := before_lower t n
  rw [H.1] at hl
  exact h ⟨n,by omega⟩ ⟨t,ht⟩ hlt
    ⟨⟨H.1,fun u hu => H.2 u.val hu⟩,⟨H1.1,fun u hu => H1.2 u.val hu⟩⟩

private theorem twenty (b j : ℕ) (H : (b=1 ∧ j=7) ∨ (b=2 ∧ j=6) ∨ (b=4 ∧ j=5)) :
    FirstAt b j 20 ∧ FirstAt b j 21 := by
  have check : ∀ s : Fin 3,
      let b := ([1,2,4] : List ℕ)[s.val]!
      let j := 7-s.val
      ordinary^[j] 20=b ∧ ordinary^[j] 21=b ∧ ∀ u : Fin 7, u.val<j →
        ordinary^[u.val] 20≠b ∧ ordinary^[u.val] 21≠b := by decide +kernel
  obtain ⟨s,hs,hj⟩ : ∃ s : Fin 3, b=([1,2,4] : List ℕ)[s.val]! ∧ j=7-s.val := by
    rcases H with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨0,rfl,rfl⟩
    · exact ⟨1,rfl,rfl⟩
    · exact ⟨2,rfl,rfl⟩
  subst b; subst j
  obtain ⟨hl,hr,no⟩ := check s
  exact ⟨⟨hl,fun u hu => (no ⟨u,by omega⟩ hu).1⟩,⟨hr,fun u hu => (no ⟨u,by omega⟩ hu).2⟩⟩

private theorem attain (b : ℕ) (hb : b%3≠0) :
    ∃ n : ℕ, 0<n ∧ FirstAt b (pairMinimum b) n ∧ FirstAt b (pairMinimum b) (n+1) := by
  by_cases h1 : b=1
  · subst b; exact ⟨20,by decide,twenty 1 7 (by decide)⟩
  by_cases h2 : b=2
  · subst b; exact ⟨20,by decide,twenty 2 6 (by decide)⟩
  by_cases h4 : b=4
  · subst b; exact ⟨20,by decide,twenty 4 5 (by decide)⟩
  unfold pairMinimum
  simp only [if_neg h1,if_neg h2,if_neg h4]
  by_cases hm : b%6=4
  · rw [if_pos hm]
    obtain ⟨t,ht,he⟩ : ∃ t : ℕ, 0<t ∧ b=6*t+4 := ⟨b/6,by omega,by omega⟩
    rw [he]; exact ⟨8*t+4,by omega,time_three t ht⟩
  rw [if_neg hm]
  by_cases h3 : b%3=2
  · rw [if_pos h3]
    obtain ⟨t,ht,he⟩ : ∃ t : ℕ, 0<t ∧ b=3*t+2 := ⟨b/3,by omega,by omega⟩
    rw [he]; exact ⟨8*t+4,by omega,time_four t ht⟩
  rw [if_neg h3]
  obtain ⟨t,ht,he⟩ : ∃ t : ℕ, 0<t ∧ b=6*t+1 := ⟨b/6,by omega,by omega⟩
  rw [he]; exact ⟨8*(4*t)+4,by omega,time_five t ht⟩

/-- The minimum j for which any adjacent positive pair first visits b
together. Multiples of 3 have no such pair by no_adjacent_to_multiple. -/
theorem sharp_pair_time (b : ℕ) (hb : b%3≠0) :
    (∃ n : ℕ, 0<n ∧ FirstAt b (pairMinimum b) n ∧ FirstAt b (pairMinimum b) (n+1)) ∧
    ∀ n j : ℕ, FirstAt b j n → FirstAt b j (n+1) → pairMinimum b≤j := by
  refine ⟨attain b hb,?_⟩
  by_cases h1 : b=1
  · subst b; apply small_check 1 7 (by decide +kernel)
    intro t ht
    have H : t≤6 := by omega
    exact ⟨by have := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).monotone H; omega,ht⟩
  by_cases h2 : b=2
  · subst b; apply small_check 2 6 (by decide +kernel)
    intro t ht
    have H : t≤5 := by omega
    exact ⟨by have := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).monotone H; omega,by omega⟩
  by_cases h4 : b=4
  · subst b; apply small_check 4 5 (by decide +kernel)
    intro t ht
    have H : t≤4 := by omega
    exact ⟨by have := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).monotone H; omega,by omega⟩
  intro n j hl hr
  unfold pairMinimum
  simp only [if_neg h1,if_neg h2,if_neg h4]
  by_cases hj : 5≤j
  · split <;> (try split) <;> omega
  have hj4 : j≤4 := by omega
  have eq : ordinary^[4] n=ordinary^[4] (n+1) := by
    rw [show 4=(4-j)+j by omega,Function.iterate_add_apply,Function.iterate_add_apply,hl.1,hr.1]
  have hres := four_forces n eq
  let t := n/8
  have hn : n=8*t+4 := by dsimp [t]; omega
  obtain ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,_⟩,⟨a4,_⟩⟩ := path t
  have l := hl.1
  have r := hr.1
  rw [hn] at l r
  change ordinary^[j] (8*t+5)=b at r
  have H : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases H with rfl | rfl | rfl | rfl | rfl
  · simp only [Function.iterate_zero_apply] at l r; omega
  · omega
  · omega
  · have hm : b%6=4 := by omega
    rw [if_pos hm]
  · have hm : b%3=2 := by omega
    rw [if_pos hm]; split <;> omega

end CollatzTargets

