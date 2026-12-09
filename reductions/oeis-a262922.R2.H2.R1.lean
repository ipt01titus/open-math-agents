import OMAReductions.R_oeis_a262922_R2

/-!
For a fixed offset and period, extrapolate the affine lanes to modulus one.
There are at most four signed ordinary values, or a bounded positive reset
value with zero increment. Every later pair is computed deterministically.
The finite tests include closure, an actual flat class, and the fixed-gcd
congruences; a return of the value alone is insufficient.
Credit: @ipt01titus.
-/
namespace OMA.R_oeis_a262922_R2_H2_R1
open OMA.S_oeis_a262922 A262922

-- Growth estimates from the merged reductions R1 and R2.
private theorem odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

private theorem one_step (R u n : ℕ) :
    sequence R u (n+1) ≤ sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence]
  split
  · exact le_rfl
  · exact (Nat.div_le_self _ _).trans (by omega)

private theorem contraction {R u n : ℕ} (h : (sequence R u n).gcd (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  rw [OMA.S_oeis_a262922.sequence, if_neg h]
  let g := (sequence R u n).gcd (n+2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have h2 : 2 ≤ g := by dsimp [g] at *; omega
  have hle := Nat.mul_le_mul_right (sequence R u n / g) h2
  exact hle.trans (by simpa only [Nat.mul_comm g] using Nat.div_mul_le_self (sequence R u n) g)

private theorem hit_even {R u n : ℕ} (he : 2 ∣ n) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1) := by
  rintro ⟨h0,h1,h2⟩
  have ha := odd_before h0 (by omega)
  have hc := odd_before h2 (by omega)
  have b : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have c : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  omega

private theorem four_step (R u n : ℕ) :
    2 * sequence R u (n+4) ≤ sequence R u n + 6*(n+R+5) := by
  have b0 := one_step R u n
  have b1 := one_step R u (n+1)
  have b2 := one_step R u (n+2)
  have b3 := one_step R u (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at b0 b1 b2 b3
  by_cases h0 : (sequence R u n).gcd (n+2) = 1
  · by_cases h1 : (sequence R u (n+1)).gcd (n+3) = 1
    · by_cases h2 : (sequence R u (n+2)).gcd (n+4) = 1
      · have he : ¬ 2 ∣ n := fun he => hit_even he ⟨h0,h1,h2⟩
        have h3 : (sequence R u (n+3)).gcd (n+5) ≠ 1 :=
          fun h3 => hit_even (n:=n+1) (by omega) ⟨h1,h2,h3⟩
        have hc := contraction (n:=n+3) h3
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
      · have hc := contraction (n:=n+2) h2
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
    · have hc := contraction (n:=n+1) h1
      simp only [Nat.add_assoc, Nat.reduceAdd] at hc
      omega
  · have hc := contraction (n:=n) h0
    omega

private theorem growth (R u n : ℕ) : sequence R u n ≤ u + 6*(n+R+6) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
      have h0 := ih k (by omega)
      have h4 := four_step R u k
      omega
    · have h0 : sequence R u 0 = u := rfl
      have h1 := one_step R u 0
      have h2 := one_step R u 1
      have h3 := one_step R u 2
      norm_num only [Nat.reduceAdd] at h1 h2 h3
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hn' with rfl | rfl | rfl | rfl <;> omega

private theorem progression_slope_bound {R u T N z : ℕ} (hz : N ≤ z)
    (hqp : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T)) :
    sequence R u (z + T) - sequence R u z ≤ 6 * T := by
  let s := sequence R u (z + T) - sequence R u z
  change s ≤ 6 * T
  by_contra! hx
  let k := u + 6 * (z + R + 6) + 1
  have hlo := Nat.mul_le_mul_left k (show 6 * T + 1 ≤ s by omega)
  have hup := growth R u (z + k * T)
  rw [affine_of_second_differences hqp hz k] at hup
  change sequence R u z + k * s ≤ _ at hup
  dsimp [k] at hlo hup
  nlinarith only [hlo, hup, Nat.zero_le (sequence R u z)]

private theorem positive {u : ℕ} (hu : 0 < u) (R n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

-- Signed edge adapted to modulus zero from @teamwong111, PR 221451.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/221451
private theorem signed_affine_edge {a b c d m T K R : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hm : 0 < K*T+m) (hT : 0 < T)
    (h : ∀ k : ℕ,
      c + k * d = if (a + k * b).gcd (K * T + m + k * T) = 1 then
        a + k * b + (K * T + m + k * T) + R
      else (a + k * b) / (a + k * b).gcd (K * T + m + k * T)) :
    let A := (a : ℤ) - (K : ℤ)*b
    let C := (c : ℤ) - (K : ℤ)*d
    (A*T = (b : ℤ)*m ∧ d = 0 ∧ 0 < C ∧ C*(b.gcd T : ℤ) = b ∧ C ≤ b) ∨
    (A*T ≠ (b : ℤ)*m ∧ ∃ g : ℕ, 0 < g ∧
      (∀ i : ℤ, (A+i*b).gcd ((m : ℤ)+i*T) = g) ∧
      ((g = 1 ∧ d = b+T ∧ C = A+m+R) ∨
       (2 ≤ g ∧ d*g = b ∧ C*g = A))) := by
  dsimp only
  have det : ((a : ℤ) - (K : ℤ)*b)*T = (b : ℤ)*m ↔
      T*a = b*(K*T+m) := by
    constructor
    · intro he
      exact_mod_cast (show (T : ℤ)*a = (b : ℤ)*(K*T+m) by linear_combination he)
    · intro he
      zify at he
      linear_combination he
  have scaled (he : T*a = b*(K*T+m)) (k : ℕ) :
      T * (a+k*b).gcd (K*T+m+k*T) = b.gcd T * (K*T+m+k*T) := by
    have hx : T*(a+k*b) = b*(K*T+m+k*T) := by linear_combination he
    rw [← Nat.gcd_mul_left, hx, Nat.gcd_mul_right]
  rcases affine_lane_gcd_or_reset hc (by omega : 0 < K*T+m) h with ⟨g,hg⟩ | ⟨hb,hd,he⟩
  · right
    have hpos : 0 < g := by
      rw [← hg 0]
      exact Nat.gcd_pos_of_pos_right _ (by omega)
    refine ⟨?_, g, hpos, ?_, ?_⟩
    · intro hprop
      have s0 := scaled (det.mp hprop) 0
      have s1 := scaled (det.mp hprop) 1
      rw [hg 0] at s0
      rw [hg 1] at s1
      have hcop := Nat.gcd_pos_of_pos_right b hT
      have hgap := Nat.mul_pos hcop hT
      simp only [zero_mul, add_zero, one_mul, Nat.mul_add] at s0 s1
      omega
    · intro i
      have hi := fixed_gcd_int hpos hg (i-(K : ℤ))
      push_cast at hi
      convert hi using 2 <;> ring
    · by_cases hg1 : g = 1
      · have h0 := h 0
        have h1 := h 1
        rw [if_pos ((hg 0).trans hg1)] at h0
        rw [if_pos ((hg 1).trans hg1)] at h1
        simp at h0 h1
        have he : d = b + T := by omega
        refine Or.inl ⟨hg1, he, ?_⟩
        rw [he]
        push_cast
        have h₀ : (c : ℤ) = (a : ℤ) + (K * T + m) + R := by exact_mod_cast h0
        linarith
      · have mul (k : ℕ) : (c + k * d) * g = a + k * b := by
          have he := h k
          rw [if_neg (fun hk => hg1 ((hg k).symm.trans hk))] at he
          have hdvd : g ∣ a + k * b := hg k ▸ Nat.gcd_dvd_left _ _
          rw [he, ← hg k, hg k, Nat.div_mul_cancel hdvd]
        have h0 : c * g = a := by simpa using mul 0
        have h1 : (c + d) * g = a + b := by simpa using mul 1
        have he : d * g = b := by rw [Nat.add_mul, h0] at h1; omega
        refine Or.inr ⟨by omega, he, ?_⟩
        rw [sub_mul, mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, h0, he]
  · left
    subst d
    let k := c+1
    let n := K*T+m+k*T
    let x := a+k*b
    let g := x.gcd n
    have hn : 0 < n := by dsimp [n]; omega
    have hk : c < x := by
      have hkb := Nat.le_mul_of_pos_right k hb
      dsimp [k,x] at *
      omega
    have hstep := h k
    change c+k*0 = (if g=1 then x+n+R else x/g) at hstep
    simp only [mul_zero, add_zero] at hstep
    have hg : g ≠ 1 := by intro hg; rw [if_pos hg] at hstep; omega
    rw [if_neg hg] at hstep
    have hx : c*g = x := by rw [hstep, Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
    have hxT : T*x = b*n := by dsimp [x,n]; linear_combination he
    have hs : T*g = b.gcd T * n := scaled he k
    have hcn : (c*(b.gcd T))*n = b*n := by
      calc _ = c*(T*g) := by rw [hs, Nat.mul_assoc]
           _ = T*(c*g) := by ring
           _ = _ := by rw [hx,hxT]
    have hcb : c*(b.gcd T) = b := Nat.eq_of_mul_eq_mul_right hn hcn
    have hle : c ≤ b := (Nat.le_mul_of_pos_right c (Nat.gcd_pos_of_pos_right b hT)).trans_eq hcb
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨det.mpr he, trivial, by exact_mod_cast hc, by exact_mod_cast hcb, by exact_mod_cast hle⟩

/-- The nonzero ordinary-origin seeds; signed division at zero gives ±1. -/
def H1 : Prop :=
  ∀ R T : ℕ, 4 ≤ R → 0 < T → R+3 ≤ T → 2^R ≤ 24576*T →
  ∀ (v : ℤ) (s : ℕ), (v = -1 ∨ v = 1 ∨ v = (R : ℤ)-1 ∨ v = (R : ℤ)+1) → s ≤ 6*T →
  let walk : ℕ → ℤ × ℕ := Nat.rec (v,s) (fun j z =>
    let m : ℤ := (j : ℤ) + 1
    let g := z.1.gcd m
    if z.1 * T = (z.2 : ℤ) * m then ((z.2 / z.2.gcd T : ℕ), 0)
    else if g = 1 then (z.1 + m + R, z.2 + T)
    else (z.1 / (g : ℤ), z.2 / g))
  ¬ (walk T = (v + s, s) ∧ (∃ j : Fin T, (walk j.val).2 = 0) ∧
    ∀ j : Fin T,
      let m : ℤ := (j.val : ℤ) + 1
      let z := walk j.val
      let δ := z.1 * T - (z.2 : ℤ) * m
      z.2 ≤ 6*T ∧ (z.2 = 0 → 0 < z.1) ∧
        (δ ≠ 0 → ∀ k : Fin δ.natAbs,
          (z.1 + (k.val : ℤ) * z.2).gcd (m + (k.val : ℤ) * T) = z.1.gcd m))

/-- The remaining positive origin-reset seeds have zero initial increment. -/
def H2 : Prop :=
  ∀ R T : ℕ, 4 ≤ R → 0 < T → R+3 ≤ T → 2^R ≤ 24576*T →
  ∀ v : ℤ, 0 < v → v ≤ 6*(T : ℤ) → ¬ (v = -1 ∨ v = 1 ∨ v = (R : ℤ)-1 ∨ v = (R : ℤ)+1) →
  let s : ℕ := 0
  let walk : ℕ → ℤ × ℕ := Nat.rec (v,s) (fun j z =>
    let m : ℤ := (j : ℤ) + 1
    let g := z.1.gcd m
    if z.1 * T = (z.2 : ℤ) * m then ((z.2 / z.2.gcd T : ℕ), 0)
    else if g = 1 then (z.1 + m + R, z.2 + T)
    else (z.1 / (g : ℤ), z.2 / g))
  ¬ (walk T = (v + s, s) ∧ (∃ j : Fin T, (walk j.val).2 = 0) ∧
    ∀ j : Fin T,
      let m : ℤ := (j.val : ℤ) + 1
      let z := walk j.val
      let δ := z.1 * T - (z.2 : ℤ) * m
      z.2 ≤ 6*T ∧ (z.2 = 0 → 0 < z.1) ∧
        (δ ≠ 0 → ∀ k : Fin δ.natAbs,
          (z.1 + (k.val : ℤ) * z.2).gcd (m + (k.val : ℤ) * T) = z.1.gcd m))

private theorem ordinary_seed {R : ℕ} {a v : ℤ} (hg : 0 < a.natAbs)
    (h : (a.natAbs = 1 ∧ v = a + R) ∨ (v * (a.natAbs : ℤ) = a)) :
    (v = -1 ∨ v = 1 ∨ v = (R : ℤ)-1 ∨ v = (R : ℤ)+1) := by
  rcases Int.natAbs_eq a with ha | ha <;> rcases h with ⟨_,_⟩ | he
  · omega
  · have eq : (v-1)*(a.natAbs : ℤ)=0 := by linear_combination he+ha
    have := (mul_eq_zero.mp eq).resolve_right (by omega)
    omega
  · omega
  · have eq : (v+1)*(a.natAbs : ℤ)=0 := by linear_combination he+ha
    have := (mul_eq_zero.mp eq).resolve_right (by omega)
    omega

theorem main : H1 → H2 → OMA.R_oeis_a262922_R2.H2 := by
  rintro h1 h2 R u T N hR hu hT hspace hexp htail ⟨x,hx,hzero⟩
  let a := sequence R u
  let K := N+3
  let base := K*T-2
  have large : N+3 ≤ K*T := Nat.le_mul_of_pos_right K hT
  have baseEq : base+2 = K*T := by dsimp [base]; omega
  have late (j : ℕ) : N ≤ base+j := by omega
  let S (j : ℕ) := a (base+j+T)-a (base+j)
  let C (j : ℕ) : ℤ := (a (base+j) : ℤ) - (K : ℤ)*S j
  have bound (j : ℕ) : S j ≤ 6*T := progression_slope_bound (late j) htail
  have lift (j k : ℕ) : a (base+j+k*T) = a (base+j)+k*S j :=
    A262922.affine_of_second_differences htail (late j) k
  have per (j : ℕ) : S (j+T) = S j := by
    have e := htail (base+j) (late j)
    change a (base+j+2*T)+a (base+j) = 2*a (base+j+T) at e
    dsimp only [S]
    rw [show base+(j+T)=base+j+T by omega, show base+j+T+T=base+j+2*T by omega]
    omega
  have flatpos (j : ℕ) (h : S j = 0) : 0 < C j := by
    simpa [C,h,a] using (show (0 : ℤ) < (a (base+j) : ℕ) by exact_mod_cast positive hu R (base+j))
  have edge (j : ℕ) :
      (C j*T = (S j : ℤ)*j ∧ S (j+1) = 0 ∧ 0 < C (j+1) ∧
        C (j+1)*((S j).gcd T : ℤ) = S j ∧ C (j+1) ≤ S j) ∨
      (C j*T ≠ (S j : ℤ)*j ∧ ∃ g : ℕ, 0 < g ∧
        (∀ i : ℤ, (C j+i*S j).gcd ((j : ℤ)+i*T) = g) ∧
        ((g = 1 ∧ S (j+1) = S j+T ∧ C (j+1) = C j+j+R) ∨
         (2 ≤ g ∧ S (j+1)*g = S j ∧ C (j+1)*g = C j))) := by
    apply signed_affine_edge (a:=a (base+j)) (c:=a (base+(j+1))) (K:=K)
      (positive hu R _) (positive hu R _) (by omega) hT
    intro k
    rw [← lift j k, ← lift (j+1) k]
    rw [show base+(j+1)+k*T=base+j+k*T+1 by omega,
      show K*T+j+k*T=base+j+k*T+2 by omega]
    exact OMA.S_oeis_a262922.sequence.eq_2 R u _
  have orig :
      (C 1 = -1 ∨ C 1 = 1 ∨ C 1 = (R : ℤ)-1 ∨ C 1 = (R : ℤ)+1) ∨
      (S 1 = 0 ∧ 0 < C 1 ∧ C 1 ≤ 6*(T : ℤ)) := by
    rcases edge 0 with ⟨_,hz,hp,_,hle⟩ | ⟨_,g,hg,hword,hops⟩
    · exact Or.inr ⟨hz,hp,hle.trans (by exact_mod_cast bound 0)⟩
    · have eq := hword 0
      simp only [zero_mul,add_zero,Nat.cast_zero,Int.gcd_zero_right] at eq
      subst g
      apply Or.inl
      apply ordinary_seed hg
      rcases hops with ⟨h,_,he⟩ | ⟨_,_,he⟩
      · exact Or.inl ⟨h, by simpa using he⟩
      · exact Or.inr he
  let path (s : ℕ) : ℕ → ℤ × ℕ := Nat.rec (C 1,s) (fun j z =>
    let m : ℤ := (j : ℤ) + 1
    let g := z.1.gcd m
    if z.1 * T = (z.2 : ℤ) * m then ((z.2 / z.2.gcd T : ℕ), 0)
    else if g = 1 then (z.1 + m + R, z.2 + T)
    else (z.1 / (g : ℤ), z.2 / g))
  let walk := path (S 1)
  let Good (s : ℕ) : Prop :=
    let walk := path s
    walk T = (C 1 + s, s) ∧ (∃ j : Fin T, (walk j.val).2 = 0) ∧
      ∀ j : Fin T,
        let m : ℤ := (j.val : ℤ) + 1
        let z := walk j.val
        let δ := z.1 * T - (z.2 : ℤ) * m
        z.2 ≤ 6*T ∧ (z.2 = 0 → 0 < z.1) ∧
          (δ ≠ 0 → ∀ k : Fin δ.natAbs,
            (z.1 + (k.val : ℤ) * z.2).gcd (m + (k.val : ℤ) * T) = z.1.gcd m)
  have trace (j : ℕ) : walk j = (C (j+1), S (j+1)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (let z := walk j; let m : ℤ := (j : ℤ)+1; let g := z.1.gcd m
              if z.1*T = (z.2 : ℤ)*m then (((z.2 / z.2.gcd T : ℕ) : ℤ), 0)
              else if g=1 then (z.1+m+R,z.2+T) else (z.1 / (g : ℤ), z.2/g)) = _
      rw [ih]
      dsimp only
      rcases edge (j+1) with ⟨hp,hz,hpos,hm,_⟩ | ⟨hn,g,hg,hw,ops⟩
      · push_cast at hp
        rw [if_pos hp,hz]
        have fac : 0 < (S (j+1)).gcd T := Nat.gcd_pos_of_pos_right _ hT
        have dvd : (S (j+1)).gcd T ∣ S (j+1) := Nat.gcd_dvd_left _ _
        have intprod : ((S (j+1) / (S (j+1)).gcd T : ℕ) : ℤ) * (S (j+1)).gcd T = S (j+1) := by
          exact_mod_cast Nat.div_mul_cancel dvd
        have val := mul_right_cancel₀ (by exact_mod_cast fac.ne' : ((S (j+1)).gcd T : ℤ) ≠ 0) (intprod.trans hm.symm)
        rw [val]
      · push_cast at hn
        rw [if_neg hn]
        have ge := hw 0
        simp only [zero_mul,add_zero,Nat.cast_add,Nat.cast_one] at ge
        rw [ge]
        rcases ops with ⟨hg1,hs,hc⟩ | ⟨hg2,hs,hc⟩
        · rw [if_pos hg1,hs,hc]
          push_cast
          rfl
        · rw [if_neg (by omega : g ≠ 1)]
          have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
          have vq : C (j+1) / (g : ℤ) = C (j+1+1) := by
            rw [← hc, Int.mul_ediv_cancel _ hgZ]
          have sq : S (j+1)/g = S (j+1+1) := by rw [← hs,Nat.mul_div_cancel _ hg]
          rw [vq,sq]
  have zeroSeed : ∃ j : Fin T, S (j.val+1) = 0 := by
    have step := A262922.affine_of_second_differences htail hx
    have zlift (k : ℕ) : a (x+k*T) = a x := by simpa [a,hzero] using step k
    have zz : S (x+2) = 0 := by
      dsimp only [S]
      rw [show base+(x+2)=x+K*T by omega, show x+K*T+T=x+(K+1)*T by ring,
        zlift (K+1),zlift K,Nat.sub_self]
    have rp (i k : ℕ) : S (i+k*T)=S i := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,per,ih]
    let r := (x+1)%T
    refine ⟨⟨r,Nat.mod_lt _ hT⟩,?_⟩
    change S (r+1) = 0
    have dec := Nat.mod_add_div (x+1) T
    have atx : r+1+((x+1)/T)*T=x+2 := by dsimp [r]; rw [Nat.mul_comm ((x+1)/T) T]; omega
    rw [← rp (r+1) ((x+1)/T),atx,zz]
  have works : Good (S 1) := by
    change walk T = (C 1 + S 1, S 1) ∧ (∃ j : Fin T, (walk j.val).2 = 0) ∧
        ∀ j : Fin T,
          let m : ℤ := (j.val : ℤ) + 1
          let z := walk j.val
          let δ := z.1 * T - (z.2 : ℤ) * m
          z.2 ≤ 6*T ∧ (z.2 = 0 → 0 < z.1) ∧
            (δ ≠ 0 → ∀ k : Fin δ.natAbs,
              (z.1 + (k.val : ℤ) * z.2).gcd (m + (k.val : ℤ) * T) = z.1.gcd m)
    refine ⟨?_,?_,?_⟩
    · rw [trace,show T+1=1+T by omega,per]
      have h := lift 1 1
      simp only [one_mul] at h
      dsimp only [C]
      rw [show base+(1+T)=base+1+T by omega,per,h]
      push_cast
      congr 1
      ring
    · obtain ⟨j,hj⟩ := zeroSeed
      exact ⟨j,by rw [trace]; exact hj⟩
    · intro j
      rw [trace]
      dsimp only
      refine ⟨bound _,flatpos _,?_⟩
      intro hd k
      rcases edge (j.val+1) with ⟨hp,_⟩ | ⟨_,g,_,hw,_⟩
      · push_cast at hp
        exact (hd (sub_eq_zero.mpr hp)).elim
      · have hk := hw (k.val : ℤ)
        have h0 := hw 0
        simp only [zero_mul,add_zero] at h0
        push_cast at hk h0
        exact hk.trans h0.symm
  by_cases hs : C 1 = -1 ∨ C 1 = 1 ∨ C 1 = (R : ℤ)-1 ∨ C 1 = (R : ℤ)+1
  · exact h1 R T hR hT hspace hexp (C 1) (S 1) hs (bound 1) works
  · obtain ⟨hz,hp,hm⟩ := orig.resolve_left hs
    have hit := h2 R T hR hT hspace hexp (C 1) hp hm hs
    rw [hz] at works
    exact hit works

end OMA.R_oeis_a262922_R2_H2_R1
