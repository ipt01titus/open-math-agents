import OMAReductions.R_oeis_a262922_R2

/-!
For a fixed offset and period, extrapolate the affine lanes to modulus one.
There are at most four signed ordinary values, or a bounded positive reset
value with zero increment. Every later pair is computed deterministically.
The finite tests include closure, an actual flat class, and the fixed-gcd
congruences. For every odd offset, the initial normalized slope has odd denominator.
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

-- The dyadic parity mechanism follows @FelixDou's observations. The finite
-- closure below treats the small even denominators at every odd offset.
private theorem not_prop {v : ℤ} {x : ℚ} {m : ℕ}
    (hm : 0 < m) (large : m < x.den) : (v : ℚ) ≠ x*m := by
  intro eq
  have hx : x = (v : ℚ)/m := (eq_div_iff (by exact_mod_cast hm.ne' : (m:ℚ) ≠ 0)).2 eq.symm
  have dvd := Rat.den_dvd v (m : ℤ)
  rw [Rat.divInt_eq_div] at dvd
  push_cast at dvd
  rw [← hx] at dvd
  have := Nat.le_of_dvd hm (Int.natCast_dvd_natCast.mp dvd)
  omega

private theorem div_double {y x : ℚ} {g : ℕ} (h : y*g=x)
    (even : 2 ∣ x.den) (ge : 2 ∣ g) : 2*x.den ≤ y.den := by
  have dvd : x.den ∣ y.den := by simpa [←h] using Rat.mul_den_dvd y (g : ℚ)
  have ey := even.trans dvd
  have he := Rat.mul_den y (g : ℚ)
  rw [h] at he
  simp only [Rat.num_natCast, Rat.den_natCast, mul_one, Int.natAbs_mul, Int.natAbs_natCast] at he
  have two : 2 ∣ (y.num.natAbs*g).gcd y.den :=
    Nat.dvd_gcd (ge.trans (dvd_mul_left ..)) ey
  have pos := Nat.gcd_pos_of_pos_right (y.num.natAbs*g) y.den_pos
  have lo := Nat.le_of_dvd pos two
  have le := Nat.div_mul_le_self y.den ((y.num.natAbs*g).gcd y.den)
  rw [← he] at le
  exact (Nat.mul_le_mul_right x.den lo).trans (by simpa [Nat.mul_comm] using le)

private theorem next_dvd {R : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ} (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m)
    {m : ℕ} (hm : 0 < m) (large : m < (s m).den) : (s m).den ∣ (s (m+1)).den := by
  have h := law m hm
  dsimp only at h
  rw [if_neg (not_prop hm large)] at h
  split at h
  · rw [h.2, Rat.add_ofNat_den]
  · simpa [← h.2] using Rat.mul_den_dvd (s (m+1)) (((b m).gcd (m : ℤ)) : ℚ)

private theorem carry {R : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ} (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m)
    {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (safe : j ≤ (s i).den) :
    (s i).den ∣ (s j).den := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j hj ih =>
    have hd := ih (by omega)
    have hl := Nat.le_of_dvd (s j).den_pos hd
    exact hd.trans (next_dvd law (by omega) (by omega))

private theorem even_gcd {z : ℤ} {m : ℕ} (hz : 2 ∣ z) (hm : 2 ∣ m) :
    2 ∣ z.gcd (m : ℤ) := Int.dvd_gcd hz (by exact_mod_cast hm)

private theorem even_cast_of_div {v w : ℤ} {g m : ℕ}
    (he : 2 ∣ v) (hm : m%2=1) (hg : g ∣ m) (hv : w*(g : ℤ)=v) : 2 ∣ w := by
  have odd : g%2=1 := by
    by_contra! h
    have d : 2 ∣ g := by omega
    have := d.trans hg
    omega
  have eq := congrArg (fun z : ℤ => z%2) hv
  change (w*(g : ℤ))%2=v%2 at eq
  rw [Int.mul_emod] at eq
  have hcast : (g : ℤ)%2=1 := by exact_mod_cast odd
  rw [hcast,mul_one, Int.emod_emod] at eq
  omega

private theorem double_window {R : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ} (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m)
    (odd : R%2=1) {M k : ℕ} (hm : M=2^k) (hk : 0 < k)
    (large : M+2 < (s M).den) (e : 2 ∣ (s M).den) :
    2*(s M).den ≤ (s (M+3)).den ∧ 2 ∣ (s (M+3)).den := by
  have mp : 0 < M := hm ▸ pow_pos (by decide) _
  have em : 2 ∣ M := hm ▸ dvd_pow_self 2 hk.ne'
  have allD (i : ℕ) (hi : i ≤ 3) : (s M).den ∣ (s (M+i)).den :=
    carry law mp (by omega) (by omega)
  have safe (i : ℕ) (hi : i ≤ 2) : M+i < (s (M+i)).den := by
    have := Nat.le_of_dvd (s (M+i)).den_pos (allD i (by omega)); omega
  have forced : ∃ i ≤ 2, 2 ∣ (b (M+i)).gcd ((M+i : ℕ) : ℤ) := by
    by_cases h : 2 ∣ b M
    · exact ⟨0,by decide,by simpa using even_gcd h em⟩
    · have hnat : ¬ 2 ∣ (b M).natAbs := by
        intro hh
        exact h (Int.natCast_dvd.mpr hh)
      have cp : (b M).natAbs.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      have g1 : (b M).gcd (M : ℤ) = 1 := by
        change (b M).natAbs.gcd ((M : ℤ).natAbs) = 1
        rw [Int.natAbs_natCast,hm]
        simpa [←hm] using cp.pow_right k
      have l := law M mp
      dsimp only at l
      rw [if_neg (not_prop mp (by omega)),if_pos g1] at l
      have even1 : 2 ∣ b (M+1) := by rw [l.1]; omega
      have z := law (M+1) (by omega)
      dsimp only at z
      rw [if_neg (not_prop (by omega) (safe 1 (by decide)))] at z
      have even2 : 2 ∣ b (M+2) := by
        split at z
        · rw [show M+2=M+1+1 by omega,z.1]
          omega
        · exact even_cast_of_div even1 (by omega : (M+1)%2=1)
            (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)) z.1
      exact ⟨2,le_rfl, even_gcd even2 (by omega)⟩
  obtain ⟨i,hi,hg⟩ := forced
  have l := law (M+i) (by omega)
  dsimp only at l
  have ng : (b (M+i)).gcd ((M+i : ℕ) : ℤ) ≠ 1 := by omega
  rw [if_neg (not_prop (by omega) (safe i hi)),if_neg ng] at l
  have d := allD i (by omega)
  have dbl := div_double l.2 (e.trans d) hg
  have lo := Nat.le_of_dvd (s (M+i)).den_pos d
  have hd := carry law (i:=M+i+1) (j:=M+3) (by omega) (by omega) (by omega)
  have up := Nat.le_of_dvd (s (M+3)).den_pos hd
  exact ⟨by omega,e.trans (allD 3 le_rfl)⟩

private theorem dyadic_escape {R T : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ}
    (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m) (odd : R%2=1) (cap : ∀ i ≥ 1, (s i).den ≤ T)
    {i k : ℕ} (hi : 0 < i) (hk : 0 < k) (start : i ≤ 2^k)
    (large : 2^k+2 < (s i).den) (even : 2 ∣ (s i).den) : False := by
  have init := carry law hi start (by omega)
  have lo := Nat.le_of_dvd (s (2^k)).den_pos init
  have init' : ∃ j > 0, 2^j+2 < (s (2^j)).den ∧ 2 ∣ (s (2^j)).den :=
    ⟨k,hk,by omega,even.trans init⟩
  have advance (j : ℕ) (hj : 0 < j) (h : 2^j+2 < (s (2^j)).den) (e : 2 ∣ (s (2^j)).den) :
      ∃ l > j, 2^l+2 < (s (2^l)).den ∧ 2 ∣ (s (2^l)).den := by
    obtain ⟨dbl,ev⟩ := double_window law odd rfl hj h e
    by_cases one : j=1
    · subst j
      norm_num only [pow_one] at h e dbl ev
      have ge : 6 ≤ (s 2).den := by omega
      have hd := carry law (i:=5) (j:=8) (by decide) (by decide) (by omega)
      have hl := Nat.le_of_dvd (s 8).den_pos hd
      exact ⟨3,by decide,by norm_num; omega,ev.trans hd⟩
    · have f : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ j)
      have eq : 2^(j+1) = 2^j*2 := pow_succ _ _
      have hd := carry law (i:=2^j+3) (j:=2^(j+1)) (by omega) (by omega) (by omega)
      have hl := Nat.le_of_dvd (s (2^(j+1))).den_pos hd
      exact ⟨j+1,by omega,by omega,ev.trans hd⟩
  have arb (n : ℕ) : ∃ j ≥ n, 0 < j ∧ 2^j+2 < (s (2^j)).den ∧ 2 ∣ (s (2^j)).den := by
    induction n with
    | zero => obtain ⟨j,hj,h,e⟩ := init'; exact ⟨j,by omega,hj,h,e⟩
    | succ n ih =>
      obtain ⟨j,hjn,hj,h,e⟩ := ih
      obtain ⟨l,hl,hh,ee⟩ := advance j hj h e
      exact ⟨l,by omega,by omega,hh,ee⟩
  obtain ⟨j,hj,_,hh,_⟩ := arb T
  have p := Nat.lt_two_pow_self (n:=j)
  have := cap (2^j) (Nat.one_le_pow _ _ (by decide))
  omega

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_origin {R T : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ} (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m)
    (hr : 4 ≤ R) (odd : R%2=1)
    (rangeS : ∀ i ≥ 1, 0 ≤ s i ∧ s i ≤ 6)
    (cap : ∀ i ≥ 1, (s i).den ≤ T)
    (seed : b 1 = -1 ∨ b 1 = 1 ∨ b 1 = (R : ℤ)-1 ∨ b 1 = (R : ℤ)+1) :
    Odd (s 1).den := by
  -- Only windows needed by the two finite certificates are tested.
  -- Each test is independently justified by dyadic_escape.
  let cut (m : ℕ) (x : ℚ) : Bool := decide (6 < x) ||
    ((x.den%2 == 0) && (List.range 8).any (fun k => decide (0<k ∧ m ≤ 2^k ∧ 2^k+2 < x.den)))
  have live (m : ℕ) (hm : 0 < m) : cut m (s m) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    simp only [cut,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,List.any_eq_true] at ht
    rcases ht with h | ⟨he,k,_,hk,hp,hd⟩
    · exact (not_lt_of_ge (rangeS m hm).2) h
    · exact dyadic_escape law odd cap hm hk hp hd (by omega)

  -- At offsets 5,7,...,29 the signed value and slope are known exactly.
  let exactCheck : ℕ → ℕ → ℕ → ℤ → ℚ → Bool :=
    Nat.rec (fun _ _ _ _ => false) (fun _ prev R m v x =>
      cut m x || (
        let z : ℤ × ℚ := if (v : ℚ) = x*m then (x.num, 0)
          else let g := v.gcd (m : ℤ)
               if g=1 then (v+m+R, x+1) else (v/(g : ℤ), x/g)
        prev R (m+1) z.1 z.2))
  have exactSound (k m : ℕ) (hm : 0 < m) : exactCheck k R m (b m) (s m) = false := by
    induction k generalizing m with
    | zero => rfl
    | succ k ih =>
      change (cut m (s m) || _) = false
      rw [live m hm,Bool.false_or]
      have h := law m hm
      dsimp only at h
      by_cases hp : (b m : ℚ) = s m*m
      · rw [if_pos hp] at h ⊢
        simpa only [h.1,h.2] using ih (m+1) (by omega)
      · rw [if_neg hp] at h ⊢
        dsimp only
        by_cases hg : (b m).gcd (m : ℤ)=1
        · rw [if_pos hg] at h ⊢
          rw [← h.1, ← h.2]
          exact ih (m+1) (by omega)
        · rw [if_neg hg] at h ⊢
          have pos : 0 < (b m).gcd (m : ℤ) := by
            change 0 < (b m).natAbs.gcd (m : ℤ).natAbs
            simpa using Nat.gcd_pos_of_pos_right (b m).natAbs hm
          have bg : b (m+1) = b m / (((b m).gcd (m:ℤ)):ℤ) := by
            exact (Int.ediv_eq_of_eq_mul_left (show (((b m).gcd (m:ℤ)):ℤ) ≠ 0 by exact_mod_cast pos.ne') h.1.symm).symm
          have sg : s (m+1) = s m / (((b m).gcd (m:ℤ)):ℚ) :=
            (eq_div_iff (by exact_mod_cast pos.ne')).2 h.2
          rw [← bg,← sg]
          exact ih (m+1) (by omega)

  let seedAt (R j : ℕ) : ℤ := if j=0 then -1 else if j=1 then 1
    else if j=2 then (R:ℤ)-1 else (R:ℤ)+1
  have smallTable : (List.range 13).all (fun r => (List.range 12).all (fun n =>
      (List.range 2).all (fun d => (List.range 4).all (fun j =>
        exactCheck 32 (5+2*r) 1 (seedAt (5+2*r) j)
          (((2*n+1 : ℕ):ℚ)/((2+2*d : ℕ):ℚ)))))) = true := by decide +kernel

  -- A lower bound on the signed value suffices at large offsets. The parity
  -- flag is exact; an even divisor allows either parity for its quotient.
  let coarse : ℕ → ℕ → ℤ → ℤ → ℚ → Bool :=
    Nat.rec (fun _ _ _ _ => false) (fun _ prev m lo t x =>
      cut m x || (
        let z := x*m
        !(decide (z.den=1 ∧ (lo:ℚ) ≤ z ∧ z.num%2=t)) &&
        (List.range m).all (fun i =>
          let g := i+1
          if m%g=0 ∧ ((m%2=0 ∧ t=0) ↔ g%2=0) then
            let out : List (ℤ × ℤ × ℚ) :=
              if g=1 then [(lo+m+31,(t+m+1)%2,x+1)]
              else if g%2=0 then [(lo/(g:ℤ),0,x/g),(lo/(g:ℤ),1,x/g)]
              else [(lo/(g:ℤ),t,x/g)]
            out.all (fun z => prev (m+1) z.1 z.2.1 z.2.2)
          else true)))
  have coarseSound (hR : 31 ≤ R) (k m : ℕ) (hm : 0 < m) (lo : ℤ) (low : lo ≤ b m) :
      coarse k m lo ((b m)%2) (s m) = false := by
    induction k generalizing m lo with
    | zero => rfl
    | succ k ih =>
      change (cut m (s m) || _) = false
      rw [live m hm,Bool.false_or]
      dsimp only
      apply Bool.eq_false_iff.mpr
      intro hx
      simp only [Bool.and_eq_true] at hx
      obtain ⟨deny,options⟩ := hx
      by_cases prop : (b m : ℚ) = s m*m
      · rw [← prop] at deny
        simp [low] at deny
      let g := (b m).gcd (m:ℤ)
      have hd : g ∣ m := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
      have pos : 0 < g := by
        change 0 < (b m).natAbs.gcd (m : ℤ).natAbs
        simpa using Nat.gcd_pos_of_pos_right (b m).natAbs hm
      have le := Nat.le_of_dvd hm hd
      have gpar : (m%2=0 ∧ (b m)%2=0) ↔ g%2=0 := by
        constructor
        · rintro ⟨h0,h1⟩
          have d : 2 ∣ g := even_gcd (by omega : 2 ∣ b m) (by omega : 2 ∣ m)
          omega
        · intro h
          have de : 2 ∣ g := by omega
          have d1 := de.trans hd
          have dz : (2 : ℤ) ∣ g := by exact_mod_cast de
          have d2 := dz.trans (Int.gcd_dvd_left _ _ : (g : ℤ) ∣ b m)
          omega
      have branch := List.all_eq_true.mp options (g-1) (List.mem_range.mpr (by omega))
      rw [show g-1+1=g by omega,if_pos ⟨Nat.mod_eq_zero_of_dvd hd,gpar⟩] at branch
      have h := law m hm
      dsimp only at h
      rw [if_neg prop] at h
      by_cases hg : g=1
      · rw [if_pos hg] at h branch
        simp only [List.all_cons,List.all_nil,Bool.and_true] at branch
        have parity : (b (m+1))%2=((b m)%2+m+1)%2 := by rw [h.1]; omega
        have next := ih (m+1) (by omega) (lo+m+31) (by rw [h.1]; omega)
        rw [parity,h.2] at next
        exact Bool.noConfusion (next.symm.trans branch)
      · rw [if_neg hg] at h branch
        have nz : (g:ℤ) ≠ 0 := by exact_mod_cast pos.ne'
        have vl : lo/(g:ℤ) ≤ b (m+1) := by
          have he : b (m+1)*(g:ℤ) = b m := h.1
          rw [← he] at low
          simpa only [Int.mul_ediv_cancel _ nz] using Int.ediv_le_ediv (show (0:ℤ) < g by exact_mod_cast pos) low
        have eqs : s (m+1)=s m/(g:ℚ) := (eq_div_iff (by exact_mod_cast pos.ne')).2 h.2
        have next := ih (m+1) (by omega) (lo/(g:ℤ)) vl
        rw [eqs] at next
        by_cases eg : g%2=0
        · rw [if_pos eg] at branch
          simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at branch
          obtain ⟨a,c⟩ := branch
          rcases (show (b (m+1))%2=0 ∨ (b (m+1))%2=1 by omega) with hh|hh
          · rw [hh] at next; exact Bool.noConfusion (next.symm.trans a)
          · rw [hh] at next; exact Bool.noConfusion (next.symm.trans c)
        · rw [if_neg eg] at branch
          simp only [List.all_cons,List.all_nil,Bool.and_true] at branch
          have oddg : (g:ℤ)%2=1 := by exact_mod_cast (show g%2=1 by omega)
          have vmod := congrArg (fun z : ℤ => z%2) h.1
          change (b (m+1)*(g:ℤ))%2=(b m)%2 at vmod
          rw [Int.mul_emod,oddg,mul_one,Int.emod_emod] at vmod
          rw [vmod] at next
          exact Bool.noConfusion (next.symm.trans branch)
  -- The lower bound -1 and the two parities cover all four signed seeds.
  have largeTable : (List.range 12).all (fun n => (List.range 2).all (fun d =>
      (List.range 2).all (fun t => coarse 25 1 (-1) t
        (((2*n+1 : ℕ):ℚ)/((2+2*d : ℕ):ℚ))))) = true := by decide +kernel

  by_contra no
  have even : 2 ∣ (s 1).den := by have h : ¬ (s 1).den % 2 = 1 := fun hh => no (Nat.odd_iff.mpr hh); omega
  have tiny : (s 1).den ≤ 4 := by
    by_contra! h
    exact dyadic_escape law odd cap (i:=1) (k:=1) (by decide) (by decide) (by decide) (by simpa using h) even
  have denpos := (s 1).den_pos
  obtain ⟨d,hd⟩ : ∃ d : Fin 2, (s 1).den=2+2*d.val := by
    rcases (show (s 1).den=2 ∨ (s 1).den=4 by omega) with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  have xr := rangeS 1 (by decide)
  have nx := (s 1).num_div_den
  have dq : (0 : ℚ) < (s 1).den := by exact_mod_cast (s 1).den_pos
  have mulx : ((s 1).num : ℚ) = (s 1)*(s 1).den := (div_eq_iff dq.ne').mp nx
  have xlo : 0 ≤ (s 1).num := by exact_mod_cast (show (0:ℚ) ≤ (s 1).num by rw [mulx]; exact mul_nonneg xr.1 dq.le)
  have xhi : (s 1).num ≤ 6*((s 1).den:ℤ) := by
    exact_mod_cast (show ((s 1).num : ℚ) ≤ 6*(s 1).den by rw [mulx]; exact mul_le_mul_of_nonneg_right xr.2 dq.le)
  have exn : ¬ 2 ∣ (s 1).num.natAbs := by
    intro h
    have := Nat.dvd_gcd h even
    rw [(s 1).reduced] at this
    omega
  have absEq := Int.natAbs_of_nonneg xlo
  obtain ⟨n,hn⟩ : ∃ n : Fin 12, (s 1).num.natAbs=2*n.val+1 := by
    have dh : (s 1).den ≤ 4 := tiny
    refine ⟨⟨(s 1).num.natAbs/2, by omega⟩,?_⟩
    change (s 1).num.natAbs = 2*((s 1).num.natAbs/2)+1
    omega
  have form : (s 1) = ((2*n.val+1 : ℕ):ℚ)/((2+2*d.val : ℕ):ℚ) := by
    rw [←hn,←hd]
    have hn' : ((s 1).num.natAbs:ℚ) = (s 1).num := by rw [← Int.cast_natCast,absEq]
    rw [hn',nx]
  by_cases small : R < 31
  · obtain ⟨r,rr⟩ : ∃ r : Fin 13, R=5+2*r.val := by
      refine ⟨⟨(R-5)/2,by omega⟩,?_⟩
      change R=5+2*((R-5)/2)
      omega
    obtain ⟨j,hj⟩ : ∃ j : Fin 4, b 1 = seedAt R j.val := by
      rcases seed with hh|hh|hh|hh
      · exact ⟨0,hh⟩
      · exact ⟨1,hh⟩
      · exact ⟨2,hh⟩
      · exact ⟨3,hh⟩
    have atR := List.all_eq_true.mp smallTable r.val (List.mem_range.mpr r.isLt)
    have atN := List.all_eq_true.mp atR n.val (List.mem_range.mpr n.isLt)
    have atD := List.all_eq_true.mp atN d.val (List.mem_range.mpr d.isLt)
    have val := List.all_eq_true.mp atD j.val (List.mem_range.mpr j.isLt)
    change exactCheck 32 (5+2*r.val) 1 (seedAt (5+2*r.val) j.val) _ = true at val
    rw [←rr,←hj,←form] at val
    have bad := exactSound 32 1 (by decide)
    rw [bad] at val
    contradiction
  · have low : -1 ≤ b 1 := by rcases seed with h|h|h|h <;> omega
    obtain ⟨t,ht⟩ : ∃ t : Fin 2, (b 1)%2=(t.val:ℤ) := by
      rcases (show (b 1)%2=0 ∨ (b 1)%2=1 by omega) with h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    have atN := List.all_eq_true.mp largeTable n.val (List.mem_range.mpr n.isLt)
    have atD := List.all_eq_true.mp atN d.val (List.mem_range.mpr d.isLt)
    have val := List.all_eq_true.mp atD t.val (List.mem_range.mpr t.isLt)
    change coarse 25 1 (-1) t.val _ = true at val
    rw [←ht,←form] at val
    have bad := coarseSound (by omega) 25 1 (by decide) (-1) low
    rw [bad] at val
    contradiction


private theorem normalized_walk {R T : ℕ} (hT : 0 < T) (C : ℕ → ℤ) (S : ℕ → ℕ)
    (edge : ∀ j : ℕ,
      (C j*T = (S j : ℤ)*j ∧ S (j+1) = 0 ∧ 0 < C (j+1) ∧
        C (j+1)*((S j).gcd T : ℤ) = S j ∧ C (j+1) ≤ S j) ∨
      (C j*T ≠ (S j : ℤ)*j ∧ ∃ g : ℕ, 0 < g ∧
        (∀ i : ℤ, (C j+i*S j).gcd ((j : ℤ)+i*T) = g) ∧
        ((g = 1 ∧ S (j+1) = S j+T ∧ C (j+1) = C j+j+R) ∨
         (2 ≤ g ∧ S (j+1)*g = S j ∧ C (j+1)*g = C j)))) :
    let s (m : ℕ) := (S m : ℚ)/T
    ∀ m : ℕ, 0 < m →
      let g := (C m).gcd (m : ℤ)
      if (C m : ℚ) = s m * m then C (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then C (m+1) = C m + m + R ∧ s (m+1) = s m+1
      else C (m+1) * (g : ℤ) = C m ∧ s (m+1)*(g : ℚ) = s m := by
  dsimp only
  intro m _
  have nz : (T : ℚ) ≠ 0 := by exact_mod_cast hT.ne'
  have test : ((C m : ℚ) = (S m : ℚ)/T*m) ↔ C m*T = (S m : ℤ)*m := by
    rw [div_mul_eq_mul_div, eq_div_iff nz]
    exact_mod_cast Iff.rfl
  rcases edge m with ⟨eq,hz,_,prod,_⟩ | ⟨neq,g,_,hw,ops⟩
  · rw [if_pos (test.mpr eq),hz]
    refine ⟨?_,by simp⟩
    have form : (S m : ℚ)/T = mkRat (S m) T := by rw [Rat.mkRat_eq_div]; simp
    rw [form,Rat.num_mkRat,if_neg hT.ne',Int.natAbs_natCast,Nat.gcd_comm]
    have pos := Nat.gcd_pos_of_pos_right (S m) hT
    exact (Int.ediv_eq_of_eq_mul_left (by exact_mod_cast pos.ne') prod.symm).symm
  · have ge := hw 0
    simp only [zero_mul,add_zero] at ge
    rw [if_neg (fun e => neq (test.mp e)),ge]
    rcases ops with ⟨hg,hs,hc⟩ | ⟨hg,hs,hc⟩
    · rw [if_pos hg,hs]
      exact ⟨hc,by push_cast; field_simp⟩
    · rw [if_neg (by omega : g ≠ 1)]
      refine ⟨hc,?_⟩
      rw [div_mul_eq_mul_div, ←Nat.cast_mul,hs]

private theorem normalized_cap {T S : ℕ} (hT : 0 < T) : ((S:ℚ)/T).den ≤ T := by
  have dvd := Rat.den_dvd (S:ℤ) (T:ℤ)
  rw [Rat.divInt_eq_div] at dvd
  push_cast at dvd
  exact Nat.le_of_dvd hT (Int.natCast_dvd_natCast.mp dvd)

/-- Ordinary-origin seeds. At odd offsets the reduced initial slope has odd denominator. -/
def H1 : Prop :=
  ∀ R T : ℕ, 4 ≤ R → 0 < T → R+3 ≤ T → 2^R ≤ 24576*T →
  ∀ (v : ℤ) (s : ℕ), (v = -1 ∨ v = 1 ∨ v = (R : ℤ)-1 ∨ v = (R : ℤ)+1) → s ≤ 6*T →
  (R%2=1 → Odd ((s:ℚ)/T).den) →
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
  · apply h1 R T hR hT hspace hexp (C 1) (S 1) hs (bound 1) _ works
    intro odd
    apply odd_origin (T:=T) (b:=C) (s:=fun j => (S j:ℚ)/T)
      (normalized_walk hT C S edge) hR odd _ _ hs
    · intro j _
      refine ⟨by positivity, (div_le_iff₀ (by exact_mod_cast hT)).2 ?_⟩
      exact_mod_cast bound j
    · intro j _
      exact normalized_cap hT
  · obtain ⟨hz,hp,hm⟩ := orig.resolve_left hs
    have hit := h2 R T hR hT hspace hexp (C 1) hp hm hs
    rw [hz] at works
    exact hit works

end OMA.R_oeis_a262922_R2_H2_R1
