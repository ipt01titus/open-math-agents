import CollatzSimultaneous

/-! Uniform first visits to prescribed targets under the ordinary Collatz map. -/
namespace CollatzTargets
open CollatzClockObstruction CollatzRefinement

def FirstAt (b j n : ℕ) : Prop :=
  ordinary^[j] n=b ∧ ∀ u<j, ordinary^[u] n≠b

theorem odds_lift (t : ℕ) (x d : ℤ) :
    odds t (x+2^t*d)=odds t x := by
  have eq := lift_orbit t (x+2^t*d) 1
  rw [show x+2^t*d+2^t*1=x+2^t*(d+1) by ring,lift_orbit t x (d+1),lift_orbit t x d] at eq
  apply (pow_right_strictMono₀ (by decide : (1:ℤ)<3)).injective
  change (3:ℤ)^(odds t (x+2^t*d))=3^(odds t x)
  linear_combination -eq

/-- A common ordinary clock realizes the entire affine lift. -/
private theorem ordinary_lift (B n d : ℕ) :
    (ordinary^[B+odds B n] (n+2^B*d) : ℤ)=orbit B n+3^(odds B n)*(d:ℤ) := by
  have h := ordinary_clock B (n+2^B*d)
  push_cast at h
  rw [odds_lift,lift_orbit] at h
  exact h

private theorem two_partner (y : ℕ) : ordinary^[2] (6*y+1)=9*y+2 := by
  have hodd : ¬ Even (6*y+1) := by rw [Nat.even_iff]; omega
  have heven : Even (3*(6*y+1)+1) := Nat.even_iff.mpr (by omega)
  change ordinary (ordinary (6*y+1))=_
  simp [ordinary,hodd,heven]; omega

/-- A whole progression of paired blocks has one affine endpoint at a
single ordinary clock. Its slope is a power of three. -/
theorem block_line (k h a : ℕ) :
    ∃ B p u v : ℕ, h≤B ∧ 0<u ∧ u%3=2 ∧ u ≡ a [MOD 2^h] ∧
      ∀ d i : ℕ, i<k →
        let y := u+2^B*d+i
        ordinary^[B+p] y=2^v+3^p*d ∧ ordinary^[B+p] (6*y+1)=2^v+3^p*d := by
  let fs : List (ℕ × ℤ) := (List.range k).flatMap (fun (i : ℕ) => [(0,(i:ℤ)),(2,9*(i:ℤ)+2)])
  obtain ⟨B,hB,all⟩ := balanced_powers_with_length fs h (a:ℤ)
  obtain ⟨x,v,hx,hu,hc,_,_,terms⟩ := all 1
  let u := x.toNat
  have hcast : (u:ℤ)=x := Int.toNat_of_nonneg (by omega)
  rw [← hcast] at hx hu hc terms
  let p := odds B u
  refine ⟨B,p,u,v,hB,by omega,by exact_mod_cast hu,?_,fun d i hi => ?_⟩
  · unfold Int.ModEq at hc
    unfold Nat.ModEq
    exact_mod_cast hc
  · have hm : i ∈ List.range k := List.mem_range.mpr hi
    obtain ⟨l,pl⟩ := terms (0,i) (List.mem_flatMap.mpr ⟨i,hm,by simp⟩)
    obtain ⟨r,pr⟩ := terms (2,9*(i:ℤ)+2) (List.mem_flatMap.mpr ⟨i,hm,by simp⟩)
    let w := u+i
    let z := 9*w+2
    have hz : (z:ℤ)=9*(u:ℤ)+(9*(i:ℤ)+2) := by dsimp [z,w]; ring
    have hl : orbit B (w:ℤ)=2^v := by simpa [w] using l
    have hr : orbit B (z:ℤ)=2^v := by rw [hz]; exact r
    have hp : odds B w=p := by simpa [p,w] using pl.symm
    have hq : p=odds B z+2 := by rw [hz]; exact pr
    have left := ordinary_lift B w d
    rw [hl,hp] at left
    have right := ordinary_lift B z (9*d)
    rw [hr] at right
    let y := u+2^B*d+i
    have hy : y=w+2^B*d := by dsimp [y,w]; ring
    change ordinary^[B+p] y=_ ∧ ordinary^[B+p] (6*y+1)=_
    refine ⟨by rw [hy]; exact_mod_cast left,?_⟩
    rw [show B+p=(B+odds B z)+2 by omega,Function.iterate_add_apply,two_partner,
      show 9*y+2=z+2^B*(9*d) by dsimp [y,z,w]; ring,hq,pow_add]
    have rr : ordinary^[B+odds B z] (z+2^B*(9*d))=2^v+3^(odds B z)*(9*d) := by
      exact_mod_cast right
    rw [rr]; ring

/-- A full period of powers of two modulo 3^(p+1). -/
theorem period (p : ℕ) : (2:ℕ)^(2*3^p) ≡ 1 [MOD 3^(p+1)] := by
  obtain ⟨w,_,hw⟩ := four_period p
  have hz : (2:ℤ)^(2*3^p) ≡ 1 [ZMOD 3^(p+1)] := by
    rw [pow_mul]; exact (Int.modEq_iff_add_fac.mpr ⟨w,hw⟩).symm
  unfold Int.ModEq at hz
  unfold Nat.ModEq
  exact_mod_cast hz

private theorem reduce_exp (p j : ℕ) :
    (2:ℕ)^j ≡ 2^(j%(2*3^p)) [MOD 3^(p+1)] := by
  let P := 2*3^p
  have he : j=j%P+P*(j/P) := (Nat.mod_add_div j P).symm
  calc
    (2:ℕ)^j = 2^(j%P)*((2:ℕ)^P)^(j/P) := by rw [← pow_mul,← pow_add,← he]
    _ ≡ 2^(j%P) [MOD 3^(p+1)] := by
      simpa only [one_pow,mul_one] using ((period p).pow (j/P)).mul_left (2^(j%P))

/-- Each unit target b admits a lift within one explicit period above N. -/
theorem bounded_lift (p v N b : ℕ) (hb : b%3≠0) :
    ∃ e : ℕ, N≤e ∧ e<N+2*3^p ∧ b*2^e ≡ 2^v [MOD 3^(p+1)] := by
  let P := 2*3^p
  have hP : 0<P := by dsimp [P]; positivity
  obtain ⟨j,_,z,hj⟩ := ternary_lift p 0 (b:ℤ) (by exact_mod_cast hb)
  have hjz : (2:ℤ)^j ≡ (b:ℤ) [ZMOD 3^(p+1)] := (Int.modEq_iff_add_fac.mpr ⟨z,hj⟩).symm
  have hn : (2:ℕ)^j ≡ b [MOD 3^(p+1)] := by
    unfold Int.ModEq at hjz
    unfold Nat.ModEq
    exact_mod_cast hjz
  let gap := (v%P+P)-((j+N)%P)
  have hsmall : (j+N)%P<P := Nat.mod_lt _ hP
  have hgap : (j+N)%P+gap=v%P+P := by dsimp [gap]; omega
  let e := N+gap%P
  have he : (j+e)%P=v%P := by
    change (j+(N+gap%P))%P=v%P
    rw [← Nat.add_assoc,Nat.add_mod_mod,← Nat.mod_add_mod,hgap,Nat.add_mod_right,Nat.mod_mod]
  refine ⟨e,by dsimp [e]; omega,by have := Nat.mod_lt gap hP; change N+gap%P<N+P; omega,?_⟩
  calc
    b*2^e ≡ 2^j*2^e [MOD 3^(p+1)] := hn.symm.mul_right _
    _ = 2^(j+e) := (pow_add _ _ _).symm
    _ ≡ 2^((j+e)%P) [MOD 3^(p+1)] := reduce_exp _ _
    _ = 2^(v%P) := by rw [he]
    _ ≡ 2^v [MOD 3^(p+1)] := (reduce_exp _ _).symm

theorem before_lower (j n : ℕ) : n≤2^j*ordinary^[j] n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have h : n≤2*ordinary n := by
      unfold ordinary
      split
      · rename_i he; have := Nat.even_iff.mp he; omega
      · omega
    rw [Function.iterate_succ_apply,pow_succ]
    calc
      n ≤ 2*ordinary n := h
      _ ≤ 2*(2^j*ordinary^[j] (ordinary n)) := Nat.mul_le_mul_left 2 (ih _)
      _ = _ := by ring

private theorem target_down (t e b : ℕ) (ht : t≤e) :
    ordinary^[t] (2^e*b)=2^(e-t)*b := by
  induction t generalizing e with
  | zero => simp
  | succ t ih =>
    cases e with
    | zero => omega
    | succ e =>
      have he : ordinary (2^(e+1)*b)=2^e*b := by
        rw [show (2:ℕ)^(e+1)*b=(2^e*b)*2 by ring]; simp [ordinary]
      rw [Function.iterate_succ_apply,he,ih e (by omega),Nat.succ_sub_succ_eq_sub]

private theorem first_from_high {n J e b : ℕ} (hb : 0<b) (hn : 2^J*b<n)
    (meet : ordinary^[J] n=2^e*b) : FirstAt b (J+e) n := by
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,meet,target_down _ _ _ le_rfl]; simp
  · intro j hj hit
    by_cases h : j≤J
    · have hsmall := before_lower j n
      rw [hit] at hsmall
      have hpow : (2:ℕ)^j≤2^J := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).monotone h
      exact (not_lt_of_ge (hsmall.trans (Nat.mul_le_mul_right b hpow))) hn
    · rw [show j=(j-J)+J by omega,Function.iterate_add_apply,meet,target_down _ _ _ (by omega)] at hit
      have hp : (1:ℕ)<2^(e-(j-J)) := one_lt_pow₀ (by decide) (by omega)
      have := Nat.mul_lt_mul_of_pos_right hp hb
      omega

/-- Uniform in the prescribed target. The lower bound R*b can be
specified before the time budget L is chosen. -/
theorem uniform_target_blocks (k h a R : ℕ) :
    ∃ L : ℕ, ∀ b : ℕ, 0<b → b%3≠0 → ∃ n j : ℕ,
      R*b≤n ∧ 0<n ∧ j≤L ∧ n ≡ a [MOD 2^h] ∧ n%3=2 ∧
        ∀ i : ℕ, i<k → FirstAt b j (n+i) ∧ FirstAt b j (6*(n+i)+1) := by
  obtain ⟨B,p,u,v,hB,hu,hu3,hclass,line⟩ := block_line k h a
  let J := B+p
  let F := R+2^J+1
  let N := 2^v+3^p*F
  let P := 2*3^p
  refine ⟨J+N+P,fun b hb hb3 => ?_⟩
  obtain ⟨e,he,he',hc⟩ := bounded_lift p v N b hb3
  have huge : 2^v+3^p*(F*b)≤b*2^e := by
    have hN : N≤2^e := he.trans (Nat.lt_two_pow_self.le)
    have hmul := Nat.mul_le_mul_left b hN
    have hbase : 2^v≤b*2^v := by simpa using Nat.mul_le_mul_right (2^v) (show 1≤b by omega)
    dsimp [N] at hmul
    nlinarith only [hmul,hbase]
  obtain ⟨d,hd⟩ : ∃ d : ℕ, b*2^e=2^v+3^(p+1)*d := by
    have hge : 2^v≤b*2^e := by omega
    have hout := (Nat.modEq_iff_dvd' hge).mp hc.symm
    obtain ⟨d,h⟩ := hout
    exact ⟨d,by omega⟩
  let D := 3*d
  have htarget : 2^v+3^p*D=2^e*b := by dsimp [D]; linear_combination -hd
  have hlarge : F*b≤D := by
    have hs : 3^p*(F*b)≤3^p*D := by
      rw [Nat.mul_comm b,← htarget] at huge; omega
    exact Nat.le_of_mul_le_mul_left hs (by positivity)
  let n := u+2^B*D
  have hn : D≤n := by
    have hpos : 0<(2:ℕ)^B := by positivity
    have hh := Nat.mul_le_mul_right D (show 1≤2^B by omega)
    dsimp [n]; omega
  have gt : 2^J*b<n := by
    have H := hlarge.trans hn
    dsimp [F] at H
    nlinarith only [H,hb,Nat.zero_le (R*b)]
  have hr : R*b≤n := by
    have H := hlarge.trans hn
    dsimp [F] at H
    nlinarith only [H,Nat.zero_le ((2:ℕ)^J*b),Nat.zero_le b]
  refine ⟨n,J+e,hr,by omega,by dsimp [P] at *; omega,?_,?_,?_⟩
  · have heq : n=u+2^h*(2^(B-h)*D) := by
      change u+2^B*D=_
      rw [← Nat.mul_assoc (2^h) (2^(B-h)) D,← pow_add,show h+(B-h)=B by omega]
    rw [heq]
    exact (by simp [Nat.ModEq] : u+2^h*(2^(B-h)*D) ≡ u [MOD 2^h]).trans hclass
  · have eq : n=u+3*(2^B*d) := by dsimp [n,D]; ring
    rw [eq]; omega
  · intro i hi
    obtain ⟨l,r⟩ := line D i hi
    rw [htarget] at l r
    exact ⟨first_from_high hb (by omega) l,first_from_high hb (by omega) r⟩

/-- If an orbit visits a multiple of three, it has only halved up to that
visit. This describes the entire set of its positive predecessors. -/
theorem predecessors_of_multiple {b n : ℕ} (hb : b%3=0) :
    (∃ j : ℕ, ordinary^[j] n=b) ↔ ∃ j : ℕ, n=2^j*b := by
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j,?_⟩
    induction j generalizing n with
    | zero => exact hj.trans (by simp)
    | succ j ih =>
      rw [Function.iterate_succ_apply] at hj
      have hh := ih hj
      have hm : (2^j*b)%3=0 := by rw [Nat.mul_mod,hb]; simp
      unfold ordinary at hh; split at hh
      · rename_i h; have := Nat.even_iff.mp h
        rw [show (2:ℕ)^(j+1)*b=2*(2^j*b) by ring,← hh]; omega
      · omega
  · rintro ⟨j,rfl⟩
    exact ⟨j,by simpa using target_down j j b le_rfl⟩

theorem no_adjacent_to_multiple {b : ℕ} (hb : b%3=0) (n : ℕ) :
    ¬ ((∃ t : ℕ, ordinary^[t] n=b) ∧ (∃ s : ℕ, ordinary^[s] (n+1)=b)) := by
  rintro ⟨hn,hs⟩
  obtain ⟨i,hi⟩ := (predecessors_of_multiple hb).mp hn
  obtain ⟨j,hj⟩ := (predecessors_of_multiple hb).mp hs
  have h0 : n%3=0 := by rw [hi,Nat.mul_mod,hb]; simp
  have h1 : (n+1)%3=0 := by rw [hj,Nat.mul_mod,hb]; simp
  omega

def Good (n : ℕ) : Prop := ∃ j : ℕ, ordinary^[j] n=1

private theorem good_unit_suffix (n : ℕ) (hn : 0<n) :
    ∃ b : ℕ, 0<b ∧ b%3≠0 ∧ (Good b → Good n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : n%3=0
    · by_cases hev : Even n
      · have ht := Nat.even_iff.mp hev
        obtain ⟨b,hb,hb3,H⟩ := ih (n/2) (by omega) (by omega)
        refine ⟨b,hb,hb3,fun hg => ?_⟩
        obtain ⟨j,hj⟩ := H hg
        exact ⟨j+1,by simpa [Function.iterate_succ_apply,ordinary,hev] using hj⟩
      · refine ⟨3*n+1,by omega,by omega,?_⟩
        rintro ⟨j,hj⟩
        exact ⟨j+1,by simpa [Function.iterate_succ_apply,ordinary,hev] using hj⟩
    · exact ⟨n,hn,h3,id⟩

private theorem good_after {n b : ℕ} (j : ℕ) (h : ordinary^[j] n=b) (hg : Good n) : Good b := by
  obtain ⟨s,hs⟩ := hg
  by_cases hj : j≤s
  · refine ⟨s-j,?_⟩
    have hh : s=(s-j)+j := by omega
    rwa [hh,Function.iterate_add_apply,h] at hs
  · have hh : j=(j-s)+s := by omega
    rw [hh,Function.iterate_add_apply,hs] at h
    have cyc (t : ℕ) : ordinary^[t] 1=1 ∨ ordinary^[t] 1=4 ∨ ordinary^[t] 1=2 := by
      induction t with
      | zero => exact Or.inl rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with H | H | H <;> rw [H] <;> decide
    rcases (h ▸ cyc (j-s)) with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩

/-- It suffices that, eventually, blocks of one fixed length contain one
convergent start or one convergent 6n+1 companion. Only one fixed class
of the block origins modulo a power of two needs to be tested. -/
theorem collatz_iff_bounded_gaps (h a : ℕ) :
    (∀ n : ℕ, 0<n → Good n) ↔
      ∃ k K : ℕ, ∀ n : ℕ, 0<n → K≤n → n ≡ a [MOD 2^h] → n%3=2 →
        ∃ i : ℕ, i<k ∧ (Good (n+i) ∨ Good (6*(n+i)+1)) := by
  constructor
  · intro hg
    exact ⟨1,0,fun n hn _ _ _ => ⟨0,by decide,Or.inl (by simpa using hg n hn)⟩⟩
  · rintro ⟨k,K,hit⟩ n hn
    obtain ⟨b,hb,h3,back⟩ := good_unit_suffix n hn
    obtain ⟨_,make⟩ := uniform_target_blocks k h a K
    obtain ⟨x,j,hK,hx,_,hc,hu,block⟩ := make b hb h3
    have hKb : K≤K*b := by simpa using Nat.mul_le_mul_left K (show 1≤b by omega)
    obtain ⟨i,hi,H⟩ := hit x hx (hKb.trans hK) hc hu
    obtain ⟨l,r⟩ := block i hi
    apply back
    rcases H with hl | hr
    · exact good_after j l.1 hl
    · exact good_after j r.1 hr

end CollatzTargets
