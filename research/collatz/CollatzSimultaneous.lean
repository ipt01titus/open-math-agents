import CollatzRefinement

/-! Simultaneous convergence for selected inputs in every binary class. -/
namespace CollatzRefinement
open CollatzClockObstruction

/-- Each cubing gains exactly one factor of 3. -/
theorem four_period (j : ℕ) :
    ∃ w : ℤ, w%3=1 ∧ (4:ℤ)^(3^j)=1+3^(j+1)*w := by
  induction j with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ j ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨w+3*(3^j*w^2+3^(2*j)*w^3),by omega,?_⟩
    rw [pow_succ 3 j,pow_mul,he,show (3:ℤ)^(2*j)=3^j*3^j by rw [two_mul,pow_add]]
    ring

private theorem linear_power (j d : ℕ) (w : ℤ) :
    ∃ v : ℤ, (1+3^(j+1)*w)^d = 1+3^(j+1)*((d:ℤ)*w+3*v) := by
  induction d with
  | zero => exact ⟨0,by simp⟩
  | succ d ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v+3^j*((d:ℤ)*w+3*v)*w,?_⟩
    rw [pow_succ,hv,Nat.cast_succ]; ring

private theorem unit_two (e : ℕ) : (2:ℤ)^e%3 ≠ 0 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ,Int.mul_emod]; omega

/-- A unit coefficient can correct any one ternary digit. -/
private theorem digit_three (a b : ℤ) (ha : a%3≠0) :
    ∃ d : ℕ, ∃ k : ℤ, b+a*d=3*k := by
  have h1 : (b+a)%3=(b%3+a%3)%3 := Int.add_emod _ _ _
  have h2 : (b+2*a)%3=(b%3+(2*a)%3)%3 := Int.add_emod _ _ _
  have h3 : (2*a)%3=(2*(a%3))%3 := Int.mul_emod _ _ _
  by_cases h : b%3=0
  · exact ⟨0,b/3,by simp; omega⟩
  by_cases h' : (b+a)%3=0
  · exact ⟨1,(b+a)/3,by simp; omega⟩
  have hA : a%3=1 ∨ a%3=2 := by omega
  have hB : b%3=1 ∨ b%3=2 := by omega
  refine ⟨2,(b+2*a)/3,?_⟩
  push_cast
  rcases hA with hA | hA <;> rcases hB with hB | hB <;>
    simp [hA,hB] at h1 h3 <;> simp [h3,hB] at h2 <;> omega

/-- Arbitrarily high powers of 2 attain any unit residue modulo 3^(j+1). -/
theorem ternary_lift (j N : ℕ) (b : ℤ) (hb : b%3≠0) :
    ∃ e : ℕ, N≤e ∧ ∃ v : ℤ, (2:ℤ)^e=b+3^(j+1)*v := by
  induction j with
  | zero =>
    have h : (4:ℤ) ≡ 1 [ZMOD 3] := by decide
    have hu : (2:ℤ)^(2*N)%3=1 := by
      rw [pow_mul]; simpa [Int.ModEq] using h.pow N
    by_cases h1 : b%3=1
    · exact ⟨2*N,by omega,((2:ℤ)^(2*N)-b)/3,by norm_num; omega⟩
    · have h2 : (2:ℤ)^(2*N+1)%3=2 := by rw [pow_succ,Int.mul_emod,hu]; decide
      exact ⟨2*N+1,by omega,((2:ℤ)^(2*N+1)-b)/3,by norm_num; omega⟩
  | succ j ih =>
    obtain ⟨e,he,v,hv⟩ := ih
    obtain ⟨w,hw,hp⟩ := four_period j
    have hunit : ((2:ℤ)^e*w)%3≠0 := by rw [Int.mul_emod,hw]; simpa using unit_two e
    obtain ⟨d,k,hk⟩ := digit_three ((2:ℤ)^e*w) v hunit
    obtain ⟨q,hq⟩ := linear_power j d w
    refine ⟨e+(2*3^j)*d,by omega,k+2^e*q,?_⟩
    rw [pow_add,pow_mul (2:ℤ) (2*3^j) d,pow_mul (2:ℤ) 2 (3^j)]
    change (2:ℤ)^e*((4:ℤ)^(3^j))^d=_
    rw [hp,hq]
    linear_combination hv + (3:ℤ)^(j+1)*hk

private theorem step_unit (x : ℤ) (hx : x%3≠0) : step x%3≠0 := by
  unfold step
  split <;> omega

private theorem orbit_unit (t : ℕ) (x : ℤ) (hx : x%3≠0) : orbit t x%3≠0 := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih => exact ih _ (step_unit _ hx)

/-- Every binary cylinder has arbitrarily large representatives 2 modulo 3. -/
private theorem large_seed (s : ℕ) (a K : ℤ) :
    ∃ j : ℤ, K≤a+2^s*j ∧ (a+2^s*j)%3=2 := by
  let L := (K-a).natAbs
  obtain ⟨d,k,hk⟩ := digit_three ((2:ℤ)^s) (a+2^s*(L:ℤ)-2) (unit_two s)
  refine ⟨(L:ℤ)+d,?_,?_⟩
  · have hpos : (0:ℤ)<2^s := pow_pos (by decide) _
    have hs : (1:ℤ)≤2^s := by omega
    have hL : K-a≤(L:ℤ) := by dsimp [L]; omega
    have hd : (0:ℤ)≤(d:ℤ) := by positivity
    have hn : (0:ℤ)≤(L:ℤ)+d := by positivity
    have := mul_le_mul_of_nonneg_right hs hn
    linarith
  · have he : a+2^s*((L:ℤ)+d)=2+3*k := by linear_combination hk
    rw [he]; omega

/-- From a chosen seed, shifting by a nonnegative multiple of 3*2^B can
arrange for the endpoint at clock B to be a pure power of two. -/
private theorem power_endpoint (B : ℕ) (seed : ℤ) (hs : seed%3≠0) :
    ∃ (v : ℤ) (e : ℕ), 0≤v ∧ 3≤e ∧ orbit B (seed+2^B*(3*v))=2^e := by
  let b := orbit B seed
  let p := odds B seed
  have hb : b%3≠0 := orbit_unit _ _ hs
  obtain ⟨e,he,v,hv⟩ := ternary_lift p (max 3 b.natAbs) b hb
  have hg : e < 2^e := Nat.lt_two_pow_self
  have hbe : b≤(2:ℤ)^e := by
    have hc : (e:ℤ)<(2:ℤ)^e := by exact_mod_cast hg
    dsimp [b] at he ⊢; omega
  have hv0 : 0≤v := by
    by_contra! h
    have hp : (0:ℤ)<3^(p+1) := by positivity
    have := mul_neg_of_pos_of_neg hp h
    omega
  refine ⟨v,e,hv0,by omega,?_⟩
  rw [lift_orbit,hv]; dsimp [p,b]; ring

/-- Successive refinements preserve every equality already established. -/
theorem finite_affine_prefix (fs : List (ℕ × ℤ)) (h : ℕ) (a : ℤ) :
    ∃ (t : ℕ) (r : ℤ), ∀ n : ℤ, ∀ f ∈ fs,
      let x := a+2^h*(r+2^t*n)
      orbit (h+t) x=orbit (h+t) (3^f.1*x+f.2) := by
  induction fs with
  | nil => exact ⟨0,0,by simp⟩
  | cons f fs ih =>
    obtain ⟨t,r,old⟩ := ih
    let A := a+2^h*r
    obtain ⟨u,b,new⟩ := every_affine_prefix (h+t) f.1 A f.2
    refine ⟨t+u,r+2^t*b,fun n g hg => ?_⟩
    let x := a+2^h*(r+2^t*b+2^(t+u)*n)
    change orbit (h+(t+u)) x=orbit (h+(t+u)) (3^g.1*x+g.2)
    rw [← Nat.add_assoc]
    have hn : x=A+2^(h+t)*(b+2^u*n) := by dsimp [x,A]; simp only [pow_add]; ring
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [hn]; exact new n
    · have ho : x=a+2^h*(r+2^t*(b+2^u*n)) := by dsimp [x]; rw [pow_add]; ring
      simp only [orbit_add (h+t) u,ho]
      exact congrArg (orbit u) (old _ _ hg)

/-- The clock and residue can be chosen simultaneously for any finite list
of affine companions. The common endpoint is a genuine power of two. -/
theorem balanced_powers_with_length (fs : List (ℕ × ℤ)) (h : ℕ) (a : ℤ) :
    ∃ B : ℕ, h≤B ∧ ∀ K : ℤ, ∃ (x : ℤ) (e : ℕ), K≤x ∧ x%3=2 ∧
      x ≡ a [ZMOD 2^h] ∧ 3≤e ∧ orbit B x=2^e ∧
      ∀ f ∈ fs, orbit B (3^f.1*x+f.2)=2^e ∧ odds B x=odds B (3^f.1*x+f.2)+f.1 := by
  obtain ⟨t,r,meet⟩ := finite_affine_prefix fs h a
  let A := a+2^h*r
  let B := h+t
  refine ⟨B,by dsimp [B]; omega,fun K => ?_⟩
  obtain ⟨j,hj,hunit⟩ := large_seed B A K
  let seed := A+2^B*j
  obtain ⟨v,e,hv,he3,hpower⟩ := power_endpoint B seed (by dsimp [seed]; omega)
  let x := seed+2^B*(3*v)
  have he : x=a+2^h*(r+2^t*(j+3*v)) := by dsimp [x,seed,A,B]; rw [pow_add]; ring
  refine ⟨x,e,?_,?_,?_,he3,hpower,?_⟩
  · have : 0≤(2:ℤ)^B*(3*v) := by positivity
    dsimp [x,seed]; omega
  · have hx : x=seed+3*(2^B*v) := by dsimp [x]; ring
    rw [hx]; change seed%3=2 at hunit; omega
  · exact (Int.modEq_iff_add_fac.mpr ⟨_,he⟩).symm
  · intro f hf
    have eq : orbit B x=orbit B (3^f.1*x+f.2) := by rw [he]; exact meet _ _ hf
    refine ⟨eq.symm.trans hpower,?_⟩
    have hex : x+2^B*1=a+2^h*(r+2^t*(j+3*v+1)) := by rw [he]; dsimp [B]; rw [pow_add]; ring
    have shift : orbit B (x+2^B*1)=orbit B (3^f.1*(x+2^B*1)+f.2) := by
      rw [hex]; exact meet _ _ hf
    rw [show (3:ℤ)^f.1*(x+2^B*1)+f.2=(3^f.1*x+f.2)+2^B*3^f.1 by ring,
      lift_orbit B x 1,lift_orbit B (3^f.1*x+f.2) (3^f.1),eq] at shift
    apply (pow_right_strictMono₀ (by decide : (1:ℤ)<3)).injective
    change (3:ℤ)^(odds B x)=3^(odds B (3^f.1*x+f.2)+f.1)
    rw [pow_add]; linear_combination shift

theorem balanced_powers (fs : List (ℕ × ℤ)) (h : ℕ) (a : ℤ) :
    ∃ B : ℕ, ∀ K : ℤ, ∃ (x : ℤ) (e : ℕ), K≤x ∧ x%3=2 ∧
      x ≡ a [ZMOD 2^h] ∧ 3≤e ∧ orbit B x=2^e ∧
      ∀ f ∈ fs, orbit B (3^f.1*x+f.2)=2^e ∧ odds B x=odds B (3^f.1*x+f.2)+f.1 := by
  obtain ⟨B,_,H⟩ := balanced_powers_with_length fs h a
  exact ⟨B,H⟩

theorem finite_powers (fs : List (ℕ × ℤ)) (h : ℕ) (a : ℤ) :
    ∃ B : ℕ, ∀ K : ℤ, ∃ (x : ℤ) (e : ℕ), K≤x ∧ x%3=2 ∧
      x ≡ a [ZMOD 2^h] ∧ orbit B x=2^e ∧
      ∀ f ∈ fs, orbit B (3^f.1*x+f.2)=2^e := by
  obtain ⟨B,all⟩ := balanced_powers fs h a
  refine ⟨B,fun K => ?_⟩
  obtain ⟨x,e,hx,hu,hc,_,hp,hf⟩ := all K
  exact ⟨x,e,hx,hu,hc,hp,fun f hin => (hf f hin).1⟩


theorem simultaneous_powers (h : ℕ) (a : ℤ) :
    ∃ B : ℕ, ∀ K : ℤ, ∃ (x : ℤ) (e : ℕ), K≤x ∧ x%3=2 ∧
      x ≡ a [ZMOD 2^h] ∧ orbit B x=2^e ∧ orbit B (9*x+2)=2^e := by
  obtain ⟨B,all⟩ := finite_powers [(2,2)] h a
  refine ⟨B,fun K => ?_⟩
  obtain ⟨x,e,hx,hu,hc,hp,hf⟩ := all K
  exact ⟨x,e,hx,hu,hc,hp,hf (2,2) (by simp)⟩

/-- All members of an arbitrarily long block and their 6n+1 companions
have one common power of two, at clocks B and B+1 respectively. -/
theorem block_powers (k h : ℕ) (a : ℤ) :
    ∃ B : ℕ, ∀ K : ℤ, ∃ (x : ℤ) (e : ℕ), K≤x ∧ 0<x ∧ x%3=2 ∧
      x ≡ a [ZMOD 2^h] ∧ ∀ i : ℕ, i<k →
        orbit B (x+i)=2^e ∧ orbit (1+B) (6*(x+i)+1)=2^e := by
  let fs : List (ℕ × ℤ) := (List.range k).flatMap (fun (i : ℕ) => [(0,(i:ℤ)),(2,9*(i:ℤ)+2)])
  obtain ⟨B,all⟩ := finite_powers fs h a
  refine ⟨B,fun K => ?_⟩
  obtain ⟨x,e,hx,hu,hc,_,hf⟩ := all (max 1 K)
  refine ⟨x,e,by omega,by omega,hu,hc,fun i hi => ?_⟩
  have hm : i ∈ List.range k := List.mem_range.mpr hi
  have hleft := hf (0,i) (List.mem_flatMap.mpr ⟨i,hm,by simp⟩)
  have hright := hf (2,9*(i:ℤ)+2) (List.mem_flatMap.mpr ⟨i,hm,by simp⟩)
  refine ⟨by simpa using hleft,?_⟩
  rw [orbit_add]
  have first : orbit 1 (6*(x+i)+1)=9*x+(9*i+2) := by
    change step (6*(x+i)+1)=_; unfold step; split <;> omega
  rw [first]; exact hright

/-- Both starting numbers reach 1, for unboundedly many eligible x in
every prescribed binary class. -/
theorem simultaneous_convergence (h : ℕ) (a K : ℤ) :
    ∃ x : ℤ, K≤x ∧ 0<x ∧ x%3=2 ∧ x ≡ a [ZMOD 2^h] ∧
      reachesOne x ∧ reachesOne (6*x+1) := by
  obtain ⟨B,all⟩ := simultaneous_powers h a
  obtain ⟨x,e,hx,hu,hc,h1,h2⟩ := all (max 1 K)
  have hp : reachesOne ((2:ℤ)^e) := ⟨e,by simpa using halving_run e 1⟩
  refine ⟨x,by omega,by omega,hu,hc,after_reaches B (h1.symm ▸ hp),?_⟩
  apply after_reaches 1
  have hfirst : orbit 1 (6*x+1)=9*x+2 := by
    change step (6*x+1)=9*x+2; unfold step; split <;> omega
  rw [hfirst]; exact after_reaches B (h2.symm ▸ hp)

/-- The project uses this ordinary, unaccelerated map on naturals. -/
def ordinary (n : ℕ) : ℕ := if Even n then n/2 else 3*n+1

private theorem realize_shortcut (n : ℕ) :
    ordinary^[1+(if (n:ℤ)%2=0 then 0 else 1)] n=Replay.natStep n := by
  by_cases hn : Even n
  · have hm := Nat.even_iff.mp hn
    have hz : (n:ℤ)%2=0 := by exact_mod_cast hm
    simp [ordinary,Replay.natStep,hn,hm,hz]
  · have hm : n%2≠0 := by simpa only [Nat.even_iff] using hn
    have hz : (n:ℤ)%2≠0 := by exact_mod_cast hm
    have hnext : Even (3*n+1) := Nat.even_iff.mpr (by omega)
    rw [if_neg hz]; change ordinary (ordinary n)=_
    simp [ordinary,Replay.natStep,hn,hm,hnext]

theorem ordinary_clock (t n : ℕ) :
    (ordinary^[t+odds t n] n : ℤ)=orbit t n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [odds,← Replay.step_cast]
    rw [show t+1+(odds t (Replay.natStep n)+(if (n:ℤ)%2=0 then 0 else 1))=
        (t+odds t (Replay.natStep n))+(1+(if (n:ℤ)%2=0 then 0 else 1)) by omega,
      Function.iterate_add_apply,realize_shortcut,ih,Replay.step_cast,orbit]

/-- Each block member and each companion reaches 1 under the exact
ordinary natural-number map used in the project statement. -/
theorem ordinary_block (k h a K : ℕ) :
    ∃ n : ℕ, 0<n ∧ K≤n ∧ n ≡ a [MOD 2^h] ∧ n%3=2 ∧
      ∀ i : ℕ, i<k →
        (∃ j, ordinary^[j] (n+i)=1) ∧ (∃ j, ordinary^[j] (6*(n+i)+1)=1) := by
  obtain ⟨B,all⟩ := block_powers k h (a:ℤ)
  obtain ⟨x,e,hK,hx,hu,hc,block⟩ := all (K:ℤ)
  let n := x.toNat
  have hn : (n:ℤ)=x := Int.toNat_of_nonneg (by omega)
  rw [← hn] at hK hx hu hc block
  have finish (y t : ℕ) (hy : orbit t (y:ℤ)=2^e) : ∃ j, ordinary^[j] y=1 := by
    let j := t+e+odds (t+e) y
    have hj := ordinary_clock (t+e) y
    rw [orbit_add,hy] at hj
    have he : orbit e ((2:ℤ)^e)=1 := by simpa using halving_run e 1
    exact ⟨j,by exact_mod_cast hj.trans he⟩
  refine ⟨n,by exact_mod_cast hx,by exact_mod_cast hK,?_,by exact_mod_cast hu,?_⟩
  · unfold Int.ModEq at hc
    unfold Nat.ModEq
    exact_mod_cast hc
  · intro i hi
    obtain ⟨l,r⟩ := block i hi
    exact ⟨finish (n+i) B (by simpa using l),finish (6*(n+i)+1) (1+B) (by simpa using r)⟩

/-- The first visit of n to 1 under the ordinary map occurs at time j. -/
def FirstOne (j n : ℕ) : Prop := ordinary^[j] n=1 ∧ ∀ u<j, ordinary^[u] n≠1

private theorem powers_down (t e : ℕ) (ht : t≤e) :
    ordinary^[t] (2^e)=2^(e-t) := by
  induction t generalizing e with
  | zero => simp
  | succ t ih =>
    cases e with
    | zero => omega
    | succ e =>
      have he : ordinary (2^(e+1))=2^e := by
        simp [ordinary,pow_succ]
      rw [Function.iterate_succ_apply,he,ih e (by omega),Nat.succ_sub_succ_eq_sub]

private theorem one_cycle_bound (t : ℕ) :
    ordinary^[t] 1=1 ∨ ordinary^[t] 1=4 ∨ ordinary^[t] 1=2 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

private theorem first_after_power {J e n : ℕ} (he : 3≤e) (hn : ordinary^[J] n=2^e) :
    FirstOne (J+e) n := by
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,hn,powers_down _ _ le_rfl]; simp
  · intro j hj h1
    by_cases h : j≤J
    · have hJ : J=(J-j)+j := by omega
      rw [hJ,Function.iterate_add_apply,h1] at hn
      have hl := one_cycle_bound (J-j)
      have hg : (8:ℕ)≤2^e := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).monotone he
      omega
    · have hj' : j=(j-J)+J := by omega
      rw [hj',Function.iterate_add_apply,hn,powers_down _ _ (by omega)] at h1
      have hp : (1:ℕ)<2^(e-(j-J)) := one_lt_pow₀ (by decide) (by omega)
      omega

/-- All 2k starts have exactly the same *first* hitting time for the
ordinary, unaccelerated Collatz map. -/
theorem equal_stopping_times (k h a K : ℕ) :
    ∃ n J : ℕ, 0<n ∧ K≤n ∧ n ≡ a [MOD 2^h] ∧ n%3=2 ∧
      ∀ i : ℕ, i<k → FirstOne J (n+i) ∧ FirstOne J (6*(n+i)+1) := by
  let fs : List (ℕ × ℤ) := (List.range k).flatMap (fun (i : ℕ) => [(0,(i:ℤ)),(2,9*(i:ℤ)+2)])
  obtain ⟨B,all⟩ := balanced_powers fs h (a:ℤ)
  obtain ⟨x,e,hK,hu,hc,he,_,allf⟩ := all (max 1 (K:ℤ))
  let n := x.toNat
  have hn : (n:ℤ)=x := Int.toNat_of_nonneg (by omega)
  rw [← hn] at hK hu hc allf
  let J := B+odds B n
  refine ⟨n,J+e,by omega,by omega,?_,by exact_mod_cast hu,fun i hi => ?_⟩
  · unfold Int.ModEq at hc
    unfold Nat.ModEq
    exact_mod_cast hc
  · have hm : i ∈ List.range k := List.mem_range.mpr hi
    obtain ⟨l,pl⟩ := allf (0,i) (List.mem_flatMap.mpr ⟨i,hm,by simp⟩)
    obtain ⟨r,pr⟩ := allf (2,9*(i:ℤ)+2) (List.mem_flatMap.mpr ⟨i,hm,by simp⟩)
    let y := n+i
    have hp : odds B n=odds B y := by simpa [y] using pl
    have hq : odds B n=odds B (9*y+2 : ℕ)+2 := by
      have hy : ((9*y+2 : ℕ):ℤ)=9*(n:ℤ)+(9*(i:ℤ)+2) := by dsimp [y]; ring
      rw [hy]; exact pr
    have hleft : ordinary^[J] y=2^e := by
      have h := ordinary_clock B y
      have h' : orbit B (y:ℤ)=2^e := by simpa [y] using l
      rw [h'] at h; dsimp [J]; rw [hp]; exact_mod_cast h
    have hright : ordinary^[B+odds B (9*y+2 : ℕ)] (9*y+2)=2^e := by
      have h := ordinary_clock B (9*y+2)
      have h' : orbit B (9*y+2 : ℕ)=2^e := by
        have hy : ((9*y+2 : ℕ):ℤ)=9*(n:ℤ)+(9*(i:ℤ)+2) := by dsimp [y]; ring
        rw [hy]; exact r
      rw [h'] at h; exact_mod_cast h
    have htwo : ordinary^[2] (6*y+1)=9*y+2 := by
      have hodd : ¬ Even (6*y+1) := by rw [Nat.even_iff]; omega
      have heven : Even (3*(6*y+1)+1) := Nat.even_iff.mpr (by omega)
      change ordinary (ordinary (6*y+1))=_
      simp [ordinary,hodd,heven]; omega
    refine ⟨first_after_power he hleft,first_after_power he ?_⟩
    change ordinary^[J] (6*y+1)=2^e
    rw [show J=(B+odds B (9*y+2 : ℕ))+2 by change B+odds B n=_; rw [hq,Nat.add_assoc],
      Function.iterate_add_apply,htwo,hright]

/-- The five starts 2360 through 2364 reach 8 together. Their five
companions 6n+1 reach the same 8 one shortcut later. -/
theorem five_example (i : ℕ) (hi : i<5) :
    orbit 37 (2360+i : ℤ)=8 ∧ orbit 38 (6*(2360+i : ℤ)+1)=8 := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- All ten starts in the concrete example first reach 1 at ordinary step 58. -/
theorem five_first_times (i : ℕ) (hi : i<5) :
    FirstOne 58 (2360+i) ∧ FirstOne 58 (6*(2360+i)+1) := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  have finish (n : ℕ) (hn : ordinary^[55] n=8) : FirstOne 58 n :=
    first_after_power (J:=55) (e:=3) le_rfl hn
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨finish _ (by decide +kernel),finish _ (by decide +kernel)⟩

end CollatzRefinement
