import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! A finite multiplicative mesh of slopes 2^a/3^j for any desired precision. -/
namespace CollatzScaleMesh

private def binExp (j : ℕ) := Nat.log 2 (3^j)+1
private def mant (j : ℕ) : ℚ := 2^(binExp j)/3^j

private theorem mant_range (j : ℕ) : 1≤mant j ∧ mant j≤2 := by
  have h := Nat.pow_log_le_self 2 (by positivity : (3:ℕ)^j≠0)
  have g := Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) (3^j)
  have hp : (0:ℚ)<3^j := by positivity
  unfold mant binExp
  constructor
  · apply (le_div_iff₀ hp).mpr
    simp only [one_mul]; exact_mod_cast g.le
  · apply (div_le_iff₀ hp).mpr
    rw [pow_succ,mul_comm (2:ℚ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by decide)

private theorem mant_ne {i j : ℕ} (h : i<j) : mant i≠mant j := by
  intro eq
  have hl := (div_eq_div_iff (by positivity : (3:ℚ)^i≠0)
    (by positivity : (3:ℚ)^j≠0)).mp eq
  have he : (2:ℕ)^binExp i*3^j=2^binExp j*3^i := by exact_mod_cast hl
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt h
  have hsub : j=i+(k+1) := by omega
  have hcan : 3^i*(2^binExp i*3^(k+1))=3^i*2^binExp j := by
    conv_lhs => rw [show (3:ℕ)^i*(2^binExp i*3^(k+1))=2^binExp i*(3^i*3^(k+1)) by ring,
      ← pow_add,← hsub]
    simpa [Nat.mul_comm] using he
  have hpow := Nat.eq_of_mul_eq_mul_left (by positivity : 0<(3:ℕ)^i) hcan
  have hd : 3∣(2:ℕ)^binExp j := ⟨2^binExp i*3^k,by rw [← hpow]; ring⟩
  exact (by decide : ¬3∣(2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd)

private theorem close_pair (d : ℕ) (hd : 0<d) :
    ∃ i j : ℕ, i≤2*d+1 ∧ j≤2*d+1 ∧ mant i<mant j ∧ (d:ℚ)*(mant j-mant i)≤1 := by
  let box (i : ℕ) : Fin (2*d+1) := ⟨⌊(d:ℚ)*mant i⌋₊,by
    have hh := Nat.floor_le_of_le (show (d:ℚ)*mant i ≤ ((2*d:ℕ):ℚ) by
      push_cast; nlinarith only [mul_le_mul_of_nonneg_left (mant_range i).2 (Nat.cast_nonneg (α:=ℚ) d)])
    omega⟩
  obtain ⟨vi,vj,hij',he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun z : Fin (2*d+2) => box z.val) (by simp)
  let i := vi.val
  let j := vj.val
  have iv : i≤2*d+1 := by have := vi.isLt; dsimp [i]; omega
  have jv : j≤2*d+1 := by have := vj.isLt; dsimp [j]; omega
  have hij : i≠j := fun e => hij' (Fin.ext e)
  have hfloor : ⌊(d:ℚ)*mant i⌋₊=⌊(d:ℚ)*mant j⌋₊ := congrArg Fin.val he
  have lo (t : ℕ) := Nat.floor_le (show (0:ℚ)≤d*mant t by positivity [mant_range t |>.1])
  have hi (t : ℕ) := Nat.lt_floor_add_one ((d:ℚ)*mant t)
  have hne : mant i≠mant j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact mant_ne h
    · exact Ne.symm (mant_ne h)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨i,j,iv,jv,h,?_⟩
    have H := hi j; rw [← hfloor] at H; linarith [lo i]
  · refine ⟨j,i,jv,iv,h,?_⟩
    have H := hi i; rw [hfloor] at H; linarith [lo j]

/-- Every sufficiently large positive rational Y can be approximated
from above, using a bounded number of factors 3 in the denominator. -/
theorem explicit_mesh (d : ℕ) (hd : 0<d) :
    let N := 2*d+1
    let L := 2*3^N+1
    ∀ Y : ℚ, 2^L≤Y →
      ∃ A j : ℕ, j≤2*N*L ∧ Y≤2^A/3^j ∧ (d:ℚ)*(2^A/3^j-Y)≤Y := by
  obtain ⟨i,j,hiN,hjN,hlt,hdiff⟩ := close_pair d hd
  let r := mant j/mant i
  have hi := (mant_range i).1
  have hpos : 0<mant i := by linarith
  have hr : 1<r := (one_lt_div hpos).mpr hlt
  let N := 2*d+1
  let L := 2*3^N+1
  let numer (t : ℕ) := 2^(binExp t)*3^(N-t)
  have lift (t : ℕ) (ht : t≤N) : mant t*3^N=(numer t:ℚ) := by
    have form : (3:ℚ)^N=3^t*3^(N-t) := by rw [←pow_add,show t+(N-t)=N by omega]
    dsimp [mant,numer]; rw [form]; push_cast; field_simp
  have hii := lift i hiN
  have hjj := lift j hjN
  have hnum : numer i<numer j := by
    exact_mod_cast (hii ▸ hjj ▸ mul_lt_mul_of_pos_right hlt (show (0:ℚ)<3^N by positivity) :
      (numer i:ℚ)<numer j)
  have hsep : (numer i:ℚ)+1≤numer j := by exact_mod_cast hnum
  have hmi : (r-1)*mant i=mant j-mant i := by dsimp [r]; field_simp
  have hs : 1≤(r-1)*(2*3^N) := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mant_range i).2
      (sub_nonneg.mpr hr.le)) (show (0:ℚ)≤3^N by positivity)
    rw [hmi] at hmul
    nlinarith only [hmul,hsep,hii,hjj]
  have hL : 2<r^L := by
    have bern := one_add_mul_sub_le_pow (show -1≤r by linarith) L
    dsimp [L] at bern; push_cast at bern
    nlinarith only [bern,hs,hr]
  let base := (mant i)^L
  have hb : 1≤base := one_le_pow₀ hi
  change ∀ Y : ℚ, 2^L≤Y → ∃ A j : ℕ, j≤2*N*L ∧ Y≤2^A/3^j ∧ (d:ℚ)*(2^A/3^j-Y)≤Y
  intro Y hlarge
  have hY : base≤Y := (pow_le_pow_left₀ (by linarith : 0≤mant i) (mant_range i).2 L).trans hlarge
  have hbp : 0<base := by linarith
  obtain ⟨e,he,he'⟩ := exists_nat_pow_near ((one_le_div hbp).mpr hY) (by decide : (1:ℚ)<2)
  let y := Y/(base*2^e)
  have hdv : 0<base*2^e := by positivity
  have hy : 1≤y := (one_le_div hdv).mpr (by
    have := (le_div_iff₀ hbp).mp he; linarith)
  have hy2 : y<2 := (div_lt_iff₀ hdv).mpr (by
    have H := (div_lt_iff₀ hbp).mp he'; rw [pow_succ] at H; linarith)
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near hy hr
  have hml : m<L := by
    by_contra! h
    have := pow_le_pow_right₀ hr.le h
    linarith
  let t := m+1
  have ht : t≤L := by dsimp [t]; omega
  let a := e+binExp i*(L-t)+binExp j*t
  let b := i*(L-t)+j*t
  have hsum : L-t+t=L := by omega
  have form : (2:ℚ)^a/3^b= (base*2^e)*r^t := by
    dsimp [a,b,base,r,mant]
    conv_rhs => rw [← hsum]
    simp only [pow_add,pow_mul,div_pow]
    field_simp
  refine ⟨a,b,?_,?_,?_⟩
  · dsimp [b]
    have h1 := Nat.mul_le_mul (show i≤N from hiN) (Nat.sub_le L t)
    have h2 := Nat.mul_le_mul (show j≤N from hjN) ht
    change i*(L-t)+j*t≤2*N*L
    nlinarith only [h1,h2]
  · rw [form]
    have H := (div_lt_iff₀ hdv).mp hm'
    dsimp [t]; linarith
  · rw [form]
    have hh : r^t≤y*r := by dsimp [t]; rw [pow_succ]; exact mul_le_mul_of_nonneg_right hm (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hh hdv.le
    have hy' : base*2^e*y=Y := by dsimp [y]; field_simp
    have hrat : (d:ℚ)*(r-1)≤1 := by
      have hh : r*mant i=mant j := by dsimp [r]; field_simp
      by_contra! h
      have hh' := mul_lt_mul_of_pos_right h hpos
      nlinarith only [hh',hi,hdiff,congrArg (fun z : ℚ => (d:ℚ)*z) hh]
    have hposY : 0≤Y := by linarith
    have hh' : base*2^e*r^t≤Y*r := by rw [← hy']; linarith only [hmul]
    nlinarith only [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α:=ℚ) d),
      mul_le_mul_of_nonneg_right hrat hposY]

theorem upper_mesh (d : ℕ) (hd : 0<d) :
    ∃ J : ℕ, ∃ Y₀ : ℚ, 1≤Y₀ ∧ ∀ Y : ℚ, Y₀≤Y →
      ∃ A j : ℕ, j≤J ∧ Y≤2^A/3^j ∧ (d:ℚ)*(2^A/3^j-Y)≤Y := by
  let N := 2*d+1
  let L := 2*3^N+1
  exact ⟨2*N*L,2^L,one_le_pow₀ (by norm_num),explicit_mesh d hd⟩

end CollatzScaleMesh
