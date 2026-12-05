import CollatzExponentBlocks

/-! Compact dyadic certificates for the cofactor after three fewer odd steps. -/
namespace CollatzLeastClimb
open CollatzClockObstruction CollatzRefinement CollatzTargets

structure ClimbRow where
  bits : ℕ
  base : ℕ
  lower : ℕ
deriving DecidableEq, Repr

private def valid (c : ClimbRow) : Bool := decide (
  c.lower<3 ∧ c.bits≤14 ∧ c.base%2=1 ∧ c.base<2^c.bits ∧
  orbit c.bits (27*c.base-1)=orbit c.bits (3^c.lower*(c.base:ℤ)-1) ∧
  odds c.bits (27*c.base-1)+3=odds c.bits (3^c.lower*(c.base:ℤ)-1)+c.lower)

def rows : List ClimbRow := [
  ⟨2,3,2⟩,⟨8,49,2⟩,⟨9,241,2⟩,⟨9,197,2⟩,⟨10,849,2⟩,
  ⟨10,881,2⟩,⟨10,325,2⟩,⟨11,257,2⟩,⟨11,1105,2⟩,⟨11,1649,2⟩,
  ⟨11,389,2⟩,⟨11,1093,2⟩,⟨11,1333,2⟩,⟨12,2817,2⟩,⟨12,2641,2⟩,
  ⟨12,1233,2⟩,⟨12,2161,2⟩,⟨12,3973,2⟩,⟨12,1605,2⟩,⟨12,677,2⟩,
  ⟨12,1237,2⟩,⟨12,821,2⟩,⟨12,1149,2⟩,⟨13,3073,2⟩,⟨13,5889,2⟩,
  ⟨13,6849,2⟩,⟨13,5905,2⟩,⟨13,7761,2⟩,⟨13,4305,2⟩,⟨13,1137,2⟩,
  ⟨13,6789,2⟩,⟨13,4997,2⟩,⟨13,4677,2⟩,⟨13,7845,2⟩,⟨13,6357,2⟩,
  ⟨13,7733,2⟩,⟨13,5941,2⟩,⟨13,6261,2⟩,⟨13,957,2⟩,⟨13,125,2⟩,
  ⟨14,9217,2⟩,⟨14,16129,2⟩,⟨14,12417,2⟩,⟨14,14657,2⟩,⟨14,12993,2⟩,
  ⟨14,14305,2⟩,⟨14,12049,2⟩,⟨14,5713,2⟩,⟨14,6353,2⟩,⟨14,9937,2⟩,
  ⟨14,10417,0⟩,⟨14,5809,2⟩,⟨14,3185,2⟩,⟨14,9945,2⟩,⟨14,7173,2⟩,
  ⟨14,645,2⟩,⟨14,2949,2⟩,⟨14,14917,2⟩,⟨14,2341,2⟩,⟨14,5285,2⟩,
  ⟨14,1701,2⟩,⟨14,12501,2⟩,⟨14,2773,2⟩,⟨14,1589,2⟩,⟨14,3893,2⟩,
  ⟨14,8117,2⟩,⟨14,8309,2⟩,⟨14,14325,2⟩,⟨14,3005,2⟩,⟨14,2173,2⟩,
  ⟨14,7293,0⟩,⟨14,5757,2⟩,⟨14,2813,2⟩
]

private def apart (a b : ClimbRow) : Prop :=
  a.base%2^(min a.bits b.bits) ≠ b.base%2^(min a.bits b.bits)

instance (a b : ClimbRow) : Decidable (apart a b) := inferInstanceAs (Decidable (_≠_))

set_option maxRecDepth 8192 in
theorem sieve_certificate : rows.all valid=true ∧ rows.Pairwise apart ∧
    (rows.map (fun c => 2^(14-c.bits))).sum=4427 := by decide +kernel

theorem row_cylinder {c : ClimbRow} (hc : c∈rows) (v : ℤ)
    (hv : (c.base:ℤ) ≡ v [ZMOD 2^c.bits]) :
    orbit c.bits (27*v-1)=orbit c.bits (3^c.lower*v-1) := by
  have H := List.all_eq_true.mp sieve_certificate.1 c hc
  change decide _=true at H
  obtain ⟨hl,_,_,_,hit,cnt⟩ := of_decide_eq_true H
  obtain ⟨d,hd⟩ := Int.modEq_iff_add_fac.mp hv
  have up : 27*v-1=(27*(c.base:ℤ)-1)+2^c.bits*(27*d) := by rw [hd]; ring
  have low : 3^c.lower*v-1=(3^c.lower*(c.base:ℤ)-1)+2^c.bits*(3^c.lower*d) := by rw [hd]; ring
  rw [up,low,lift_orbit,lift_orbit,hit]
  have eq := congrArg (fun z : ℕ => (3:ℤ)^z) cnt
  simp only [pow_add] at eq
  norm_num only [Nat.reducePow,Int.reducePow] at eq
  linear_combination d*eq

theorem paid_starts (u m : ℕ) {c : ClimbRow} (hc : c∈rows)
    (hv : (c.base:ℤ)≡3^u*(m:ℤ) [ZMOD 2^c.bits]) :
    orbit (u+3+c.bits) (seed (u+3) m)=
    orbit (u+c.lower+c.bits) (seed (u+c.lower) m) := by
  dsimp [seed]; rw [orbit_add (u+3),orbit_add (u+c.lower),odd_run,odd_run]
  convert row_cylinder hc _ hv using 2 <;> rw [pow_add] <;> ring

theorem sieve_excludes (u m : ℕ) (hu : 0<u) (hm : 0<m) {c : ClimbRow} (hc : c∈rows)
    (hv : (c.base:ℤ)≡3^u*(m:ℤ) [ZMOD 2^c.bits]) : ¬IsLeastFailure (start (u+3) m) := by
  have H := List.all_eq_true.mp sieve_certificate.1 c hc
  change decide _=true at H
  have cl := (of_decide_eq_true H).1
  have pos : 0<start (u+c.lower) m := by
    have h1 := one_lt_pow₀ (by decide : (1:ℕ)<2) (show u+c.lower≠0 by omega)
    have h2 := Nat.mul_le_mul_left ((2:ℕ)^(u+c.lower)) (show 1≤m by omega)
    dsimp [start]; omega
  have lt : start (u+c.lower) m<start (u+3) m := by
    have hh := strict_seed (k:=u+c.lower) (show 0<3-c.lower by omega) hm
    rwa [show u+c.lower+(3-c.lower)=u+3 by omega] at hh
  apply smaller_meeting pos lt (i:=u+3+c.bits) (j:=u+c.lower+c.bits)
  rw [start_cast hm,start_cast hm]; exact paid_starts u m hc hv

/-- All Mersenne exponents in this progression have an eightfold smaller
comparison, with just fourteen additional shortcuts after each summit. -/
theorem mersenne_eightfold (j : ℕ) :
    let k := 2044+4096*j
    orbit (k+3+14) (seed (k+3) 1)=orbit (k+14) (seed k 1) ∧
    ∀ i≤k+3+14, seed (k+3) 1≤orbit i (seed (k+3) 1) := by
  let k := 2044+4096*j
  have row : (⟨14,10417,0⟩ : ClimbRow)∈rows := by decide +kernel
  have hper : (3:ℤ)^4096 ≡ 1 [ZMOD 2^14] := by decide +kernel
  have hp : (3:ℤ)^k ≡ 10417 [ZMOD 2^14] := by
    dsimp [k]; rw [pow_add,pow_mul]
    exact (by simpa only [one_pow,mul_one] using (hper.pow j).mul_left ((3:ℤ)^2044) :
      3^2044*(3^4096)^j ≡ 3^2044 [ZMOD 2^14]).trans (by decide +kernel)
  refine ⟨?_,fun i hi => before_descent (k+3) 14 i 1 (by decide) (by dsimp [k]; omega) hi⟩
  have hit := paid_starts k 1 row (by simpa using hp.symm)
  exact hit

/-- The two ordinary clocks and the common value in a numerical example. -/
theorem example_before_descent :
    ordinary^[82] 8186207666175=2910160063436690 ∧
    ordinary^[79] 1023275958271=2910160063436690 ∧
    (∀ i : Fin 48, orbit i.val 8186207666175 ≥ 8186207666175) := by
  decide +kernel

end CollatzLeastClimb
#print axioms CollatzLeastClimb.sieve_excludes
#print axioms CollatzLeastClimb.mersenne_eightfold
