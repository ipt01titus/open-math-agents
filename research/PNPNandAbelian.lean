import PNPNandCollisionErrors

/-!
# Additive summaries with extra coordinate certificates

Credit to @ipt01titus. The NAND encoding follows @NotoriousPyro's definition
in the Left to Solve ordered recognition problem. See PNPNandAbelian.md
for the model, proof and scope. This is a restricted-model theorem.

* Sketch.many gives a positive proportion of non-isolated rows.
* Sketch.robustParity allows the inspected positions to depend on the row.
* Sketch.certifiedErrors counts distinct wrong full inputs.
* Sketch.certificateLowerBound is the resulting tradeoff at a single width.
-/

/-! ## Boolean subset sums and parity tables -/

namespace Sketch

open scoped ComplexConjugate

def signB (b : Bool) : ℝ := if b then -1 else 1

def mix (q : ℝ) (z : ℂ) : ℂ := 1 - (q : ℂ) + (q : ℂ)*z

def twist (b : Bool) (z : ℂ) : ℂ := if b then conj z else z

def energy {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := ∑ i, (1 - (z i).re)

def signal {ι : Type} [Fintype ι] (q : ℝ) (z : ι → ℂ) (x : ι → Bool) : ℂ :=
  ∏ i, mix q (twist (x i) (z i))

def sketch {ι G : Type} [Fintype ι] [AddCommGroup G] (w : ι → G) (x : ι → Bool) : G :=
  ∑ i, if x i then w i else 0

def ortho {ι α : Type} [Fintype ι] [Fintype α] (X : α → ι → Bool) : Prop :=
  ∀ c : ι → ℝ, (∑ a, (∑ i, signB (X a i) * c i)^2) =
    (Fintype.card α : ℝ) * ∑ i, (c i)^2

def parity {r : ℕ} (a i : Fin r → Bool) : Bool :=
  ((List.ofFn fun j : Fin r => a j && i j).foldl Bool.xor false)

end Sketch

namespace Sketch

lemma signFold (l : List Bool) (x : Bool) :
    signB (l.foldl Bool.xor x) = signB x * (l.map signB).prod := by
  induction l generalizing x with
  | nil => simp
  | cons b l ih =>
    have hx : signB (Bool.xor x b) = signB x * signB b := by
      cases x <;> cases b <;> simp [signB]
    rw [List.foldl_cons, ih, hx, List.map_cons, List.prod_cons, mul_assoc]

lemma paritySign {r : ℕ} (a i : Fin r → Bool) :
    signB (parity a i) = ∏ j, signB (a j && i j) := by
  rw [parity, signFold, List.map_ofFn, Fin.prod_ofFn]
  simp only [Function.comp_def, show signB false = 1 by simp [signB], one_mul]

lemma parityOrthogonal {r : ℕ} {i j : Fin r → Bool} (ne : i ≠ j) :
    (∑ a : Fin r → Bool, signB (parity a i) * signB (parity a j)) = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ne
  let f := fun (t : Fin r) (b : Bool) => signB (b && i t) * signB (b && j t)
  calc
    _ = ∑ a : Fin r → Bool, ∏ t, f t (a t) := by
      simp only [paritySign, Finset.prod_mul_distrib, f]
    _ = ∏ t, ∑ b : Bool, f t b := (Fintype.prod_sum f).symm
    _ = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      rw [Fintype.sum_bool]
      dsimp only [f]
      cases hi : i k <;> cases hj : j k <;> simp_all [signB]

/-- Pairwise cancellation between distinct columns is enough, with no row-balance
condition or independence assumption on triples of columns. -/
lemma orthoOfCross {ι α : Type} [Fintype ι] [Fintype α] (X : α → ι → Bool)
    (h : ∀ i j, i ≠ j → (∑ a, signB (X a i) * signB (X a j)) = 0) : ortho X := by
  classical
  intro c
  calc
    _ = ∑ a, ∑ i, ∑ j, signB (X a i) * signB (X a j) * (c i * c j) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pow_two, Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = ∑ i, ∑ j, (∑ a, signB (X a i) * signB (X a j)) * (c i * c j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · have unit (a : α) : signB (X a i) * signB (X a i) = 1 := by
          cases X a i <;> simp [signB]
        simp only [unit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, pow_two]
      · intro j _ ne
        rw [h i j ne.symm, zero_mul]

lemma parityRestricted {ι : Type} [Fintype ι] {r : ℕ}
    (label : ι → Fin r → Bool) (inj : Function.Injective label) :
    ortho (fun (a : Fin r → Bool) i => parity a (label i)) :=
  orthoOfCross _ (fun _ _ h => parityOrthogonal (inj.ne h))

lemma parityOrtho (r : ℕ) : ortho (@parity r) :=
  parityRestricted (r := r) id Function.injective_id

end Sketch

/-! ## A finite model for the attainable sums -/

namespace Sketch

namespace Model

lemma mapSketch {ι G H : Type} [Fintype ι] [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (w : ι → G) (x : ι → Bool) :
    f (sketch w x) = sketch (fun i => f (w i)) x := by
  simp [sketch, map_sum, apply_ite f]

/-- Reducing the free coordinates modulo a sufficiently large number preserves all
equalities and inequalities on the given finite list. -/
lemma reduce {α T : Type} [Fintype α] [AddCommGroup T] [Fintype T] {n : ℕ}
    (a : α → (Fin n → ℤ) × T) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (f : (Fin n → ℤ) × T →+ H),
      ∀ x y, f (a x) = f (a y) ↔ a x = a y := by
  classical
  let d : α × α × Fin n → ℕ := fun t => ((a t.2.1).1 t.2.2 - (a t.1).1 t.2.2).natAbs
  let m := Finset.univ.sup d + 1
  let : NeZero m := ⟨Nat.succ_ne_zero _⟩
  let f : (Fin n → ℤ) × T →+ (Fin n → ZMod m) × T :=
    { toFun := fun z => (fun i => (z.1 i : ZMod m), z.2)
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp }
  refine ⟨(Fin n → ZMod m) × T, inferInstance, inferInstance, f, ?_⟩
  intro x y
  refine ⟨fun h => Prod.ext ?_ (congrArg (fun z : (Fin n → ZMod m) × T => z.2) h), congrArg f⟩
  funext i
  have eq : ((a x).1 i : ZMod m) = ((a y).1 i : ZMod m) :=
    congrFun (congrArg Prod.fst h) i
  have dv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp eq
  by_contra ne
  have lo := Int.natAbs_le_of_dvd_ne_zero dv (sub_ne_zero.mpr (Ne.symm ne))
  rw [Int.natAbs_natCast] at lo
  have hi : d (x,y,i) ≤ Finset.univ.sup d := Finset.le_sup (f := d) (Finset.mem_univ _)
  exact (Nat.not_succ_le_self _) (lo.trans hi)

end Model

/-- All Boolean subset-sum collisions in an arbitrary abelian group can be
reproduced in a finite abelian group. -/
lemma finiteModel {ι G : Type} [Fintype ι] [AddCommGroup G] (w : ι → G) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (v : ι → H),
      ∀ x y, sketch v x = sketch v y ↔ sketch w x = sketch w y := by
  classical
  let S := AddSubgroup.closure (Set.range w)
  let u : ι → S := fun i => ⟨w i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩
  have : AddGroup.FG S := by unfold S; infer_instance
  obtain ⟨n, J, instJ, p, hp, e, ⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod S
  let : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let E' : S ≃+ (Fin n → ℤ) × ((i : J) → ZMod (p i ^ e i)) :=
    E.trans (Finsupp.addEquivFunOnFinite.prodCongr (DirectSum.addEquivProd _))
  obtain ⟨H, instH, finH, f, hf⟩ := Model.reduce (fun x => E' (sketch u x))
  refine ⟨H, instH, finH, fun i => f (E' (u i)), ?_⟩
  intro x y
  have hu (z : ι → Bool) : S.subtype (sketch u z) = sketch w z := Model.mapSketch S.subtype u z
  have hv (z : ι → Bool) :
      f (E' (sketch u z)) = sketch (fun i => f (E' (u i))) z :=
    Model.mapSketch (f.comp E'.toAddMonoidHom) u z
  rw [← hv, ← hv, hf, E'.injective.eq_iff, ← hu, ← hu]
  exact ⟨congrArg _, fun h => Subtype.ext h⟩

end Sketch

/-! ## Fourier inversion and the mass on the image -/

namespace Sketch

namespace Inversion

lemma charProd {ι G : Type} [AddCommGroup G] (χ : AddChar G ℂ) (f : ι → G) (s : Finset ι) :
    ∏ i ∈ s, χ (f i) = χ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, AddChar.map_add_eq_mul]

variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]

lemma bitExpansion (χ : AddChar G ℂ) (q : ℝ) (g : G) (x : Bool) :
    mix q (twist x (χ g)) =
      ∑ y : Bool, (if y = x then 1 - (q : ℂ) else (q : ℂ)) *
        χ ((if y then g else 0) - (if x then g else 0)) := by
  rw [Fintype.sum_bool]
  cases x <;> simp [mix, twist, AddChar.map_neg_eq_conj, add_comm]

lemma expandSignal [DecidableEq ι] (q : ℝ) (w : ι → G) (x : ι → Bool) (χ : AddChar G ℂ) :
    signal q (fun i => χ (w i)) x =
    ∑ y : ι → Bool, (∏ i, if y i = x i then 1 - (q : ℂ) else (q : ℂ)) *
      χ (sketch w y - sketch w x) := by
  unfold signal
  simp_rw [bitExpansion]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [Finset.prod_mul_distrib, charProd, Finset.sum_sub_distrib]
  rfl

/-- Character orthogonality leaves only bit-vectors with the same sketch. -/
lemma sumSignal [DecidableEq ι] [DecidableEq G] (q : ℝ) (w : ι → G) (x : ι → Bool) :
    (∑ χ : AddChar G ℂ, signal q (fun i => χ (w i)) x) =
    ∑ y : ι → Bool, (∏ i, if y i = x i then 1 - (q : ℂ) else (q : ℂ)) *
      (if sketch w y = sketch w x then (Fintype.card G : ℂ) else 0) := by
  simp_rw [expandSignal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  simp only [sub_eq_zero]

end Inversion

/-- If x has no collision then only the empty flip set contributes. -/
lemma singletonFourier {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
    (q : ℝ) (w : ι → G) (x : ι → Bool)
    (alone : ∀ y, sketch w y = sketch w x → y = x) :
    (∑ χ : AddChar G ℂ, (signal q (fun i => χ (w i)) x).re) =
      (Fintype.card G : ℝ) * (1-q)^Fintype.card ι := by
  classical
  rw [← Complex.re_sum, Inversion.sumSignal, Fintype.sum_eq_single x]
  · simp only [if_true, Finset.prod_const, Finset.card_univ]
    rw [mul_comm]
    norm_cast
  · intro y ne
    rw [if_neg (mt (alone y) ne), mul_zero]

/-- Weighted count of words whose sketch agrees with that of x. -/
lemma sumFourier {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q : ℝ) (w : ι → G) (x : ι → Bool) :
    (∑ χ : AddChar G ℂ, (signal q (fun i => χ (w i)) x).re) =
    ∑ y ∈ Finset.univ.filter (fun y => sketch w y = sketch w x),
      (Fintype.card G : ℝ) * (∏ i, if y i = x i then 1-q else q) := by
  classical
  rw [← Complex.re_sum, Inversion.sumSignal, Complex.re_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro y _
  by_cases h : sketch w y = sketch w x
  · rw [if_pos h, if_pos h, mul_comm]
    have c : (∏ i, if y i = x i then 1 - (q : ℂ) else (q : ℂ)) =
        ((∏ i, if y i = x i then 1-q else q : ℝ) : ℂ) := by
      push_cast
      exact Finset.prod_congr rfl (fun i _ => by split <;> simp)
    rw [c]
    norm_cast
  · rw [if_neg h, if_neg h, mul_zero, Complex.zero_re]

/-- Every single possible word has probability at most (1-q)^m. -/
lemma countFourier {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q : ℝ} (pos : 0 ≤ q) (small : q ≤ 1/4) (w : ι → G) (x : ι → Bool) :
    (∑ χ : AddChar G ℂ, (signal q (fun i => χ (w i)) x).re) ≤
      (Fintype.card G : ℝ) * (1-q)^Fintype.card ι *
        ((Finset.univ.filter fun y => sketch w y = sketch w x).card : ℝ) := by
  rw [sumFourier, mul_comm _ (Nat.cast _)]
  refine Finset.sum_le_card_nsmul _ _ _ ?_ |>.trans_eq (nsmul_eq_mul ..)
  intro y _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod <;> intro i _ <;> split <;> linarith

end Sketch

namespace Sketch

open scoped ComplexConjugate

namespace Mass

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma dualSum (s : Finset G) (a : G) (ha : a ∈ s) :
    (∑ χ : AddChar G ℂ, χ a * conj (∑ b ∈ s, χ b)) = (Fintype.card G : ℂ) := by
  simp_rw [map_sum, Finset.mul_sum, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg]
  rw [Finset.sum_comm]
  simp [AddChar.sum_apply_eq_ite, sub_eq_zero, ha]

lemma dualEnergy (s : Finset G) :
    (∑ χ : AddChar G ℂ, ‖∑ b ∈ s, χ b‖ ^ 2) = s.card * (Fintype.card G : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ ∈ s, (Fintype.card G : ℂ) :=
      Finset.sum_congr rfl fun a ha => dualSum s a ha
    _ = _ := by simp

lemma supported (q : ℝ) (w : ι → G) :
    (∑ χ : AddChar G ℂ, signal q (fun i => χ (w i)) (fun _ => false) *
      conj (∑ b ∈ Finset.univ.image (sketch w), χ b)) = (Fintype.card G : ℂ) := by
  have prob := Inversion.expandSignal q w (fun _ => false) (1 : AddChar G ℂ)
  have zero : sketch w (fun _ => false) = 0 := by simp [sketch]
  simp [signal, mix, twist] at prob
  simp_rw [Inversion.expandSignal, zero, sub_zero, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  let p := fun y : ι → Bool => ∏ i, if y i = false then 1 - (q : ℂ) else (q : ℂ)
  calc
    _ = ∑ y : ι → Bool, p y * (Fintype.card G : ℂ) := by
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [← Finset.mul_sum, dualSum _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))]
    _ = _ := by rw [← Finset.sum_mul]; unfold p; rw [← prob, one_mul]

end Mass

/-- A sketch taking few values has a large squared Fourier norm at every real q. -/
lemma massFourier {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]
    [DecidableEq G] (q : ℝ) (w : ι → G) :
    (Fintype.card G : ℝ) ≤ ((Finset.univ.image (sketch w)).card : ℝ) *
      (∑ χ : AddChar G ℂ, ‖signal q (fun i => χ (w i)) (fun _ => false)‖ ^ 2) := by
  let s := Finset.univ.image (sketch w)
  let f := fun χ : AddChar G ℂ => signal q (fun i => χ (w i)) (fun _ => false)
  let g := fun χ : AddChar G ℂ => ∑ b ∈ s, χ b
  have lower : (Fintype.card G : ℝ) ≤ ∑ χ, ‖f χ‖ * ‖g χ‖ := by
    have h := norm_sum_le Finset.univ (fun χ => f χ * conj (g χ))
    have h1 : (∑ χ, f χ * conj (g χ)) = (Fintype.card G : ℂ) := Mass.supported q w
    simpa only [h1, Complex.norm_natCast, norm_mul, RCLike.norm_conj] using h
  have cs := (pow_le_pow_left₀ (Nat.cast_nonneg _) lower 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun χ => ‖f χ‖) (fun χ => ‖g χ‖))
  have hg : (∑ χ, ‖g χ‖ ^ 2) = s.card * (Fintype.card G : ℝ) := Mass.dualEnergy s
  rw [hg, ← mul_assoc, mul_comm _ (s.card : ℝ), sq] at cs
  exact le_of_mul_le_mul_right cs (by positivity)

end Sketch

/-! ## Controlling the size and phase of each factor -/

namespace Sketch

open scoped ComplexConjugate

/-- In a mixture biased towards one, the phase is controlled by the original energy. -/
lemma polarMix {q : ℝ} (pos : 0 ≤ q) (small : q ≤ 1/4) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : ℝ, t^2 ≤ 8*q^2*(1-z.re) ∧ ∀ b : Bool, mix q (twist b z) =
      (‖mix q z‖ : ℂ) * Complex.exp (((signB b * t : ℝ) : ℂ) * Complex.I) := by
  let w := mix q z
  have re : 1/2 ≤ w.re := by
    have low := (abs_le.mp (Complex.abs_re_le_norm z)).1
    rw [hz] at low
    simp [w, mix]
    nlinarith
  have hp : 0 < w.re := by linarith
  have angle : |w.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp)
  have ht : |w.arg| ≤ |w.im / w.re| := by
    rw [← Complex.tan_arg]
    have h := Real.le_tan (abs_nonneg _) angle
    refine h.trans ?_
    rcases le_total 0 w.arg with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact le_abs_self _
    · rw [abs_of_nonpos hneg, Real.tan_neg]
      exact neg_le_abs _
  have bound : |w.arg| ≤ 2*q*|z.im| := by
    apply ht.trans
    have im : w.im = q*z.im := by simp [w, mix]
    rw [abs_div, abs_of_pos hp, im, abs_mul, abs_of_nonneg pos, div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_left re (mul_nonneg pos (abs_nonneg z.im))]
  have square : z.im^2 ≤ 2*(1-z.re) := by
    rw [← Complex.sq_norm_sub_sq_re, hz]
    nlinarith [sq_nonneg (z.re-1)]
  refine ⟨w.arg, ?_, ?_⟩
  · have hs := pow_le_pow_left₀ (abs_nonneg _) bound 2
    rw [sq_abs, mul_pow, sq_abs] at hs
    refine hs.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left square (sq_nonneg q)]
  intro b
  cases b with
  | false =>
    simpa only [w, twist, signB, Bool.false_eq_true, if_false, one_mul] using
      (Complex.norm_mul_exp_arg_mul_I w).symm
  | true =>
    have e := congrArg (fun u : ℂ => conj u) (Complex.norm_mul_exp_arg_mul_I w).symm
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, mul_neg] at e
    simpa [w, twist, signB, mix] using e

end Sketch

namespace Sketch

open scoped ComplexConjugate

lemma dampMix {q : ℝ} (pos : 0 ≤ q) (small : q ≤ 1/4) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖mix q z‖ ≤ Real.exp (-(q * (1-z.re))/2) := by
  have re : (mix q z).re = 1-q+q*z.re := by simp [mix]
  have im : (mix q z).im = q*z.im := by simp [mix]
  have sq : ‖mix q z‖^2 = 1 - 2*q*(1-q)*(1-z.re) := by
    have h := Complex.sq_norm_sub_sq_re (mix q z)
    rw [re, im, mul_pow, ← Complex.sq_norm_sub_sq_re z, hz] at h
    linarith only [h]
  have gap : 0 ≤ 1-z.re := sub_nonneg.mpr ((Complex.re_le_norm z).trans hz.le)
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq, pow_two, ← Real.exp_add, show -(q*(1-z.re))/2 + -(q*(1-z.re))/2 =
    -(q*(1-z.re)) by ring]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have diff : 0 ≤ 1-2*q := by linarith
  linarith only [mul_nonneg (mul_nonneg pos diff) gap]

/-- Every sign choice gives exponential damping at frequencies of high energy. -/
lemma damp {ι : Type} [Fintype ι] {q : ℝ} (pos : 0 ≤ q) (small : q ≤ 1/4)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (x : ι → Bool) :
    ‖signal q z x‖ ≤ Real.exp (-(q * energy z)/2) := by
  unfold signal energy
  rw [norm_prod, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro i _
  have unit : ‖twist (x i) (z i)‖ = 1 := by cases x i <;> simp [twist, hz]
  have re : (twist (x i) (z i)).re = (z i).re := by cases x i <;> simp [twist]
  simpa only [re] using dampMix pos small unit

end Sketch

namespace Sketch

open Finset

lemma strongCos {ι α : Type} [Fintype ι] [Fintype α] {X : α → ι → Bool} (h : ortho X)
    (t : ι → ℝ) (small : ∑ i, (t i)^2 ≤ 1) :
    (Fintype.card α : ℝ) / 2 ≤ ∑ a, Real.cos (∑ i, signB (X a i) * t i) := by
  let f := fun a => ∑ i, signB (X a i) * t i
  have hb : (∑ a, f a ^ 2) ≤ (Fintype.card α : ℝ) := by
    change (∑ a, (∑ i, signB (X a i) * t i)^2) ≤ _
    rw [h t]
    exact (mul_le_mul_of_nonneg_left small (by positivity)).trans (mul_one _).le
  have e : (Fintype.card α : ℝ) / 2 ≤ ∑ a, (1 - (f a)^2 / 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
  exact e.trans (sum_le_sum (fun a _ => Real.one_sub_sq_div_two_le_cos))

lemma strongNear {ι α : Type} [Fintype ι] [Fintype α] {X : α → ι → Bool}
    (h : ortho X) {q L : ℝ} (pos : 0 ≤ q) (small : q ≤ 1/4) (scale : 32*q*L ≤ 1)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (near : q * energy z ≤ 4*L) :
    (Fintype.card α : ℝ) * (‖signal q z (fun _ => false)‖ / 2) ≤ ∑ a, (signal q z (X a)).re := by
  choose t low polar using fun i => polarMix pos small (hz i)
  have bound : ∑ i, (t i)^2 ≤ 1 := by
    calc
      _ ≤ ∑ i, 8*q^2*(1-(z i).re) := sum_le_sum (fun i _ => low i)
      _ = 8*q*(q * energy z) := by rw [← Finset.mul_sum]; unfold energy; ring
      _ ≤ 8*q*(4*L) := mul_le_mul_of_nonneg_left near (by positivity)
      _ ≤ 1 := by linarith
  let R := ∏ i, ‖mix q (z i)‖
  have factor (a : α) : (signal q z (X a)).re =
      R * Real.cos (∑ i, signB (X a i) * t i) := by
    simp only [signal, polar, Finset.prod_mul_distrib, ← Complex.exp_sum,
      ← Complex.ofReal_prod, ← Finset.sum_mul, ← Complex.ofReal_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, R]
  simp_rw [factor]
  rw [← Finset.mul_sum]
  have same : ‖signal q z (fun _ => false)‖ = R := by
    unfold signal
    rw [norm_prod]
    simp [twist, R]
  rw [same, show (Fintype.card α : ℝ) * (R / 2) = R * ((Fintype.card α : ℝ) / 2) by ring]
  exact mul_le_mul_of_nonneg_left (strongCos h t bound)
    (prod_nonneg fun _ _ => norm_nonneg _)

/-- Keep half of the full Fourier magnitude, up to a uniform exponential tail. -/
lemma strongBand {ι α : Type} [Fintype ι] [Fintype α] {X : α → ι → Bool}
    (h : ortho X) {q L : ℝ} (pos : 0 ≤ q) (small : q ≤ 1/4) (scale : 32*q*L ≤ 1)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (Fintype.card α : ℝ) * (‖signal q z (fun _ => false)‖ / 2 - 2*Real.exp (-2*L)) ≤
      ∑ a, (signal q z (X a)).re := by
  by_cases near : q * energy z ≤ 4*L
  · exact le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
      (strongNear h pos small scale z hz near)
  have tail : ‖signal q z (fun _ => false)‖ ≤ Real.exp (-2*L) :=
    (damp pos small z hz _).trans (Real.exp_le_exp.mpr (by linarith))
  have far : -(Fintype.card α : ℝ)*Real.exp (-2*L) ≤ ∑ a, (signal q z (X a)).re := by
    calc
      _ = ∑ _a : α, -Real.exp (-2*L) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun a _ => ?_
        apply (abs_le.mp _).1
        refine (Complex.abs_re_le_norm _).trans ((damp pos small z hz (X a)).trans ?_)
        exact Real.exp_le_exp.mpr (by linarith)
  refine le_trans ?_ far
  rw [neg_mul (Fintype.card α : ℝ), ← mul_neg (Fintype.card α : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [Real.exp_pos (-2*L)]

end Sketch

/-! ## A positive proportion of rows with collisions -/

namespace Sketch

/-- A Bernoulli parameter that suppresses both the large-energy frequencies
and the empty set of flips. -/
lemma sharpParams {m g s : ℕ} (size : g ≤ 2^s) (big : 128*(s+1)^2 ≤ m) :
    ∃ q L : ℝ, 0 ≤ q ∧ q ≤ 1/4 ∧ 32*q*L ≤ 1 ∧
      (g : ℝ)*Real.exp (-2*L) < 1/7 ∧ (g : ℝ)*(1-q)^m < 1/7 := by
  let L : ℝ := s+1
  let q : ℝ := 1/(32*L)
  have hl : 1 ≤ L := by simp [L]
  have pl : 0 < L := by linarith
  have pq : 0 ≤ q := by unfold q; positivity
  have sq : q ≤ 1/4 := by
    unfold q
    apply (div_le_iff₀ (by positivity : 0 < 32*L)).mpr
    linarith
  have unit : 32*q*L = 1 := by unfold q; field_simp
  have hg : (g : ℝ) ≤ Real.exp (s : ℝ) := by
    calc
      _ ≤ (2 : ℝ)^s := by exact_mod_cast size
      _ ≤ (Real.exp 1)^s := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = Real.exp (s : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have dec : (g : ℝ)*Real.exp (-2*L) < 1/7 := by
    calc
      _ ≤ Real.exp (s : ℝ)*Real.exp (-2*L) :=
        mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
      _ = Real.exp ((s : ℝ) + -2*L) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1+1)) := Real.exp_le_exp.mpr (by unfold L; linarith)
      _ < 1/7 := by
        rw [Real.exp_neg, Real.exp_add, inv_eq_one_div, one_div_lt_one_div (by norm_num) (by positivity)]
        nlinarith [Real.exp_one_gt_d9]
  refine ⟨q,L,pq,sq,unit.le,dec,?_⟩
  have hm : 128*L^2 ≤ (m : ℝ) := by unfold L; exact_mod_cast big
  have hm' : 2*L ≤ (m : ℝ)*q := by
    unfold q
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : 0 < 32*L)]
    nlinarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg g)) dec
  calc
    (1-q)^m ≤ (Real.exp (-q))^m :=
      pow_le_pow_left₀ (by linarith) (by linarith only [Real.add_one_le_exp (-q)]) _
    _ = Real.exp ((m : ℝ)*(-q)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-2*L) := Real.exp_le_exp.mpr (by linarith)

end Sketch

namespace Sketch

open Finset

lemma normFixed {ι : Type} [Fintype ι] (q : ℝ) (z : ι → ℂ) (x : ι → Bool) :
    ‖signal q z x‖ = ‖signal q z (fun _ => false)‖ := by
  unfold signal
  rw [norm_prod, norm_prod]
  refine prod_congr rfl fun i _ => ?_
  cases x i
  · rfl
  · simpa [mix, twist] using (RCLike.norm_conj (mix q (z i)))

lemma fractionBound {A K g D J E p : ℝ} (ha : 0 < A) (hk : 0 < K) (hg : 0 ≤ g)
    (mass : K ≤ g*D) (tail : g*E < 1/7) (low : g*p < 1/7)
    (both : A*(D/2 - K*(2*E)) ≤ A*(K*p) + J*D) : A < 16*J := by
  have gd : 0 < g*D := hk.trans_le mass
  by_contra! no
  have h := mul_le_mul_of_nonneg_left both hg
  have h₁ := mul_lt_mul_of_pos_left tail (mul_pos ha hk)
  have h₂ := mul_lt_mul_of_pos_left low (mul_pos ha hk)
  have h₃ := mul_le_mul_of_nonneg_right no gd.le
  have h₄ := mul_le_mul_of_nonneg_left mass ha.le
  nlinarith only [h, h₁, h₂, h₃, h₄, mul_pos ha hk]

/-- At least a fixed proportion of an orthogonal family has a second preimage.
Only the number of attainable sums is bounded. -/
theorem manyFinite {ι G α : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    [Fintype G] [DecidableEq G] [Fintype α] [Nonempty α] {X : α → ι → Bool}
    (h : ortho X) {s : ℕ} (w : ι → G) (size : (univ.image (sketch w)).card ≤ 2^s)
    (big : 128*(s+1)^2 ≤ Fintype.card ι) :
    ∃ B : Finset α, Fintype.card α < 16*B.card ∧
      ∀ a ∈ B, ∃ y, y ≠ X a ∧ sketch w y = sketch w (X a) := by
  classical
  obtain ⟨q, L, pos, small, scale, tiny, light⟩ := sharpParams size big
  let B := univ.filter (fun a => ∃ y, y ≠ X a ∧ sketch w y = sketch w (X a))
  refine ⟨B, ?_, fun _ ha => (mem_filter.mp ha).2⟩
  let K := (Fintype.card G : ℝ)
  let A := (Fintype.card α : ℝ)
  let p := (1-q)^Fintype.card ι
  let z := fun (χ : AddChar G ℂ) i => χ (w i)
  let d := fun χ => ‖signal q (z χ) (fun _ => false)‖
  let D := ∑ χ, d χ
  let f := fun χ a => (signal q (z χ) (X a)).re
  have mass : K ≤ ((univ.image (sketch w)).card : ℝ)*D := by
    refine le_trans (massFourier q w) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine sum_le_sum fun χ _ => ?_
    have en : 0 ≤ energy (z χ) := by
      refine sum_nonneg fun i _ => sub_nonneg.mpr ?_
      exact (Complex.re_le_norm _).trans (AddChar.norm_apply χ (w i)).le
    have le : d χ ≤ 1 := (damp pos small _ (fun i => AddChar.norm_apply χ (w i)) _).trans
      (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg pos en]))
    exact pow_le_of_le_one (norm_nonneg _) le (by decide : (2:ℕ) ≠ 0)
  have lower : A*(D/2 - K*(2*Real.exp (-2*L))) ≤ ∑ a, ∑ χ, f χ a := by
    have b := Finset.sum_le_sum (s := Finset.univ) fun χ _ =>
      strongBand h pos small scale (z χ) (fun i => AddChar.norm_apply χ (w i))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      card_univ, AddChar.card_eq, nsmul_eq_mul] at b
    rw [Finset.sum_comm]
    exact b
  have hp : 0 ≤ K*p := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  have upper (a : α) : ∑ χ, f χ a ≤ K*p + (if a ∈ B then D else 0) := by
    by_cases ha : a ∈ B
    · rw [if_pos ha]
      refine le_trans ?_ (le_add_of_nonneg_left hp)
      exact sum_le_sum fun χ _ => (Complex.re_le_norm _).trans_eq (normFixed q (z χ) (X a))
    · have alone : ∀ y, sketch w y = sketch w (X a) → y = X a := by
        intro y eq
        by_contra ne
        exact ha (mem_filter.mpr ⟨mem_univ _, y, ne, eq⟩)
      rw [if_neg ha, add_zero]
      exact (singletonFourier q w _ alone).le
  have b := lower.trans (sum_le_sum fun a _ => upper a)
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at b
  have c := fractionBound (A:=A) (K:=K) (J:=(B.card:ℝ)) (by unfold A; positivity)
    (by unfold K; positivity) (by positivity) mass tiny light b
  unfold A at c
  exact_mod_cast c

end Sketch

namespace Sketch

/-- Extending a word by zero outside a slice preserves its additive sketch. -/
lemma sliceSize {ι ℓ G : Type} [Fintype ι] [Fintype ℓ] [DecidableEq ι] [DecidableEq ℓ]
    [AddCommGroup G] [DecidableEq G] (w : ι → G) (e : ℓ → ι) (inj : Function.Injective e) :
    (Finset.univ.image (sketch (w ∘ e))).card ≤ (Finset.univ.image (sketch w)).card := by
  apply Finset.card_le_card
  intro g hg
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hg
  refine Finset.mem_image.mpr ⟨Function.extend e x (fun _ => false), Finset.mem_univ _, ?_⟩
  unfold sketch
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
  · rw [Finset.sum_image inj.injOn]
    simp only [inj.extend_apply, Function.comp_apply]
  · intro i _ hi
    have h : ¬∃ j, e j = i := by simpa using hi
    simp [Function.extend_apply' _ _ _ h]

/-- Arrange distinct coordinates into a rectangular grid. -/
lemma grid {ι : Type} [Fintype ι] {b m : ℕ} (size : b*m ≤ Fintype.card ι) :
    ∃ e : Fin b → Fin m → ι, Function.Injective (Function.uncurry e) := by
  have h : Fintype.card (Fin b × Fin m) ≤ Fintype.card ι := by simpa using size
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨fun i j => f (i, j), f.injective⟩

end Sketch

namespace Sketch

open Finset

/-- Transfer the fraction estimate to arbitrary abelian groups. -/
theorem many {ι G α : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    [DecidableEq G] [Fintype α] [Nonempty α] {X : α → ι → Bool}
    (h : ortho X) {s : ℕ} (w : ι → G) (size : (univ.image (sketch w)).card ≤ 2^s)
    (big : 128*(s+1)^2 ≤ Fintype.card ι) :
    ∃ B : Finset α, Fintype.card α < 16*B.card ∧
      ∀ a ∈ B, ∃ y, y ≠ X a ∧ sketch w y = sketch w (X a) := by
  classical
  obtain ⟨H, ag, fin, v, eq⟩ := finiteModel w
  let f : G → H := fun g => sketch v (Function.invFun (sketch w) g)
  have factor : sketch v = f ∘ sketch w := by
    funext x
    exact (eq _ _).mpr (Function.invFun_eq ⟨x, rfl⟩).symm
  have bound : (univ.image (sketch v)).card ≤ 2^s := by
    rw [factor, ← image_image]
    exact card_image_le.trans size
  obtain ⟨B, large, collide⟩ := manyFinite h v bound big
  refine ⟨B, large, fun a ha => ?_⟩
  obtain ⟨y, hy, hit⟩ := collide a ha
  exact ⟨y, hy, (eq _ _).mp hit⟩

lemma manyOnSlice {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    [DecidableEq G] {s r : ℕ} (w : (Fin r → Bool) → G)
    (size : (univ.image (sketch w)).card ≤ 2^s)
    (big : 128*(s+1)^2 ≤ Fintype.card ι) (e : ι → Fin r → Bool) (inj : Function.Injective e) :
    ∃ B : Finset (Fin r → Bool), Fintype.card (Fin r → Bool) < 16*B.card ∧
      ∀ a ∈ B, ∃ y, y ≠ parity a ∘ e ∧ sketch (w ∘ e) y = sketch (w ∘ e) (parity a ∘ e) :=
  many (parityRestricted e inj) (w ∘ e) ((sliceSize w e inj).trans size) big

end Sketch

/-! ## Disjoint blocks and additional probes -/

namespace Sketch

open Finset

/-- Count incidences to find one row admitting local changes on many blocks. -/
private lemma denseRow {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [Nonempty β]
    (B : β → Finset α) (large : ∀ b, Fintype.card α < 16 * (B b).card) :
    ∃ a : α, Fintype.card β < 16 * (univ.filter fun b => a ∈ B b).card := by
  have count : (∑ b, (B b).card) = ∑ a : α, (univ.filter fun b => a ∈ B b).card := by
    calc
      _ = ∑ b, ∑ a, if a ∈ B b then (1 : ℕ) else 0 :=
        sum_congr rfl fun b _ => card_eq_sum_ite (subset_univ _)
      _ = _ := by rw [sum_comm]; simp
  have total : (∑ _a : α, Fintype.card β) <
      ∑ a : α, 16 * (univ.filter fun b => a ∈ B b).card := by
    rw [← mul_sum, ← count, mul_sum]
    calc
      _ = ∑ _b : β, Fintype.card α := by simp [Nat.mul_comm]
      _ < _ := sum_lt_sum_of_nonempty univ_nonempty (fun b _ => large b)
  obtain ⟨a, _, ha⟩ := exists_lt_of_sum_lt total
  exact ⟨a, ha⟩

/-- If every block meets S, choosing a point in each block injects the blocks into S. -/
private lemma missedBlock {β ι ℓ : Type} (e : β → ℓ → ι)
    (inj : Function.Injective (Function.uncurry e)) (F : Finset β) (S : Finset ι)
    (lt : S.card < F.card) : ∃ b ∈ F, ∀ j, e b j ∉ S := by
  classical
  by_contra! h
  choose j hj using fun b : ↥F => h b.val b.property
  let f : ↥F → ↥S := fun b => ⟨e b.val (j b), hj b⟩
  have finj : Function.Injective f := by
    intro b c eq
    have pair : (b.val, j b) = (c.val, j c) := inj (congrArg Subtype.val eq)
    exact Subtype.ext (congrArg Prod.fst pair)
  apply (not_le_of_gt lt)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f finj

/-- Extend a local collision to the ambient sketch, preserving all other coordinates. -/
private lemma liftBlock {ι ℓ G : Type} [Fintype ι] [Fintype ℓ] [DecidableEq ι]
    [AddCommGroup G] (w : ι → G) (x : ι → Bool) (e : ℓ → ι) (inj : Function.Injective e)
    (y : ℓ → Bool) (neq : y ≠ x ∘ e) (same : sketch (w ∘ e) y = sketch (w ∘ e) (x ∘ e))
    (S : Finset ι) (miss : ∀ j, e j ∉ S) :
    ∃ z, z ≠ x ∧ sketch w z = sketch w x ∧ ∀ i ∈ S, z i = x i := by
  let z := Function.extend e y x
  have onBlock (j : ℓ) : z (e j) = y j := inj.extend_apply y x j
  have offBlock (i : ι) (hi : ¬∃ j, e j = i) : z i = x i :=
    Function.extend_apply' y x i hi
  refine ⟨z, ?_, ?_, ?_⟩
  · intro eq
    exact neq (funext fun j => (onBlock j).symm.trans (congrFun eq (e j)))
  · apply sub_eq_zero.mp
    unfold sketch
    rw [← sum_sub_distrib, ← sum_subset (subset_univ (univ.image e)) (by
      intro i _ hi
      have out : ¬∃ j, e j = i := by simpa using hi
      rw [offBlock i out, sub_self])]
    rw [sum_image inj.injOn]
    simpa only [onBlock, Function.comp_apply, sum_sub_distrib, sketch] using sub_eq_zero.mpr same
  · intro i hi
    apply offBlock
    rintro ⟨j, rfl⟩
    exact miss j hi

/-- One row has a sketch collision avoiding any chosen set of at most one coordinate
per sixteen disjoint blocks. -/
lemma windows {ι α β ℓ G : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype ℓ]
    [DecidableEq ι] [DecidableEq α] [Nonempty α] [Nonempty β] [AddCommGroup G]
    (w : ι → G) (X : α → ι → Bool) (e : β → ℓ → ι)
    (inj : Function.Injective (Function.uncurry e))
    (many : ∀ b, ∃ B : Finset α, Fintype.card α < 16 * B.card ∧
      ∀ a ∈ B, ∃ y : ℓ → Bool, y ≠ X a ∘ e b ∧
        sketch (w ∘ e b) y = sketch (w ∘ e b) (X a ∘ e b)) :
    ∃ a, ∀ S : Finset ι, 16 * S.card ≤ Fintype.card β →
      ∃ z, z ≠ X a ∧ sketch w z = sketch w (X a) ∧ ∀ i ∈ S, z i = X a i := by
  choose B large collisions using many
  obtain ⟨a, ha⟩ := denseRow B large
  refine ⟨a, fun S hS => ?_⟩
  obtain ⟨b, hb, miss⟩ := missedBlock e inj (univ.filter fun b => a ∈ B b) S (by omega)
  obtain ⟨y, neq, same⟩ := collisions b a (mem_filter.mp hb).2
  have emb : Function.Injective (e b) := by
    intro i j eq
    have pair : (b, i) = (b, j) := inj eq
    exact congrArg Prod.snd pair
  exact liftBlock w (X a) (e b) emb y neq same S miss

end Sketch

/-! ## NAND codes for the selected rows -/

namespace Sketch

open NandCube

namespace ParityProof

open NandCube.MaskProof

/-- Append a four-NAND exclusive-or with one address bit. -/
lemma appendXor {r : ℕ} (g : Gates) (j : Fin r) :
    ∃ t : Gates, t.length = g.length + 4 ∧
      ∀ i : Fin r → Bool, outG t i = Bool.xor (outG g i) (i j) := by
  let u := g ++ [(pos r g, j.val + 2)]
  let v := u ++ [(pos r g, pos r u)]
  let w := v ++ [(j.val + 2, pos r u)]
  refine ⟨w ++ [(pos r v, pos r w)], ?_, ?_⟩
  · simp [w, v, u]
  intro i
  have hu : outG u i = !(outG g i && i j) := by
    unfold u
    rw [nand, readLast, readVar]
  have hv : outG v i = !(outG g i && outG u i) := by
    unfold v
    rw [nand, readLast]
    unfold u
    rw [keep]
  have hw : outG w i = !(i j && outG u i) := by
    unfold w
    rw [nand, readVar]
    unfold v
    rw [keep]
  have hkeep : wire w i (pos r v) = outG v i := keep v _ i
  rw [nand, hkeep, readLast, hv, hw, hu]
  cases outG g i <;> cases i j <;> rfl

lemma accumulate {r : ℕ} (a : Fin r → Bool) (js : List (Fin r)) :
    ∃ g : Gates, g.length ≤ 4 * js.length + 1 ∧ ∀ i : Fin r → Bool,
      outG g i = (js.map (fun j => a j && i j)).foldl Bool.xor false := by
  induction js using List.reverseRecOn with
  | nil =>
    refine ⟨[(1,1)], by simp, fun i => ?_⟩
    change outG ([] ++ [(1,1)]) i = false
    rw [inv, readTrue]
    rfl
  | append_singleton js j ih =>
    obtain ⟨g, hg, he⟩ := ih
    cases ha : a j with
    | false =>
      refine ⟨g, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      intro i
      rw [he, List.map_append, List.foldl_append]
      simp [ha]
    | true =>
      obtain ⟨t, ht, eq⟩ := appendXor g j
      refine ⟨t, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      intro i
      rw [eq, he, List.map_append, List.foldl_append]
      simp [ha]

end ParityProof

/-- A homogeneous parity on r variables is computable by at most 4r+1 gates. -/
lemma parityGTight {r : ℕ} (a : Fin r → Bool) :
    ∃ gs : Gates, gs.length ≤ 4*r+1 ∧ ∀ i : Fin r → Bool, outG gs i = parity a i := by
  obtain ⟨gs, hg, eq⟩ := ParityProof.accumulate a (List.ofFn (fun j : Fin r => j))
  rw [List.length_ofFn] at hg
  refine ⟨gs, hg, fun i => ?_⟩
  rw [eq, List.map_ofFn]
  rfl

end Sketch

namespace Sketch

open NandCube

lemma parityPointers (r : ℕ) : 5*r+3 < 2^(4*(r+1)) := by
  induction r with
  | zero => decide
  | succ k ih =>
    rw [show 4*(k.succ+1) = 4*(k+1)+4 by omega, pow_add, show (2:ℕ)^4 = 16 by decide]
    omega

/-- An easy endpoint for every parity mask, including arity zero. -/
lemma parityTable {n r : ℕ} (hn : 1000000 ≤ n) (hr : r+r ≤ n) (a : Fin r → Bool) :
    ∃ t : List Bool, t.length = 2^r ∧
      (∀ i : Fin r → Bool, NandCube.bit t (List.ofFn i) = parity a i) ∧
      NandCube.Fits r ((r+1)*n^3) t := by
  obtain ⟨t, ht, val⟩ := tbl (parity a)
  obtain ⟨gs, hg, out⟩ := parityGTight a
  have room : r+2+gs.length < 2^(4*(r+1)) :=
    lt_of_le_of_lt (by omega : r+2+gs.length ≤ 5*r+3) (parityPointers r)
  obtain ⟨c, hc, ev⟩ := encodeG (n := r) gs room
  refine ⟨t, ht, val, c, ?_, ?_⟩
  · have hsq : 100 ≤ n^2 :=
      le_trans (show 100 ≤ (10:ℕ)^2 by decide) (Nat.pow_le_pow_left (by omega) _)
    have hcube : 100*n ≤ n^3 := by
      rw [pow_succ n 2]
      exact Nat.mul_le_mul_right _ hsq
    rw [hc, show 8*(r+1)*gs.length = (r+1)*(8*gs.length) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro l hl
    obtain ⟨i, rfl⟩ : ∃ i : Fin r → Bool, l = List.ofFn i := by
      subst r
      exact ⟨l.get, (List.ofFn_get _).symm⟩
    rw [ev, out, val]

end Sketch

/-! ## State certificates and erroneous full inputs -/

namespace Sketch

open Finset NandCube

variable {G α : Type} [AddCommGroup G] [DecidableEq G] {n r s t : ℕ}

/-- The parity is chosen before the set of additional bit positions.
The colliding word may depend on that set. -/
theorem robustParity (w : (Fin r → Bool) → G)
    (size : (univ.image (sketch w)).card ≤ 2^s)
    (big : (16*t+1)*(128*(s+1)^2) ≤ 2^r) :
    ∃ a : Fin r → Bool, ∀ S : Finset (Fin r → Bool), S.card ≤ t →
      ∃ z, z ≠ parity a ∧ sketch w z = sketch w (parity a) ∧
        ∀ i ∈ S, z i = parity a i := by
  obtain ⟨e, inj⟩ := grid (ι := Fin r → Bool) (b := 16*t+1) (m := 128*(s+1)^2)
    (by simpa using big)
  have he (b) : Function.Injective (e b) := fun _ _ h => congrArg Prod.snd
    (inj (show Function.uncurry e (b, _) = Function.uncurry e (b, _) from h))
  obtain ⟨a, avoid⟩ := windows w (@parity r) e inj (fun b =>
    manyOnSlice w size (by simp) (e b) (he b))
  exact ⟨a, fun S hs => avoid S (by rw [Fintype.card_fin]; omega)⟩

omit [DecidableEq G] in
/-- Equality of an additive sum and a small set of raw bits suffices to
determine the complete state at the end of the designated input block.
The determining set may depend on the entire block. -/
def Certified (start : α) (step : α → Bool → α) (w : (Fin r → Bool) → G) (t : ℕ) : Prop :=
  ∀ x : List Bool, x.length = 2^r → ∃ S : Finset (Fin r → Bool), S.card ≤ t ∧
    ∀ y : List Bool, y.length = 2^r →
      sketch w (fun i => bit y (List.ofFn i)) = sketch w (fun i => bit x (List.ofFn i)) →
      (∀ i ∈ S, bit y (List.ofFn i) = bit x (List.ofFn i)) →
      stateAfter start step r x = stateAfter start step r y

theorem certifiedCollision (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (w : (Fin r → Bool) → G) (size : (univ.image (sketch w)).card ≤ 2^s)
    (big : (16*t+1)*(128*(s+1)^2) ≤ 2^r)
    (start : α) (step : α → Bool → α)
    (model : Certified start step w t) :
    ∃ x y : List Bool, x.length = 2^r ∧ y.length = 2^r ∧ x ≠ y ∧
      Fits r ((r+1)*n^3) x ∧ stateAfter start step r x = stateAfter start step r y := by
  obtain ⟨a, avoid⟩ := robustParity w size big
  obtain ⟨x, hx, xval, easy⟩ := parityTable hn hr a
  obtain ⟨S, hs, cert⟩ := model x hx
  obtain ⟨Y, ne, eq, agree⟩ := avoid S hs
  obtain ⟨y, hy, yval⟩ := tbl Y
  have diff : x ≠ y := by
    intro same
    apply ne
    funext i
    rw [← yval, ← same, xval]
  refine ⟨x, y, hx, hy, diff, easy, ?_⟩
  apply cert y hy
  · rw [funext xval, funext yval, eq]
  · intro i hi
    rw [yval, xval]
    exact agree i hi

/-- Error lower bound for arbitrary deterministic continuations. -/
theorem certifiedErrors (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (w : (Fin r → Bool) → G) (size : (univ.image (sketch w)).card ≤ 2^s)
    (big : (16*t+1)*(128*(s+1)^2) ≤ 2^r)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (model : Certified start step w t) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ v ∈ W, v.length = 2^n ∧ ¬(out (v.foldl step start) = true ↔ Fits n ((n+1)^4) v) := by
  obtain ⟨x, y, hx, hy, diff, easy, merge⟩ := certifiedCollision hn hr w size big start step model
  exact collisionErrors hn hr start step out hx hy diff easy merge

/-- Necessary tradeoff at a single width for an exact ordered recognizer. -/
theorem certificateLowerBound (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (w : (Fin r → Bool) → G) (size : (univ.image (sketch w)).card ≤ 2^s)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (model : Certified start step w t) (correct : CorrectAt n start step out) :
    2^r < (16*t+1)*(128*(s+1)^2) := by
  by_contra! big
  obtain ⟨W, hw, wrong⟩ := certifiedErrors hn hr w size big start step out model
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hw)
  exact (wrong x hx).2 (correct x (wrong x hx).1)

end Sketch


namespace Sketch

open Finset Filter NandCube

lemma largeEnough (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, (16*r^k+1)*(128*(r^k+1)^2) ≤ 2^r := by
  have hd := tendsto_pow_const_div_const_pow_of_one_lt (3*k) (show (1:ℝ) < 2 by norm_num)
  filter_upwards [hd.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 8704 by norm_num)),
    eventually_ge_atTop (1:ℕ)] with r small hr
  have h : (r:ℝ)^(3*k) / 2^r < 1 / 8704 := small
  rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm] at h
  have bound : 8704*r^(3*k) ≤ (2:ℕ)^r := by exact_mod_cast h.le
  have pos : 1 ≤ r^k := Nat.one_le_pow _ _ hr
  calc
    _ ≤ (17*r^k)*(128*(2*r^k)^2) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = 8704*r^(3*k) := by rw [Nat.mul_comm 3 k, pow_mul]; ring
    _ ≤ _ := bound

/-- At every sufficiently large even width, this model satisfies the easy
collision conclusion with no condition on the time used by the scanner. -/
theorem polynomialCollision (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ {G α : Type} [AddCommGroup G] [DecidableEq G]
      (w : (Fin r → Bool) → G) (_ : (univ.image (sketch w)).card ≤ 2^(r^k))
      (start : α) (step : α → Bool → α) (_ : Certified start step w (r^k)),
      ∃ x y : List Bool, x.length = 2^r ∧ y.length = 2^r ∧ x ≠ y ∧
        Fits r ((r+1)*(r+r)^3) x ∧ stateAfter start step r x = stateAfter start step r y := by
  filter_upwards [largeEnough k, eventually_ge_atTop (500000:ℕ)] with r bound hr
  intro G α ag de w size start step model
  exact certifiedCollision (by omega : 1000000 ≤ r+r) le_rfl w size bound start step model

end Sketch
