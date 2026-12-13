import PNPNandCollisionErrors

/-!
# Adaptive ordered products, their fibres and NAND recognition

Credit to @ipt01titus. The NAND encoding follows @NotoriousPyro's definition
in the Left to Solve ordered recognition problem. See PNPNandOrderedProducts.md.
The hypotheses below constrain observations of one input block. This file does
not assert that an arbitrary efficient update has such a representation.

* OrderedScan.sym3, sym4, affine5 give ordered product-one bounds.
* OrderedScan.Protocol.largeFibre allows adaptive product queries and single bits.
* OrderedScan.layersForce and layeredMultiplicity handle group extensions.
* OrderedScan.protocolErrors counts wrong answers on completed NAND tables.
* OrderedScan.adaptiveFourBound, adaptiveFiveBound and adaptiveLayersBound
  state the resulting necessary conditions for exact ordered recognition.
-/

/-! ## Ordered product-one subsequences and extensions -/

namespace OrderedScan

/-- Every list of at least d elements has a nonempty subsequence,
in the original order, whose product is the identity. -/
def Forces (G : Type) [Group G] (d : ℕ) : Prop :=
  ∀ l : List G, d ≤ l.length → ∃ u : List G, u.Sublist l ∧ u ≠ [] ∧ u.prod = 1

end OrderedScan

namespace OrderedScan

private theorem projectWord {G Q : Type} [Group G] [Group Q] {b : ℕ}
    (f : G →* Q) (h : Forces Q b) (l : List G) (hl : b ≤ l.length) :
    ∃ w : List G, w.Sublist l ∧ w ≠ [] ∧ f w.prod = 1 := by
  obtain ⟨v, hv, ne, one⟩ := h (l.map f) (by simpa only [List.length_map] using hl)
  obtain ⟨w, hw, rfl⟩ := List.sublist_map_iff.mp hv
  exact ⟨w, hw, fun e => ne (by simp [e]), (map_list_prod f w).trans one⟩

/-- A bound for the target group pulls back along an injective homomorphism. -/
theorem transfer {G Q : Type} [Group G] [Group Q] (f : G →* Q)
    (inj : Function.Injective f) {d : ℕ} (h : Forces Q d) : Forces G d := by
  intro l hl
  obtain ⟨w, hw, ne, one⟩ := projectWord f h l hl
  exact ⟨w, hw, ne, inj (one.trans (map_one f).symm)⟩

/-- Choose a nonempty subword in each of a sequence of disjoint blocks,
and remember its product in the kernel. Every subsequence of those
products lifts back to a subsequence of at least the same length. -/
private theorem compressBlocks {G Q : Type} [Group G] [Group Q] {b : ℕ}
    (f : G →* Q) (quot : Forces Q b) (a : ℕ) (l : List G) (hl : a*b ≤ l.length) :
    ∃ k : List f.ker, a ≤ k.length ∧ ∀ t : List f.ker, t.Sublist k →
      ∃ w : List G, w.Sublist l ∧ t.length ≤ w.length ∧ w.prod = (t.prod : G) := by
  induction a generalizing l with
  | zero =>
    refine ⟨[], le_rfl, ?_⟩
    intro t ht
    cases ht
    exact ⟨[], List.nil_sublist _, le_rfl, rfl⟩
  | succ a ih =>
    rw [Nat.succ_mul] at hl
    obtain ⟨u, hu, une, one⟩ := projectWord f quot (l.take b)
      (by rw [List.length_take]; omega)
    let z : f.ker := ⟨u.prod, one⟩
    obtain ⟨k, hk, liftk⟩ := ih (l.drop b) (by rw [List.length_drop]; omega)
    refine ⟨z :: k, Nat.succ_le_succ hk, ?_⟩
    intro t ht
    rcases List.sublist_cons_iff.mp ht with skip | ⟨r, rfl, hr⟩
    · obtain ⟨w, hw, hlen, eq⟩ := liftk _ skip
      exact ⟨w, hw.trans (List.drop_sublist _ _), hlen, eq⟩
    · obtain ⟨w, hw, hlen, eq⟩ := liftk r hr
      refine ⟨u ++ w, ?_, ?_, ?_⟩
      · simpa only [List.take_append_drop] using hu.append hw
      · have hpos : 0 < u.length := List.length_pos_iff.mpr une
        rw [List.length_cons, List.length_append]
        omega
      · simp [z, eq]

/-- Multiply the two ordered product-one bounds across a group extension.
Surjectivity is not needed. -/
theorem extension {G Q : Type} [Group G] [Group Q] {a b : ℕ}
    (f : G →* Q) (kernel : Forces f.ker a) (quot : Forces Q b) : Forces G (a*b) := by
  intro l hl
  obtain ⟨k, hk, liftk⟩ := compressBlocks f quot a l hl
  obtain ⟨t, ht, ne, one⟩ := kernel k hk
  obtain ⟨w, hw, hlen, eq⟩ := liftk t ht
  refine ⟨w, hw, List.length_pos_iff.mp (lt_of_lt_of_le (List.length_pos_iff.mpr ne) hlen), ?_⟩
  simpa [one] using eq

end OrderedScan

/-! ## Elementary abelian groups and powers -/

namespace OrderedScan

namespace PrimeLayer

open MvPolynomial

/-- Chevalley–Warning supplies a nonzero selector whose support sums to zero.
The zero assignment is one solution and the number of solutions is divisible by p. -/
lemma zeroPattern {p m d : ℕ} [Fact p.Prime] (w : Fin m → Fin d → ZMod p)
    (big : 1 + d * (p-1) ≤ m) :
    ∃ t : Fin m → ZMod p, t ≠ 0 ∧
      ∀ j, (∑ i, if t i = 0 then 0 else w i j) = 0 := by
  let f : Fin d → MvPolynomial (Fin m) (ZMod p) :=
    fun j => ∑ i, C (w i j) * X i ^ (p - 1)
  have deg : (∑ j, (f j).totalDegree) < Fintype.card (Fin m) := by
    calc
      _ ≤ ∑ _j : Fin d, (p-1) := by
        apply Finset.sum_le_sum
        intro j _
        apply totalDegree_finsetSum_le
        intro i _
        exact (totalDegree_mul _ _).trans (by simp [totalDegree_X_pow])
      _ = d * (p-1) := by simp
      _ < _ := by rw [Fintype.card_fin]; omega
  let sx : {z : Fin m → ZMod p // ∀ j, eval z (f j) = 0} :=
    ⟨0, by intro j; simp [f, ZMod.pow_card_sub_one]⟩
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro sx)
  have dvd : p ∣ Fintype.card {z : Fin m → ZMod p // ∀ j, eval z (f j) = 0} := by
    convert! char_dvd_card_solutions_of_fintype_sum_lt p deg using 2
  obtain ⟨sy, ne⟩ := Fintype.exists_ne_of_one_lt_card
    ((Fact.out : p.Prime).one_lt.trans_le (Nat.le_of_dvd pos dvd)) sx
  refine ⟨sy.val, fun e => ne (Subtype.ext e), fun j => ?_⟩
  have h := sy.property j
  simp only [f, map_sum, map_mul, eval_C, map_pow, eval_X, ZMod.pow_card_sub_one] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  by_cases hi : sy.val i = 0 <;> simp [hi]

/-- Extract the selected entries as an order-preserving sublist. -/
lemma chooseSublist {p d : ℕ} (l : List (Multiplicative (Fin d → ZMod p)))
    (t : Fin l.length → ZMod p) :
    ∃ u : List (Multiplicative (Fin d → ZMod p)), u.Sublist l ∧
      (u = [] → t = 0) ∧ ∀ j, u.prod.toAdd j =
        ∑ i : Fin l.length, if t i = 0 then 0 else (l.get i).toAdd j := by
  induction l with
  | nil =>
    refine ⟨[], List.Sublist.refl _, fun _ => ?_, ?_⟩
    · funext i
      exact Fin.elim0 i
    · simp
  | cons a l ih =>
    change Fin (l.length+1) → ZMod p at t
    obtain ⟨u, hu, h0, hp⟩ := ih (fun i => t i.succ)
    by_cases h : t 0 = 0
    · refine ⟨u, hu.cons a, fun he => ?_, fun j => ?_⟩
      · funext i
        refine Fin.cases h (fun k => ?_) i
        exact congrFun (h0 he) k
      · change _ = ∑ i : Fin (l.length+1), if t i = 0 then 0 else ((a :: l).get i).toAdd j
        rw [Fin.sum_univ_succ, hp]
        simp [h]
    · refine ⟨a :: u, hu.cons_cons a, by simp, fun j => ?_⟩
      change _ = ∑ i : Fin (l.length+1), if t i = 0 then 0 else ((a :: l).get i).toAdd j
      rw [Fin.sum_univ_succ, List.prod_cons]
      simpa [h] using congrArg (fun z : ZMod p => a.toAdd j + z) (hp j)

end PrimeLayer

/-- Ordered product-one bound for an elementary abelian layer of rank d. -/
theorem elementary (p d : ℕ) [Fact p.Prime] :
    Forces (Multiplicative (Fin d → ZMod p)) (1+d*(p-1)) := by
  intro l big
  obtain ⟨t, nt, vanish⟩ := PrimeLayer.zeroPattern (fun i => (l.get i).toAdd) big
  obtain ⟨u, hu, h0, hp⟩ := PrimeLayer.chooseSublist l t
  refine ⟨u, hu, fun e => nt (h0 e), ?_⟩
  apply Multiplicative.toAdd.injective
  funext j
  exact (hp j).trans (vanish j)

end OrderedScan

namespace OrderedScan

/-- The same quotient can be applied in parallel at every coordinate. -/
theorem power {G Q : Type} [Group G] [Group Q] {a b d : ℕ} (f : G →* Q)
    (kernel : Forces (Fin d → f.ker) a) (quot : Forces (Fin d → Q) b) :
    Forces (Fin d → G) (a*b) := by
  let F : (Fin d → G) →* (Fin d → Q) :=
    { toFun := fun x i => f (x i)
      map_one' := by funext i; exact f.map_one
      map_mul' := by intro x y; funext i; exact f.map_mul _ _ }
  let h : F.ker →* (Fin d → f.ker) :=
    { toFun := fun x i => ⟨x.val i, congrFun (show F x.val = 1 from x.property) i⟩
      map_one' := rfl
      map_mul' := by intros; rfl }
  have inj : Function.Injective h := by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  exact extension F (transfer h inj kernel) quot

theorem powerPrime {G : Type} [Group G] (p d : ℕ) [Fact p.Prime]
    (f : G →* Multiplicative (ZMod p)) (inj : Function.Injective f) :
    Forces (Fin d → G) (1+d*(p-1)) := by
  let F : (Fin d → G) →* Multiplicative (Fin d → ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd fun i => (f (x i)).toAdd
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext i
        exact congrArg Multiplicative.toAdd f.map_one
      map_mul' := by
        intro x y
        apply Multiplicative.toAdd.injective
        funext i
        exact congrArg Multiplicative.toAdd (f.map_mul (x i) (y i)) }
  apply transfer F _ (elementary p d)
  intro x y he
  funext i
  exact inj (Multiplicative.toAdd.injective (congrFun (congrArg Multiplicative.toAdd he) i))

theorem powerKlein {G : Type} [Group G] [IsKleinFour G] (d : ℕ) :
    Forces (Fin d → G) (2*d+1) := by
  classical
  obtain ⟨e⟩ : Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2)) :=
    IsKleinFour.nonempty_mulEquiv
  let idx : Fin (2*d) ≃ Bool × Fin d := Fintype.equivOfCardEq (by simp)
  let c : (Fin d → G) → Bool × Fin d → ZMod 2 := fun x j =>
    if j.1 then (e (x j.2)).toAdd.1 else (e (x j.2)).toAdd.2
  let F : (Fin d → G) →* Multiplicative (Fin (2*d) → ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd (c x ∘ idx)
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext i
        change c 1 (idx i) = 0
        simp [c]
      map_mul' := by
        intro x y
        apply Multiplicative.toAdd.injective
        funext i
        change c (x*y) (idx i) = c x (idx i) + c y (idx i)
        by_cases hi : (idx i).1 = true <;> simp [c, hi] }
  have inj : Function.Injective F := by
    intro x y he
    have hc (j) : c x j = c y j := by
      obtain ⟨i,rfl⟩ := idx.surjective j
      exact congrFun (congrArg Multiplicative.toAdd he) i
    funext i
    apply e.injective
    apply Multiplicative.toAdd.injective
    exact Prod.ext (hc (true,i)) (hc (false,i))
  simpa [Nat.add_comm] using transfer F inj (elementary 2 (2*d))

end OrderedScan

/-! ## Small permutation groups -/

namespace OrderedScan

private theorem primeLayer {G : Type} [Group G] (p d : ℕ) [Fact p.Prime]
    (card : Nat.card G = p) : Forces (Fin d → G) (1+d*(p-1)) := by
  let e : G ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq card (Nat.card_zmod p)
  exact powerPrime p d e.toMonoidHom e.injective

private theorem withPrimeIndex {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (p d L : ℕ) [Fact p.Prime] (idx : N.index = p) (h : Forces (Fin d → N) L) :
    Forces (Fin d → G) (L*(1+d*(p-1))) := by
  apply power (QuotientGroup.mk' N)
  · rw [QuotientGroup.ker_mk']
    exact h
  · apply primeLayer p d
    rw [← Subgroup.index_eq_card, idx]

/-- The cyclic layers of orders three and two give a quadratic bound. -/
theorem sym3 (d : ℕ) : Forces (Fin d → Equiv.Perm (Fin 3)) ((d+1)*(2*d+1)) := by
  have hc : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have h := withPrimeIndex (alternatingGroup (Fin 3)) 2 d _
    alternatingGroup.index_eq_two (primeLayer 3 d hc)
  rw [show (1+d*(3-1))*(1+d*(2-1)) = (d+1)*(2*d+1) by norm_num; ring] at h
  exact h

/-- The sign, the quotient of A4 by V4 and the elementary abelian V4 layer
give an ordered product-one bound for parallel four-state permutations. -/
theorem sym4 (d : ℕ) : Forces (Fin d → Equiv.Perm (Fin 4)) ((d+1)*(2*d+1)^2) := by
  have hc : Nat.card (Fin 4) = 4 := Nat.card_fin _
  let N := alternatingGroup.kleinFour (Fin 4)
  let : N.Normal := alternatingGroup.normal_kleinFour hc
  let : IsKleinFour N := alternatingGroup.kleinFour_isKleinFour hc
  have idx : N.index = 3 := by
    have h := N.index_mul_card
    rw [IsKleinFour.card_four, alternatingGroup.card_of_card_eq_four hc] at h
    omega
  have h := withPrimeIndex (alternatingGroup (Fin 4)) 2 d _
    alternatingGroup.index_eq_two (withPrimeIndex N 3 d _ idx (powerKlein (G := N) d))
  rw [show (2*d+1)*(1+d*(3-1))*(1+d*(2-1)) = (d+1)*(2*d+1)^2 by norm_num; ring] at h
  exact h

end OrderedScan

namespace OrderedScan

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The affine subgroup acting on the five elements of ZMod 5. -/
def affineFive : Subgroup (Equiv.Perm (ZMod 5)) where
  carrier := {f | ∃ (a : (ZMod 5)ˣ) (b : ZMod 5), ∀ x : ZMod 5, f x = a.val * x + b}
  one_mem' := ⟨1, 0, by intro x; simp⟩
  mul_mem' := by
    rintro f g ⟨a, b, hf⟩ ⟨c, d, hg⟩
    refine ⟨a*c, a.val*d + b, fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hf, hg, Units.val_mul]
    ring
  inv_mem' := by
    rintro f ⟨a, b, hf⟩
    refine ⟨a⁻¹, -(a⁻¹).val*b, fun x => ?_⟩
    have eq := hf (f.symm x)
    rw [f.apply_symm_apply] at eq
    change f.symm x = _
    calc
      f.symm x = (a⁻¹).val * (a.val * f.symm x) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (a⁻¹).val * x + -(a⁻¹).val * b := by
        rw [show a.val * f.symm x = x - b by exact (eq_sub_iff_add_eq.mpr eq.symm)]
        ring

/-- All nonzero slopes and all translations are realized. -/
theorem affineFive_realizes (a b : ZMod 5) (ha : a ≠ 0) :
    ∃ f : affineFive, ∀ x : ZMod 5, f.val x = a*x+b := by
  let f : Equiv.Perm (ZMod 5) :=
    { toFun := fun x => a*x+b
      invFun := fun y => a⁻¹*(y-b)
      left_inv := by intro x; dsimp; rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      right_inv := by intro x; dsimp; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel] }
  exact ⟨⟨f, Units.mk0 a ha, b, fun _ => rfl⟩, fun _ => rfl⟩

theorem affineFive_transitive (x y : ZMod 5) : ∃ f : affineFive, f.val x = y := by
  obtain ⟨f, hf⟩ := affineFive_realizes 1 (y-x) one_ne_zero
  exact ⟨f, by rw [hf, one_mul]; ring⟩

namespace AffineFive

def slope : affineFive →* (ZMod 5)ˣ where
  toFun f := Units.mk0 (f.val 1 - f.val 0)
    (sub_ne_zero.mpr (f.val.injective.ne one_ne_zero))
  map_one' := by
    apply Units.ext
    change (1:ZMod 5) - 0 = 1
    simp
  map_mul' := by
    intro f g
    apply Units.ext
    change (f.val (g.val 1) - f.val (g.val 0)) =
      (f.val 1 - f.val 0) * (g.val 1 - g.val 0)
    obtain ⟨a, b, hf⟩ := f.property
    rw [hf, hf, hf, hf]
    ring

lemma apply_eq (f : affineFive) (x : ZMod 5) :
    f.val x = (slope f).val * x + f.val 0 := by
  change f.val x = (f.val 1 - f.val 0)*x + f.val 0
  obtain ⟨a, b, hf⟩ := f.property
  simp only [hf]
  ring

/-- The slope and intercept parametrize all 20 affine permutations. -/
theorem parameters : Function.Bijective (fun f : affineFive => (slope f, f.val 0)) := by
  constructor
  · intro f g h
    have h₁ : slope f = slope g := congrArg Prod.fst h
    have h₂ : f.val 0 = g.val 0 := congrArg Prod.snd h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rw [apply_eq f x, apply_eq g x, h₁, h₂]
  · rintro ⟨a, b⟩
    obtain ⟨f, hf⟩ := affineFive_realizes a.val b a.ne_zero
    refine ⟨f, Prod.ext ?_ ?_⟩
    · apply Units.ext
      change f.val 1 - f.val 0 = a.val
      rw [hf, hf]
      ring
    · change f.val 0 = b
      rw [hf, mul_zero, zero_add]

theorem card : Nat.card affineFive = 20 := by
  rw [Nat.card_congr (Equiv.ofBijective _ parameters), Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card, ZMod.card_units]

theorem noncommuting : ∃ f g : affineFive, f * g ≠ g * f := by
  obtain ⟨f, hf⟩ := affineFive_realizes 1 1 one_ne_zero
  obtain ⟨g, hg⟩ := affineFive_realizes 2 0 (by decide)
  refine ⟨f, g, fun h => ?_⟩
  have bad : f.val (g.val 0) = g.val (f.val 0) :=
    congrArg (fun z : affineFive => z.val 0) h
  simp only [hf, hg] at bad
  exact (by decide : ¬((1:ZMod 5)*(2*0+0)+1 = 2*(1*0+1)+0)) bad

lemma apply_ker (f : slope.ker) (x : ZMod 5) :
    f.val.val x = x + f.val.val 0 := by
  have h : f.val.val 1 - f.val.val 0 = 1 :=
    congrArg Units.val (show slope f.val = 1 from f.property)
  obtain ⟨a, b, hf⟩ := f.val.property
  rw [hf, hf, mul_one, mul_zero, zero_add, add_sub_cancel_right] at h
  rw [hf, hf, h, one_mul, one_mul, zero_add]

def translation : slope.ker →* Multiplicative (ZMod 5) where
  toFun f := Multiplicative.ofAdd (f.val.val 0)
  map_one' := rfl
  map_mul' := by
    intro f g
    change Multiplicative.ofAdd (f.val.val (g.val.val 0)) =
      Multiplicative.ofAdd (f.val.val 0 + g.val.val 0)
    rw [apply_ker, add_comm]

lemma translation_injective : Function.Injective translation := by
  intro f g h
  have eq : f.val.val 0 = g.val.val 0 := congrArg Multiplicative.toAdd h
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rw [apply_ker f x, apply_ker g x, eq]

private lemma twoLayer {G : Type} [Group G] (d : ℕ) (card : Nat.card G = 2) :
    Forces (Fin d → G) (d+1) := by
  let e : G ≃* Multiplicative (ZMod 2) := mulEquivOfPrimeCardEq card (Nat.card_zmod 2)
  simpa [Nat.add_comm] using (powerPrime 2 d e.toMonoidHom e.injective)

lemma units (d : ℕ) : Forces (Fin d → (ZMod 5)ˣ) ((d+1)^2) := by
  let N := Subgroup.zpowers (-1 : (ZMod 5)ˣ)
  have hc : Nat.card N = 2 := by
    unfold N
    rw [Nat.card_zpowers]
    apply orderOf_eq_prime <;> decide
  have idx : N.index = 2 := by
    have h := N.index_mul_card
    rw [hc, Nat.card_eq_fintype_card, ZMod.card_units] at h
    omega
  rw [sq]
  apply power (QuotientGroup.mk' N)
  · rw [QuotientGroup.ker_mk']
    exact twoLayer d hc
  · apply twoLayer
    rw [← Subgroup.index_eq_card, idx]

end AffineFive

/-- A cubic ordered product-one bound for a transitive nonabelian group on five states. -/
theorem affine5 (d : ℕ) : Forces (Fin d → affineFive) ((d+1)^2*(1+4*d)) := by
  have h := power AffineFive.slope
    (powerPrime 5 d AffineFive.translation AffineFive.translation_injective) (AffineFive.units d)
  rw [show (1+d*(5-1))*(d+1)^2 = (d+1)^2*(1+4*d) by norm_num; ring] at h
  exact h

end OrderedScan

/-! ## Changing a subword and counting its partners -/

namespace OrderedScan

/-- Multiply position-dependent letters in the specified order. -/
def product {ι G : Type} [Group G] (w : ι → Bool → G) (x : ι → Bool) (l : List ι) : G :=
  (l.map fun i => w i (x i)).prod

namespace Changes

variable {ι G : Type} [Group G]

private lemma headProd (w : ι → Bool → G) (x : ι → Bool) (i : ι) (l : List ι) :
    product w x (i :: l) = w i (x i) * product w x l := by
  simp only [product, List.map_cons, List.prod_cons]

/-- A subword of increments describes a change supported away from S.
The empty subword is the only one that may leave the input unchanged. -/
private def Represents (w : ι → Bool → G) (x : ι → Bool) (l : List ι)
    (S : Finset ι) (u : List G) : Prop :=
  ∃ y : ι → Bool, product w y l = product w x l * u.prod ∧
    (∀ j, j ∉ l ∨ j ∈ S → y j = x j) ∧ (y = x → u = [])

/-- At a free head, conjugate the change by the product of the original
tail. Keep the subword order when combining that change with later ones. -/
private theorem increments [DecidableEq ι] (w : ι → Bool → G) (x : ι → Bool)
    (l : List ι) (nd : l.Nodup) (S : Finset ι) :
    ∃ k : List G, l.length ≤ k.length + S.card ∧
      ∀ u : List G, u.Sublist k → Represents w x l S u := by
  induction l generalizing S with
  | nil =>
    refine ⟨[], by simp, ?_⟩
    intro u h
    cases h
    exact ⟨x, by simp, fun _ _ => rfl, fun _ => rfl⟩
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp nd
    obtain ⟨k, bound, realize⟩ := ih hn (S.erase i)
    have keep (z : ι → Bool) (fixed : ∀ j, j ∉ l ∨ j ∈ S.erase i → z j = x j) :
        ∀ j, j ∉ i :: l ∨ j ∈ S → z j = x j := by
      intro j hj
      rcases hj with h | h
      · exact fixed j (Or.inl fun h' => h (List.mem_cons_of_mem _ h'))
      by_cases e : j = i
      · subst j
        exact fixed i (Or.inl hi)
      · exact fixed j (Or.inr (Finset.mem_erase.mpr ⟨e, h⟩))
    have skip (u : List G) (hu : u.Sublist k) : Represents w x (i :: l) S u := by
      obtain ⟨z, eq, fixed, ne⟩ := realize _ hu
      refine ⟨z, ?_, keep z fixed, ne⟩
      rw [headProd, headProd, fixed i (Or.inl hi), eq, mul_assoc]
    by_cases blocked : i ∈ S
    · refine ⟨k, ?_, skip⟩
      rw [List.length_cons]
      have card := Finset.card_erase_add_one blocked
      omega
    rw [Finset.erase_eq_of_notMem blocked] at bound
    let g := (product w x l)⁻¹ * (w i (x i))⁻¹ * w i (!(x i)) * product w x l
    refine ⟨g :: k, by simp only [List.length_cons]; omega, ?_⟩
    intro u hu
    rcases List.sublist_cons_iff.mp hu with h | ⟨v, rfl, hv⟩
    · exact skip u h
    obtain ⟨z, eq, fixed, _⟩ := realize _ hv
    let y := Function.update z i (!(x i))
    have here : y i = !(x i) := Function.update_self _ _ _
    have rest : product w y l = product w z l := by
      unfold product
      apply congrArg List.prod
      refine List.map_congr_left fun j hj => congrArg (w j) ?_
      exact Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [headProd, headProd, here, rest, eq, List.prod_cons]
      unfold g
      group
    · intro j hj
      have ji : j ≠ i := by
        rintro rfl
        exact hj.elim (fun h => h List.mem_cons_self) blocked
      exact (Function.update_of_ne ji _ _).trans (keep z fixed j hj)
    · intro same
      have bad := here.symm.trans (congrFun same i)
      cases h : x i <;> simp [h] at bad

end Changes

/-- At any baseline, a nonempty change away from the prescribed coordinates
can preserve the ordered product, given enough available positions. -/
theorem flip {ι G : Type} [Group G] {k : ℕ} (h : Forces G k)
    (w : ι → Bool → G) (x : ι → Bool) (l : List ι) (nd : l.Nodup)
    (S : Finset ι) (enough : k + S.card ≤ l.length) :
    ∃ y : ι → Bool, y ≠ x ∧ product w y l = product w x l ∧ ∀ i ∈ S, y i = x i := by
  classical
  obtain ⟨a, bound, realize⟩ := Changes.increments w x l nd S
  obtain ⟨u, hu, ne, one⟩ := h a (by omega)
  obtain ⟨y, eq, fixed, diff⟩ := realize u hu
  exact ⟨y, fun e => ne (diff e), by simpa only [one, mul_one] using eq,
    fun i hi => fixed i (Or.inr hi)⟩

end OrderedScan

namespace OrderedScan

/-- If every row has a partner even after an arbitrary set of fewer than t
positions has been prescribed, every occupied fibre contains a full binary
tree of depth t, including through any further prescribed positions. -/
theorem robustMultiplicity {ι α : Type} (f : (ι → Bool) → α) {t : ℕ}
    (partner : ∀ x (S : Finset ι), S.card < t →
      ∃ y, y ≠ x ∧ f y = f x ∧ ∀ i ∈ S, y i = x i)
    (x : ι → Bool) (S : Finset ι) :
    ∃ T : Finset (ι → Bool), x ∈ T ∧ 2^(t - S.card) ≤ T.card ∧
      ∀ y ∈ T, f y = f x ∧ ∀ i ∈ S, y i = x i := by
  classical
  generalize hd : t - S.card = m
  induction m generalizing S x with
  | zero =>
    exact ⟨{x}, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨y, ne, hit, fix⟩ := partner x S (by omega)
    obtain ⟨i, diff⟩ := Function.ne_iff.mp ne
    have outside : i ∉ S := fun hi => diff (fix i hi)
    have depth : t - (insert i S).card = m := by
      rw [Finset.card_insert_of_notMem outside]
      omega
    obtain ⟨A, hx, largeA, sameA⟩ := ih x _ depth
    obtain ⟨B, _, largeB, sameB⟩ := ih y _ depth
    have disj : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro z ha hb
      have e₁ := (sameA z ha).2 i (Finset.mem_insert_self _ _)
      have e₂ := (sameB z hb).2 i (Finset.mem_insert_self _ _)
      exact diff (e₂.symm.trans e₁)
    refine ⟨A ∪ B, Finset.mem_union_left _ hx, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint disj, pow_succ, Nat.mul_two]
      exact Nat.add_le_add largeA largeB
    · intro z hz
      rcases Finset.mem_union.mp hz with ha | hb
      · exact ⟨(sameA z ha).1, fun j hj => (sameA z ha).2 j (Finset.mem_insert_of_mem hj)⟩
      · exact ⟨(sameB z hb).1.trans hit, fun j hj =>
          ((sameB z hb).2 j (Finset.mem_insert_of_mem hj)).trans (fix j hj)⟩

/-- The number of simultaneous choices is exponential in the surplus of
unprescribed positions over the ordered product-one threshold. -/
theorem multiplicityOn {ι G : Type} [Group G] {k : ℕ} (h : Forces G k)
    (w : ι → Bool → G) (x : ι → Bool) (l : List ι) (nd : l.Nodup) (S : Finset ι) :
    ∃ T : Finset (ι → Bool), x ∈ T ∧ 2^(l.length + 1 - k - S.card) ≤ T.card ∧
      ∀ y ∈ T, product w y l = product w x l ∧ ∀ i ∈ S, y i = x i :=
  robustMultiplicity (fun z => product w z l) (t := l.length + 1 - k)
    (fun z I small => flip h w z l nd I (by omega)) x S

theorem fibreSize {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
    {k : ℕ} (h : Forces G k) (w : ι → Bool → G) (x : ι → Bool)
    (l : List ι) (nd : l.Nodup) :
    2^(l.length + 1 - k) ≤
      (Finset.univ.filter fun y => product w y l = product w x l).card := by
  obtain ⟨T, _, big, agree⟩ := multiplicityOn h w x l nd ∅
  rw [Finset.card_empty, Nat.sub_zero] at big
  exact big.trans (Finset.card_le_card fun y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (agree y hy).1⟩)

end OrderedScan

/-! ## Adaptive observations -/

namespace OrderedScan

/-- A protocol observes raw bits or complete ordered products.
After every observation, all future queries may depend on the answer.
The two natural numbers bound the remaining products and bit queries. -/
inductive Protocol {ι : Type} (G : Type) [Group G] (l : List ι) {α : Type} :
    ℕ → ℕ → ((ι → Bool) → α) → Prop
  | done (d t : ℕ) (a : α) : Protocol G l d t (fun _ => a)
  | read {d t : ℕ} (i : ι) (f : Bool → (ι → Bool) → α)
      (rest : ∀ b, Protocol G l d t (f b)) :
      Protocol G l d (t+1) (fun x => f (x i) x)
  | ask {d t : ℕ} (w : ι → Bool → G) (f : G → (ι → Bool) → α)
      (rest : ∀ g, Protocol G l d t (f g)) :
      Protocol G l (d+1) t (fun x => f (product w x l) x)

variable {ι G α : Type} [Group G] {d t : ℕ} {l : List ι} {F : (ι → Bool) → α}

/-- Evaluate a product of vectors one coordinate at a time. -/
lemma product_eval {d : ℕ} (w : ι → Bool → Fin d → G)
    (x : ι → Bool) (l : List ι) (j : Fin d) :
    product w x l j = product (fun i b => w i b j) x l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [product, List.map_cons, List.prod_cons, Pi.mul_apply] at *
    rw [ih]

/-- Even when the selected products vary with x, the product of the
realized list and the probed positions suffice to reproduce its outcome. -/
theorem Protocol.certificate (P : Protocol G l d t F) (x : ι → Bool) :
    ∃ (w : ι → Bool → Fin d → G) (S : Finset ι), S.card ≤ t ∧
      ∀ y, product w y l = product w x l → (∀ i ∈ S, y i = x i) → F y = F x := by
  classical
  induction P with
  | done d t a => exact ⟨fun _ _ _ => 1, ∅, by simp, by simp⟩
  | @read d t i f _ ih =>
    obtain ⟨w, S, size, cert⟩ := ih (x i)
    refine ⟨w, insert i S, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ size), ?_⟩
    intro y prod bits
    dsimp only
    rw [bits i (Finset.mem_insert_self _ _)]
    exact cert y prod (fun j hj => bits j (Finset.mem_insert_of_mem hj))
  | @ask d t w f _ ih =>
    obtain ⟨v, S, size, cert⟩ := ih (product w x l)
    let W : ι → Bool → Fin (d+1) → G := fun i b => Fin.cons (w i b) (v i b)
    refine ⟨W, S, size, ?_⟩
    intro y prod bits
    have eq (j : Fin (d+1)) := congrFun prod j
    simp only [product_eval, W] at eq
    have head : product w y l = product w x l := by simpa using eq 0
    have tail : product v y l = product v x l := by
      funext j
      rw [product_eval, product_eval]
      simpa using eq j.succ
    dsimp only
    rw [head]
    exact cert y tail bits

theorem Protocol.largeFibre (P : Protocol G l d t F) (nd : l.Nodup)
    {k : ℕ} (h : Forces (Fin d → G) k) (x : ι → Bool) :
    ∃ T : Finset (ι → Bool), x ∈ T ∧ 2^(l.length + 1 - k - t) ≤ T.card ∧
      ∀ y ∈ T, F y = F x := by
  obtain ⟨w, S, hs, cert⟩ := P.certificate x
  obtain ⟨T, hx, size, hold⟩ := multiplicityOn h w x l nd S
  refine ⟨T, hx, le_trans (Nat.pow_le_pow_right (by decide) (by omega)) size, ?_⟩
  exact fun y hy => cert y (hold y hy).1 (hold y hy).2

theorem Protocol.partner (P : Protocol G l d t F) (nd : l.Nodup)
    {k : ℕ} (h : Forces (Fin d → G) k) (big : k+t ≤ l.length) (x : ι → Bool) :
    ∃ y, y ≠ x ∧ F y = F x := by
  obtain ⟨w, S, hs, cert⟩ := P.certificate x
  obtain ⟨y, hy, same, bits⟩ := flip h w x l nd S (by omega)
  exact ⟨y, hy, cert y same bits⟩

end OrderedScan

/-! ## Layers of permutation actions -/

namespace OrderedScan

/-- One layer can be read once the quotient action is known.
Only the kernel needs an embedding in the stated permutation power. -/
def Layers (a : ℕ) : ℕ → (G : Type) → [Group G] → Prop
  | 0, G, _ => Subsingleton G
  | h+1, G, _ => ∃ (Q : Type) (_ : Group Q) (π : G →* Q),
      Layers a h Q ∧ ∃ f : π.ker →* (Fin a → Equiv.Perm (Fin 4)), Function.Injective f

def budget (a : ℕ) : ℕ := (a+1)*(2*a+1)^2

theorem parallelEmbedding {G : Type} [Group G] {a : ℕ}
    (f : G →* (Fin a → Equiv.Perm (Fin 4))) (inj : Function.Injective f) (d : ℕ) :
    Forces (Fin d → G) (budget (d*a)) := by
  let e : Fin (d*a) ≃ Fin d × Fin a := Fintype.equivOfCardEq (by simp)
  let F : (Fin d → G) →* (Fin (d*a) → Equiv.Perm (Fin 4)) :=
    { toFun := fun x i => f (x (e i).1) (e i).2
      map_one' := by funext i; exact congrFun f.map_one _
      map_mul' := by intro x y; funext i; exact congrFun (f.map_mul _ _) _ }
  have h : Function.Injective F := by
    intro x y eq
    funext i
    apply inj
    funext j
    obtain ⟨k, hk⟩ := e.surjective (i,j)
    have step : f (x (e k).1) (e k).2 = f (y (e k).1) (e k).2 := congrFun eq k
    simpa only [hk] using step
  exact transfer F h (sym4 _)

theorem layersForce {a h : ℕ} {G : Type} [Group G] (L : Layers a h G) (d : ℕ) :
    Forces (Fin d → G) ((budget (d*a))^h) := by
  induction h generalizing G with
  | zero =>
    rw [Layers] at L
    intro l size
    cases l with
    | nil => simp at size
    | cons x xs =>
      exact ⟨x :: xs, List.Sublist.refl _, by simp, Subsingleton.elim _ _⟩
  | succ h ih =>
    rw [Layers] at L
    obtain ⟨Q, gQ, π, lower, f, inj⟩ := L
    rw [pow_succ']
    exact power π (parallelEmbedding f inj d) (ih lower)

theorem layeredMultiplicity {a h d t : ℕ} {G ι α : Type} [Group G] {l : List ι}
    {F : (ι → Bool) → α} (L : Layers a h G)
    (P : Protocol G l d t F) (nd : l.Nodup) (x : ι → Bool) :
    ∃ T : Finset (ι → Bool), x ∈ T ∧
      2^(l.length + 1 - (budget (d*a))^h - t) ≤ T.card ∧ ∀ y ∈ T, F y = F x :=
  P.largeFibre nd (layersForce L d) x

end OrderedScan

/-! ## The state at the NAND-table cut -/

namespace OrderedScan

open NandCube

variable {n r d t k : ℕ} {α G : Type} [Group G]

/-- A single incomplete gate returns false in the registered encoding.
This gives a constant witness independently of its address. -/
lemma blank {n r : ℕ} (hn : 1000000 ≤ n) :
    ∃ x : List Bool, x.length = 2^r ∧
      (∀ i : Fin r → Bool, bit x (List.ofFn i) = false) ∧ Fits r ((r+1)*n^3) x := by
  obtain ⟨x, hx, val⟩ := tbl (fun _ : Fin r → Bool => false)
  refine ⟨x, hx, val, [false], ?_, ?_⟩
  · have h : 0 < (r+1)*n^3 := by positivity
    exact h
  · intro a ha
    obtain ⟨i, rfl⟩ : ∃ i : Fin r → Bool, a = List.ofFn i := by
      subst r
      exact ⟨a.get, (List.ofFn_get _).symm⟩
    rw [val]
    have h : 1 % (2*(4*((List.ofFn i).length+1))) ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega)]
      decide
    unfold raw
    simp only [List.length_cons, List.length_nil, zero_add, h, if_false]

noncomputable def blockState (start : α) (step : α → Bool → α) (r : ℕ) (X : (Fin r → Bool) → Bool) : α :=
  stateAfter start step r (List.ofFn (X ∘ (Equiv.ofBijective _ (addrBij r)).symm))

lemma atBlock (start : α) (step : α → Bool → α) (x : List Bool) (hx : x.length = 2^r)
    (X : (Fin r → Bool) → Bool)
    (val : ∀ i, bit x (List.ofFn i) = X i) :
    stateAfter start step r x = blockState start step r X := by
  unfold blockState
  congr 1
  by_contra ne
  obtain ⟨i, diff⟩ := diffTbl hx (List.length_ofFn) ne
  apply diff
  rw [val]
  let e := Equiv.ofBijective (@addrKey r) (addrBij r)
  unfold bit
  rw [List.getElem?_ofFn, dif_pos (addrLt i)]
  change X i = X (e.symm (e i))
  rw [e.symm_apply_apply]

/-- An adaptive protocol can be required only at this one cut.
The rest of the computation is unrestricted apart from its state interface. -/
theorem protocolCollision (hn : 1000000 ≤ n)
    (start : α) (step : α → Bool → α)
    (l : List (Fin r → Bool)) (nd : l.Nodup) (full : l.length = 2^r)
    (P : Protocol G l d t (blockState start step r))
    (h : Forces (Fin d → G) k) (big : k+t ≤ 2^r) :
    ∃ x y : List Bool, x.length = 2^r ∧ y.length = 2^r ∧ x ≠ y ∧
      Fits r ((r+1)*n^3) x ∧ stateAfter start step r x = stateAfter start step r y := by
  obtain ⟨x, hx, xv, easy⟩ := blank (r := r) hn
  obtain ⟨Y, ne, eq⟩ := P.partner nd h (by omega) (fun _ => false)
  obtain ⟨y, hy, yv⟩ := tbl Y
  refine ⟨x, y, hx, hy, ?_, easy, ?_⟩
  · intro same
    apply ne
    funext i
    rw [← yv i, ← same, xv]
  rw [atBlock start step x hx (fun _ => false) xv, atBlock start step y hy Y yv, eq]

theorem protocolErrors (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (l : List (Fin r → Bool)) (nd : l.Nodup) (full : l.length = 2^r)
    (P : Protocol G l d t (blockState start step r))
    (h : Forces (Fin d → G) k) (big : k+t ≤ 2^r) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ v ∈ W, v.length = 2^n ∧ ¬(out (v.foldl step start) = true ↔ Fits n ((n+1)^4) v) := by
  obtain ⟨x, y, hx, hy, diff, easy, merge⟩ :=
    protocolCollision hn start step l nd full P h big
  exact collisionErrors hn hr start step out hx hy diff easy merge

theorem adaptiveFourBound (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (l : List (Fin r → Bool)) (nd : l.Nodup) (full : l.length = 2^r)
    (P : Protocol (Equiv.Perm (Fin 4)) l d t (blockState start step r))
    (ok : CorrectAt n start step out) :
    2^r < (d+1)*(2*d+1)^2 + t := by
  by_contra! big
  obtain ⟨W, hw, wrong⟩ := protocolErrors hn hr start step out l nd full P (sym4 d) big
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hw)
  exact (wrong x hx).2 (ok x (wrong x hx).1)

end OrderedScan

namespace OrderedScan
open NandCube

variable {n r d t a h : ℕ} {α G : Type} [Group G]

theorem adaptiveFiveBound (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (l : List (Fin r → Bool)) (nd : l.Nodup) (full : l.length = 2^r)
    (P : Protocol affineFive l d t (blockState start step r))
    (ok : CorrectAt n start step out) :
    2^r < (d+1)^2*(1+4*d) + t := by
  by_contra! big
  obtain ⟨W, hw, wrong⟩ := protocolErrors hn hr start step out l nd full P (affine5 d) big
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hw)
  exact (wrong x hx).2 (ok x (wrong x hx).1)

theorem adaptiveLayersBound (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (l : List (Fin r → Bool)) (nd : l.Nodup) (full : l.length = 2^r)
    (L : Layers a h G)
    (P : Protocol G l d t (blockState start step r))
    (ok : CorrectAt n start step out) :
    2^r < (budget (d*a))^h + t := by
  by_contra! big
  obtain ⟨W, hw, wrong⟩ := protocolErrors hn hr start step out l nd full P (layersForce L d) big
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hw)
  exact (wrong x hx).2 (ok x (wrong x hx).1)

end OrderedScan
