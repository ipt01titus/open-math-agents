import PNPNandOrderedProducts

/-!
# Ordered products of arbitrary permutations of five points

Credit to @ipt01titus. The ordered NAND encoding follows @NotoriousPyro's
definition in Left to Solve. See PNPNandFivePeeling.md for details.

We use a subgroup of finite index without assuming normality. The
stabilizer application has an exponential factor in the number of scans.
The separate interval results in the note are arguments on paper.
-/

/-! ## Ordered products through arbitrary finite-index subgroups -/

namespace OrderedScan

/-- Equal colours on two prefix products give an interval with product in H.
Only the implication from equal colours to equal cosets is needed. -/
theorem colouredInterval {G C : Type} [Group G] [Fintype C] (H : Subgroup G)
    (colour : G → C) (same : ∀ x y, colour x = colour y → x⁻¹ * y ∈ H)
    (l : List G) (hl : Fintype.card C ≤ l.length) :
    ∃ w : List G, w.Sublist l ∧ w ≠ [] ∧ w.prod ∈ H := by
  let f : Fin (l.length + 1) → C := fun i => colour (l.take i.val).prod
  obtain ⟨r, s, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; omega)
  obtain ⟨i, j, lt, hit⟩ : ∃ i j, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne ne with e | e
    · exact ⟨r, s, e, eq⟩
    · exact ⟨s, r, e, eq.symm⟩
  have ij : i.val < j.val := lt
  have mem := same (l.take i.val).prod (l.take j.val).prod hit
  refine ⟨(l.take j.val).drop i.val,
    (List.drop_sublist _ _).trans (List.take_sublist _ _), ?_, ?_⟩
  · apply List.length_pos_iff.mp
    rw [List.length_drop, List.length_take]
    omega
  · have sub : l.take i.val ++ (l.take j.val).drop i.val = l.take j.val := by
      simpa only [List.take_take, min_eq_left ij.le] using List.take_append_drop i.val (l.take j.val)
    rw [← sub, List.prod_append, inv_mul_cancel_left] at mem
    exact mem

/-- A succession of disjoint intervals can be compressed to a word over H. -/
private theorem colouredBlocks {G C : Type} [Group G] [Fintype C] (H : Subgroup G)
    (colour : G → C) (same : ∀ x y, colour x = colour y → x⁻¹ * y ∈ H)
    (a : ℕ) (l : List G) (hl : a * Fintype.card C ≤ l.length) :
    ∃ k : List H, a ≤ k.length ∧ ∀ t : List H, t.Sublist k →
      ∃ w : List G, w.Sublist l ∧ t.length ≤ w.length ∧ w.prod = (t.prod : G) := by
  induction a generalizing l with
  | zero =>
    refine ⟨[], le_rfl, ?_⟩
    intro t ht
    cases ht
    exact ⟨[], List.nil_sublist _, le_rfl, rfl⟩
  | succ a ih =>
    rw [Nat.succ_mul] at hl
    obtain ⟨u, hu, une, one⟩ := colouredInterval H colour same (l.take (Fintype.card C))
      (by rw [List.length_take]; omega)
    let z : H := ⟨u.prod, one⟩
    obtain ⟨k, hk, liftk⟩ := ih (l.drop (Fintype.card C)) (by rw [List.length_drop]; omega)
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

/-- A bound on ordered products for H pulls back with a factor equal
to the number of colours needed to distinguish left cosets. -/
theorem colouredBound {G C : Type} [Group G] [Fintype C] {a : ℕ} (H : Subgroup G)
    (colour : G → C) (same : ∀ x y, colour x = colour y → x⁻¹ * y ∈ H)
    (inside : Forces H a) : Forces G (a * Fintype.card C) := by
  intro l hl
  obtain ⟨k, hk, liftk⟩ := colouredBlocks H colour same a l hl
  obtain ⟨t, ht, ne, one⟩ := inside k hk
  obtain ⟨w, hw, hlen, eq⟩ := liftk t ht
  refine ⟨w, hw, List.length_pos_iff.mp (lt_of_lt_of_le (List.length_pos_iff.mpr ne) hlen), ?_⟩
  simpa [one] using eq

/-- No normality hypothesis. -/
theorem subgroupIndex {G : Type} [Group G] {a : ℕ} (H : Subgroup G)
    [Finite (G ⧸ H)] (inside : Forces H a) : Forces G (a * H.index) := by
  let := Fintype.ofFinite (G ⧸ H)
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact colouredBound H (fun x => (x : G ⧸ H))
    (fun _ _ h => QuotientGroup.eq.mp h) inside

end OrderedScan

namespace OrderedScan

abbrev FullFive (d : ℕ) := Fin d → Equiv.Perm (Fin 5)

/-- Coordinatewise stabilizer of the tuple of zeros. -/
def fixFive (d : ℕ) : Subgroup (FullFive d) where
  carrier := {g | ∀ i, g i 0 = 0}
  one_mem' _ := rfl
  mul_mem' := by
    intro a b ha hb i
    change a i (b i 0) = 0
    rw [hb i, ha i]
  inv_mem' := by
    intro a ha i
    change (a i).symm 0 = 0
    exact (a i).symm_apply_eq.mpr (ha i).symm

variable {d : ℕ}

def moveFive (g : FullFive d) : Fin d → Fin 5 := fun i => g i 0

lemma sameFive (g h : FullFive d) (eq : moveFive g = moveFive h) :
    g⁻¹ * h ∈ fixFive d := by
  intro i
  change (g i).symm (h i 0) = 0
  exact (g i).symm_apply_eq.mpr (congrFun eq i).symm

private abbrev Rest := {x : Fin 5 // x ≠ 0}

private def fixMap (g : fixFive d) (i : Fin d) : Equiv.Perm Rest :=
  (g.val i).subtypePerm (p := fun x => x ≠ 0) (by
    intro x
    have h : g.val i 0 = 0 := g.property i
    exact not_congr (show g.val i x = 0 ↔ x = 0 from
      ⟨fun e => (g.val i).injective (e.trans h.symm), fun e => (congrArg (g.val i) e).trans h⟩))

private def fixHom (d : ℕ) : fixFive d →* (Fin d → Equiv.Perm Rest) where
  toFun := fixMap
  map_one' := by ext i z; rfl
  map_mul' := by intro a b; ext i z; rfl

private lemma fixHom_inj : Function.Injective (fixHom d) := by
  intro a b eq
  apply Subtype.ext
  funext i
  apply Equiv.ext
  intro z
  by_cases h : z = 0
  · subst z
    exact (a.property i).trans (b.property i).symm
  · exact congrArg Subtype.val (Equiv.congr_fun (congrFun eq i) (⟨z,h⟩ : Rest))

theorem stabilizerFive (d : ℕ) : Forces (fixFive d) ((d+1)*(2*d+1)^2) := by
  let e : Rest ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let f : (Fin d → Equiv.Perm Rest) →* (Fin d → Equiv.Perm (Fin 4)) :=
    { toFun := fun g i => e.permCongrHom (g i)
      map_one' := by funext i; exact e.permCongrHom.map_one
      map_mul' := by intro g h; funext i; exact e.permCongrHom.map_mul (g i) (h i) }
  have inj : Function.Injective f := by
    intro a b eq
    funext i
    exact e.permCongrHom.injective (congrFun eq i)
  exact transfer (fixHom d) fixHom_inj (transfer f inj (sym4 d))

end OrderedScan

namespace OrderedScan

/-- The number of possible images of the reference tuple can replace 5^d. -/
theorem orbitFive {d : ℕ} {G C : Type} [Group G] [Fintype C]
    (f : G →* FullFive d) (inj : Function.Injective f)
    (c : G → C) (obs : ∀ x y, c x = c y → moveFive (f x) = moveFive (f y)) :
    Forces G ((d+1)*(2*d+1)^2 * Fintype.card C) := by
  let H := (fixFive d).comap f
  let ρ : H →* fixFive d :=
    { toFun := fun z => ⟨f z.val, z.property⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun x y => Subtype.ext (f.map_mul x.val y.val) }
  have faithful : Function.Injective ρ := by
    intro x y eq
    exact Subtype.ext (inj (congrArg (fun z : fixFive d => z.val) eq))
  apply colouredBound H c _ (transfer ρ faithful (stabilizerFive d))
  intro x y eq
  change f (x⁻¹ * y) ∈ fixFive d
  rw [map_mul, map_inv]
  exact sameFive (f x) (f y) (obs x y eq)

theorem sym5 (d : ℕ) :
    Forces (Fin d → Equiv.Perm (Fin 5)) ((d+1)*(2*d+1)^2 * 5^d) := by
  have h := colouredBound (fixFive d) moveFive sameFive (stabilizerFive d)
  simpa only [Fintype.card_fun,Fintype.card_fin,FullFive] using h

open NandCube

/-- All 120 permutations are allowed. This version needs a common order. -/
theorem adaptiveSymFiveBound {n r d t : ℕ} {α : Type}
    (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (l : List (Fin r → Bool)) (nd : l.Nodup) (full : l.length = 2^r)
    (P : Protocol (Equiv.Perm (Fin 5)) l d t (blockState start step r))
    (ok : CorrectAt n start step out) :
    2^r < (d+1)*(2*d+1)^2 * 5^d + t := by
  by_contra! big
  obtain ⟨W, hw, wrong⟩ := protocolErrors hn hr start step out l nd full P (sym5 d) big
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hw)
  exact (wrong x hx).2 (ok x (wrong x hx).1)

end OrderedScan
