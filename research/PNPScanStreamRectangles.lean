import Mathlib

/-! A rectangle on which binary evaluation is always one occupies at most
half the number of ambient vectors, independent of the verification model. -/
namespace ScanStreamRectangles

abbrev K := ZMod 2
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V]

theorem rectangle (A : Finset V) (B : Finset (Module.Dual K V))
    (ones : ∀ a ∈ A, ∀ b ∈ B, b a = 1) :
    2 * A.card * B.card ≤ 2 ^ Module.finrank K V := by
  classical
  by_cases ha : A.Nonempty
  · obtain ⟨a₀, ha₀⟩ := ha
    by_cases hb : B.Nonempty
    · obtain ⟨b₀, hb₀⟩ := hb
      let S := Submodule.span K (A : Set V)
      have inS (a : V) (h : a ∈ A) : a ∈ S := Submodule.subset_span h
      let f : Bool × A → S := fun p =>
        if p.1 then ⟨p.2.val + a₀, S.add_mem (inS _ p.2.property) (inS _ ha₀)⟩
        else ⟨p.2.val, inS _ p.2.property⟩
      have flip : (1 : K) + 1 ≠ 1 := by decide
      have finj : Function.Injective f := by
        rintro ⟨i,x⟩ ⟨j,y⟩ eq
        have h := congrArg Subtype.val eq
        have hx := ones _ x.property _ hb₀
        have hy := ones _ y.property _ hb₀
        have h₀ := ones _ ha₀ _ hb₀
        cases i <;> cases j <;> simp only [f, Bool.false_eq_true, if_false, if_true] at h
        · exact Prod.ext rfl (Subtype.ext h)
        · exact False.elim (flip (by simpa [map_add, hx, hy, h₀] using (congrArg b₀ h).symm))
        · exact False.elim (flip (by simpa [map_add, hx, hy, h₀] using congrArg b₀ h))
        · exact Prod.ext rfl (Subtype.ext (add_right_cancel h))
      let g : B → S.dualAnnihilator := fun b => ⟨b.val - b₀, by
        apply (S.mem_dualAnnihilator _).mpr
        have ker : S ≤ LinearMap.ker (b.val - b₀) := by
          apply Submodule.span_le.mpr
          intro a h
          simp [LinearMap.mem_ker, ones a h _ b.property, ones a h _ hb₀]
        intro v hv
        exact ker hv⟩
      have ginj : Function.Injective g := by
        intro x y he
        exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val he))
      let : Finite (Module.Dual K V) := Finite.of_injective
        (fun b : Module.Dual K V => (b : V → K)) DFunLike.coe_injective
      let : Fintype S := Fintype.ofFinite S
      let : Fintype S.dualAnnihilator := Fintype.ofFinite _
      have hA := Fintype.card_le_of_injective f finj
      have hB := Fintype.card_le_of_injective g ginj
      have cardS := Module.card_eq_pow_finrank (K := K) (V := S)
      have cardD := Module.card_eq_pow_finrank (K := K) (V := S.dualAnnihilator)
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hA hB
      rw [cardS, ZMod.card] at hA
      rw [cardD, ZMod.card] at hB
      calc
        _ ≤ _ := Nat.mul_le_mul hA hB
        _ = _ := by rw [← pow_add, Subspace.finrank_add_finrank_dualAnnihilator_eq]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hb]
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

open Finset
open scoped Pointwise

private theorem bit_cases : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide

open scoped Classical in
omit [FiniteDimensional K V] in
theorem slice (b : Module.Dual K V) (hb : b ≠ 0) :
    2 * (univ.filter fun x : V => b x = 1).card = Fintype.card V := by
  classical
  obtain ⟨pivot, hp⟩ : ∃ v, b v = 1 := by
    by_contra! h
    apply hb
    ext x
    exact (bit_cases (b x)).resolve_right (h x)
  let yes := univ.filter fun x : V => b x = 1
  let no := univ.filter fun x : V => ¬ b x = 1
  have swap (x : V) : b (x + pivot) = 1 ↔ ¬ b x = 1 := by
    rw [map_add, hp]
    rcases bit_cases (b x) with h | h <;> rw [h] <;> decide
  have bound : no.card ≤ yes.card := by
    apply card_le_card_of_injOn (· + pivot)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (swap x).mpr (mem_filter.mp hx).2⟩
    · exact (add_left_injective pivot).injOn
  have back : yes.card ≤ no.card := by
    apply card_le_card_of_injOn (· + pivot)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, fun hh => (swap x).mp hh (mem_filter.mp hx).2⟩
    · exact (add_left_injective pivot).injOn
  have total := univ.card_filter_add_card_filter_not (fun x : V => b x = 1)
  change yes.card + no.card = _ at total
  change 2 * yes.card = _
  rw [card_univ] at total
  omega

/-- Covering evaluation-one inputs by sound rectangles requires at least one
certificate per nonzero functional. The matching cover fixes the functional. -/
theorem cover {W : Type} [Fintype W] (A : W → Finset V) (B : W → Finset (Module.Dual K V))
    (ones : ∀ w a, a ∈ A w → ∀ b ∈ B w, b a = 1)
    (covers : ∀ a (b : Module.Dual K V), b a = 1 → ∃ w, a ∈ A w ∧ b ∈ B w) :
    2 ^ Module.finrank K V - 1 ≤ Fintype.card W := by
  classical
  let : Finite (Module.Dual K V) := Finite.of_injective
    (fun b : Module.Dual K V => (b : V → K)) DFunLike.coe_injective
  let : Fintype (Module.Dual K V) := Fintype.ofFinite _
  let D := (univ : Finset (Module.Dual K V)).erase 0
  let fiber (b : Module.Dual K V) := (univ.filter fun a : V => b a = 1) ×ˢ ({b} : Finset _)
  let cells (w : W) := A w ×ˢ B w
  have disj : (D : Set _).PairwiseDisjoint fiber := by
    intro b _ c _ h
    apply Finset.disjoint_left.mpr
    intro z h₁ h₂
    exact h ((mem_singleton.mp (mem_product.mp h₁).2).symm.trans (mem_singleton.mp (mem_product.mp h₂).2))
  have sub : D.biUnion fiber ⊆ univ.biUnion cells := by
    rintro ⟨a,b⟩ hz
    obtain ⟨c,_,hy⟩ := mem_biUnion.mp hz
    have e : b = c := mem_singleton.mp (mem_product.mp hy).2
    obtain ⟨w, ha, hb⟩ := covers a b (e ▸ (mem_filter.mp (mem_product.mp hy).1).2)
    exact mem_biUnion.mpr ⟨w, mem_univ _, mem_product.mpr ⟨ha,hb⟩⟩
  let n := 2 ^ Module.finrank K V
  have cv : Fintype.card V = n := by simp [n, Module.card_eq_pow_finrank (K := K) (V := V), K]
  have cd : D.card = n - 1 := by
    simp [D, n, card_erase_of_mem, Module.card_eq_pow_finrank (K := K) (V := Module.Dual K V),
      Subspace.dual_finrank_eq, K]
  have used : D.card * n = 2 * (D.biUnion fiber).card := by
    rw [card_biUnion disj, Finset.mul_sum]
    calc
      _ = ∑ _ ∈ D, n := by simp
      _ = _ := by
        apply sum_congr rfl
        intro b hb
        simpa [fiber, ← cv] using (slice b (ne_of_mem_erase hb)).symm
  have total : D.card * n ≤ Fintype.card W * n := by
    calc
      _ = _ := used
      _ ≤ 2 * (univ.biUnion cells).card := Nat.mul_le_mul_left 2 (card_le_card sub)
      _ ≤ 2 * ∑ w, (cells w).card := Nat.mul_le_mul_left 2 card_biUnion_le
      _ ≤ ∑ _ : W, n := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro w _
        simpa [cells, Nat.mul_assoc] using rectangle (A w) (B w) (ones w)
      _ = _ := by simp
  rw [cd] at total
  exact Nat.le_of_mul_le_mul_right total (by dsimp [n]; positivity)

/-- The scan format has one Boolean position per row on each side. -/
theorem word_budget (bits : ℕ) (A : (Fin bits → Bool) → Finset V)
    (B : (Fin bits → Bool) → Finset (Module.Dual K V))
    (ones : ∀ w a, a ∈ A w → ∀ b ∈ B w, b a = 1)
    (covers : ∀ a (b : Module.Dual K V), b a = 1 → ∃ w, a ∈ A w ∧ b ∈ B w)
    (large : 2 ≤ Module.finrank K V) : Module.finrank K V ≤ bits := by
  have count : 2 ^ Module.finrank K V - 1 ≤ 2 ^ bits := by
    simpa using cover A B ones covers
  generalize he : Module.finrank K V = d at *
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  by_contra! small
  have mono := Nat.pow_le_pow_right (by decide : 0 < 2) (show bits ≤ k + 1 by omega)
  have pos : 0 < 2 ^ k := by positivity
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, pow_succ] at count
  rw [pow_succ] at mono
  omega

#print axioms rectangle
#print axioms cover
#print axioms word_budget
end ScanStreamRectangles
