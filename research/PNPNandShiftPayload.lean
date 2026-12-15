import PNPNandShiftLearn

/-!
# A space budget for learning every grouped payload

Research with @ipt01titus. The switch is discovered by trying all candidates.
Even when the whole table requires exponentially many subcubes, every
grouped example from the circuit construction has a singleton fibre.
-/

namespace ResetScan.Shift.Learn
open Finset Synthesis Erasure SparseMask
variable {R r N g a b u : ℕ}

lemma localized (f : SparseMask.Table (Fin R)) (D : Addr R)
    (locality : ∀ i ∉ D, ∀ T, f (insert i T) = f T)
    (S : Addr R) (nz : mob f S ≠ 0) : S ⊆ D := by
  intro i hi
  by_contra absent
  have inv : (fun T => f (insert i T)) = f := funext (locality i absent)
  apply nz
  rw [← insert_erase hi, splitMob f (notMem_erase i S), inv]
  exact (show ∀ x : ZMod 2, x+x = 0 by decide) _

lemma smallSupport (o : SparseMask.Order (Fin R) N) (ord : Ordered (rank o))
    (X : SparseMask.Table (Fin R)) (D : Fin g → Addr R) (k : ℕ)
    (size : ∀ j, (D j).card ≤ k)
    (f : Fin g → SparseMask.Table (Fin R)) (decomp : ∀ S, X S = ∑ j, f j S)
    (loc : ∀ j, ∀ i ∉ D j, ∀ T, f j (insert i T) = f j T) :
    (scan o X N).2.card ≤ g * 2^k := by
  have sub : (scan o X N).2 ⊆ univ.biUnion (fun j => (D j).powerset) := by
    intro S h
    have nz := ((scan_ok o ord X N le_rfl).2.1 S |>.mp h).2.2
    have swap : mob X S = ∑ j, mob (f j) S := by
      unfold mob
      simp_rw [decomp]
      rw [sum_comm]
    rw [swap] at nz
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero nz
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_powerset.mpr (localized _ _ (loc j) S hj)⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _j : Fin g, 2^k := sum_le_sum fun j _ => by
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) (size j)
    _ = _ := by simp

lemma xorSum (f : Fin g → Bool) :
    bitF ((List.ofFn f).foldr Bool.xor false) = ∑ j, bitF (f j) := by
  induction g with
  | zero => simp [bitF]
  | succ g ih =>
    rw [List.ofFn_succ, List.foldr_cons, Fin.sum_univ_succ]
    have xor (x y : Bool) : bitF (Bool.xor x y) = bitF x + bitF y := by
      cases x <;> cases y <;> decide
    rw [xor, ih]

variable {I : Type} [Fintype I] [AddCommGroup I] (e : Ports I R r)
variable (o : SparseMask.Order (Fin R) N) (ord : Ordered (rank o))

include ord in
theorem payloadBound (layout : Layout r g a b u) (coeff : Fin g → Bits a × Bits b → Bool) :
    (scan o (off (sw e) ((liftTable e).fill (grouped (splitBits layout) coeff))) N).2.card ≤
      g * 2^(a+b+1) := by
  let loc (j : Fin g) (i : Fin a ⊕ Fin b) := pin e (layout (.inl (j,i)))
  let D (j : Fin g) := insert (sw e) (univ.image (loc j))
  let arg (S : Addr R) (j : Fin g) : Bits a × Bits b :=
    (fun i => bits S (loc j (.inl i)),fun i => bits S (loc j (.inr i)))
  let f (j : Fin g) (S : Addr R) : ZMod 2 :=
    if sw e ∈ S then 0 else bitF (coeff j (arg S j))
  apply smallSupport o ord _ D _ _ f
  · intro S
    by_cases hw : sw e ∈ S
    · simp [off, f, hw]
    simp only [off, if_neg hw, atSet, Sub.fill, liftTable,
      show bits S (sw e) = false by simp [bits,hw], cond_false, f]
    exact xorSum (fun j => coeff j (arg S j))
  · intro j i hi T
    have ne : sw e ≠ i := fun he => hi (he ▸ mem_insert_self _ _)
    have miss (k : Fin a ⊕ Fin b) : loc j k ≠ i := fun he =>
      hi (mem_insert_of_mem (mem_image.mpr ⟨k,mem_univ _,he⟩))
    have same : arg (insert i T) j = arg T j := by
      simp [arg,bits,miss]
    simp [f,same,ne]
  · intro j
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right (card_image_le.trans (by simp)) _

include ord in
theorem isolateGrouped (layout : Layout r g a b u) (coeff : Fin g → Bits a × Bits b → Bool)
    {budget : ℕ} (room : g * 2^(a+b+1) ≤ budget) (Y : Block R)
    (same : allSwitches o budget Y =
      allSwitches o budget ((liftTable e).fill (grouped (splitBits layout) coeff))) :
    Y = (liftTable e).fill (grouped (splitBits layout) coeff) :=
  hidden o e ord _ (own_model o ord _) ((payloadBound e o ord layout coeff).trans room) Y same

end ResetScan.Shift.Learn

