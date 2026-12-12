import Obstruction

/-! Soundness of the contact certificates by induction on the tree height. -/
namespace TwoContacts.Kernel
open Finset RamseyCensus

variable {g : Code} {d : Book} {t x a p q : Nat} {T : Rows} {U : Finset X} {A : Finset L}
    {ms : List Nat}

lemma close_sound (data : Sound g d) (rep : RepresentsRows t T)
    (bounds : Bounds U A x a p q) (ok : Feasible g T U A)
    {w : Nat} (h : close g d ms t x a p q w = true) : Covered ms U := by
  unfold close at h
  dsimp only at h
  split at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨hi,hj⟩,ne⟩,xi⟩,xj⟩,e⟩ := h
    let i : X := ⟨(w >>> 5) % 32,hi⟩
    let j : X := ⟨(w >>> 10) % 32,hj⟩
    have ui : i ∈ U := bounds.yesX 0 i (by simpa [loc,i] using xi)
    have uj : j ∈ U := bounds.yesX 0 j (by simpa [loc,j] using xj)
    have hne : i ≠ j := fun r => ne (congrArg Fin.val r)
    exact False.elim (Bool.noConfusion ((ok.1 i ui j uj hne).symm.trans e))
  · split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      refine ⟨_,h.1,?_⟩
      intro i hi
      have full : ∀ v : X, Nat.testBit 131071 v.val = true := by decide +kernel
      have b := incl h.2 (full i)
      simp only [Nat.testBit_or,Bool.or_eq_true] at b
      exact b.resolve_right (fun hit => bounds.noX 0 i (by simpa [loc] using hit) hi)
    · exact False.elim (obstruction_false data rep bounds ok (Nat.mod_lt _ (by decide)) h)

lemma addX {b : Nat} (hb : b < 17) {i : L} {v : X}
    (h : (tile (2^b)).testBit (loc i v) = true) : (⟨b,hb⟩ : X) = v := by
  rw [tile_bit _ (Nat.pow_lt_pow_right (by decide) hb),Nat.testBit_two_pow] at h
  exact Fin.ext (of_decide_eq_true h)

lemma addA {b : Nat} (hb : b < 7) {i : L} {v : X}
    (h : (byRow (2^b)).testBit (loc i v) = true) : (⟨b,hb⟩ : L) = i := by
  have sm : 2^b < 128 := Nat.pow_lt_pow_right (by decide) hb
  have hit := (row_bits ⟨2^b,sm⟩ i v).symm.trans h
  change Nat.testBit (2^b) i.val = true at hit
  rw [Nat.testBit_two_pow] at hit
  exact Fin.ext (of_decide_eq_true hit)

lemma eitherBit {m n k : Nat} (h : (m ||| n).testBit k = true) :
    m.testBit k = true ∨ n.testBit k = true := by
  simpa only [Nat.testBit_or,Bool.or_eq_true] using h

theorem run_sound (data : Sound g d) (rep : RepresentsRows t T)
    (ok : Feasible g T U A) {fuel z : Nat}
    (bounds : Bounds U A x a p q) (h : run g d ms t fuel x a p q z = true) : Covered ms U := by
  induction fuel generalizing x a p q z with
  | zero => simp [run] at h
  | succ fuel ih =>
    simp only [run] at h
    split at h
    · next hb =>
      simp only [Bool.and_eq_true] at h
      by_cases inside : (⟨z % 32,hb⟩ : X) ∈ U
      · refine ih ⟨?_,bounds.yesA,bounds.noX,bounds.noA⟩ h.1
        intro i v b
        rcases eitherBit b with old | new
        · exact bounds.yesX i v old
        · exact (addX hb new) ▸ inside
      · refine ih ⟨bounds.yesX,bounds.yesA,?_,bounds.noA⟩ h.2
        intro i v b
        rcases eitherBit b with old | new
        · exact bounds.noX i v old
        · exact (addX hb new) ▸ inside
    · split at h
      · next hb =>
        have smallIndex : z % 32 - 17 < 7 := by omega
        simp only [Bool.and_eq_true] at h
        by_cases inside : (⟨z % 32 - 17,smallIndex⟩ : L) ∈ A
        · refine ih ⟨bounds.yesX,?_,bounds.noX,bounds.noA⟩ h.1
          intro i v b
          rcases eitherBit b with old | new
          · exact bounds.yesA i v old
          · exact (addA smallIndex new) ▸ inside
        · refine ih ⟨bounds.yesX,bounds.yesA,bounds.noX,?_⟩ h.2
          intro i v b
          rcases eitherBit b with old | new
          · exact bounds.noA i v old
          · exact (addA smallIndex new) ▸ inside
      · exact close_sound data rep bounds ok h

theorem accepted_sound {j : Fin seven.size} (data : Sound seven[j] d)
    (rep : RepresentsRows t T) {choice z : Nat} (acc : accepted j d t choice z = true) :
    ∃ ms ∈ family j, ∀ U A, Feasible seven[j] T U A → Covered ms U := by
  unfold accepted at acc
  split at acc
  · contradiction
  · next ms eq =>
    refine ⟨ms,List.mem_of_getElem? eq,?_⟩
    intro U A ok
    apply run_sound data rep ok _ acc
    constructor <;> simp

#print axioms accepted_sound
end TwoContacts.Kernel
