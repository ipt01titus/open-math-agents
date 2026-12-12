import Engine

/-! No feasible contact can reach an obstruction recorded at a leaf. -/
namespace TwoContacts.Kernel
open Finset RamseyCensus

structure Bounds (U : Finset X) (A : Finset L) (x a p q : Nat) : Prop where
  yesX : ∀ i v, x.testBit (loc i v) = true → v ∈ U
  yesA : ∀ i v, a.testBit (loc i v) = true → i ∈ A
  noX : ∀ i v, p.testBit (loc i v) = true → v ∉ U
  noA : ∀ i v, q.testBit (loc i v) = true → i ∉ A

variable {g : Code} {d : Book} {t x a p q : Nat} {T : Rows} {U : Finset X} {A : Finset L}

theorem obstruction_false (data : Sound g d) (rep : RepresentsRows t T)
    (bounds : Bounds U A x a p q) (ok : Feasible g T U A)
    {k j tag : Nat} (hj : j < 128) (proof : obstruction d t x a p q k j tag = true) : False := by
  let S := pick (n:=17) (points d k)
  let J := pick (n:=7) j
  let s := tile (points d k)
  let r := byRow j
  let hit := t &&& s &&& r
  simp only [obstruction,Bool.and_eq_true,decide_eq_true_eq] at proof
  obtain ⟨hk,proof⟩ := proof
  have info : S.card = weight d k ∧ Stable g S := data ⟨k,hk⟩
  have jc : J.card = rowSize j := sizes ⟨j,hj⟩
  have rb (i : L) (v : X) (hi : i ∈ J) : r.testBit (loc i v) = true :=
    (row_bits ⟨j,hj⟩ i v).trans (mem_pick.mp hi)
  have sb (i : L) (v : X) (hv : v ∈ S) : s.testBit (loc i v) = true :=
    (tile_bit _ (Nat.mod_lt _ (by decide)) i v).trans (mem_pick.mp hv)
  have hb (i : L) (v : X) (hi : i ∈ J) (hv : v ∈ S) (ht : v ∈ T i) :
      hit.testBit (loc i v) = true := by
    simp only [hit,Nat.testBit_and,rep i v ht,sb i v hv,rb i v hi,Bool.and_self]
  have miss (h : ∀ i ∈ J, ∀ v ∈ S, hit.testBit (loc i v) = true → i ∈ A ∧ v ∈ U) :
      Avoids (cut T U A) J S := by
    intro i hi
    apply Finset.disjoint_left.mpr
    intro v hcut hv
    unfold cut at hcut
    split at hcut
    · obtain ⟨ht,hu⟩ := mem_sdiff.mp hcut
      exact hu (h i hi v hv (hb i v hi hv ht)).2
    · next no => exact no (h i hi v hv (hb i v hi hv hcut)).1
  have sc := info.1
  split at proof
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at proof
    obtain ⟨⟨num,ra⟩,hx⟩ := proof
    have sub : J ⊆ A := fun i hi => bounds.yesA i 0 (incl ra (rb i 0 hi))
    have av := miss fun i hi v _ b => ⟨sub hi,bounds.yesX i v (incl hx b)⟩
    have lim := ok.2.2 J S info.2 av (Or.inl sub)
    omega
  · split at proof
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at proof
      obtain ⟨num,both⟩ := proof
      have av := miss (by
        intro i _ v _ h
        have b := incl both h
        simp only [Nat.testBit_and,Bool.and_eq_true] at b
        exact ⟨bounds.yesA i v b.2,bounds.yesX i v b.1⟩)
      have lim := ok.2.1 J S info.2 av
      omega
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at proof
      obtain ⟨⟨⟨num,rq⟩,sp⟩,empty⟩ := proof
      have disJ : Disjoint J A := Finset.disjoint_left.mpr fun {i} hi =>
        bounds.noA i 0 (incl rq (rb i 0 hi))
      have disS : Disjoint S U := Finset.disjoint_left.mpr fun {v} hv =>
        bounds.noX 0 v (incl sp (sb 0 v hv))
      have av := miss (by
        intro i _ v _ h
        change hit = 0 at empty
        simp [empty] at h)
      have lim := ok.2.2 J S info.2 av (Or.inr ⟨disJ,disS⟩)
      omega

end TwoContacts.Kernel
