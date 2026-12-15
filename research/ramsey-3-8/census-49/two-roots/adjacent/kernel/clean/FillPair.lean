import Separate

/-! Add the missing edge to turn the last case into a seven-regular graph. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

theorem fill (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    {u w : W} (l : Loss G u w) (pair : Gᶜ.Adj u w) (none : c G u w = 0) :
    ∃ (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      H.CliqueFree 3 ∧ Hᶜ.CliqueFree 8 ∧ ∀ x, H.degree x = 7 := by
  classical
  let H : SimpleGraph W := {
    Adj := fun x y => G.Adj x y ∨ x = u ∧ y = w ∨ x = w ∧ y = u
    symm := by
      constructor
      rintro x y (e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact .inl e.symm
      · exact .inr (.inr ⟨rfl,rfl⟩)
      · exact .inr (.inl ⟨rfl,rfl⟩)
    loopless := by
      constructor
      rintro x (e|⟨a,b⟩|⟨b,a⟩)
      · exact e.ne rfl
      · exact pair.ne (a.symm.trans b)
      · exact pair.ne (a.symm.trans b)
  }
  have impossible (z : W) (p : H.Adj u z) (q : H.Adj w z) : False := by
    have du := p.ne
    have dw := q.ne
    have a : G.Adj u z := by simpa [H,pair.ne,Ne.symm dw] using p
    have b : G.Adj w z := by simpa [H,pair.symm.ne,Ne.symm du] using q
    have t : 0 < c G u w := card_pos.mpr
      ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr a,(G.mem_neighborFinset ..).mpr b⟩⟩
    omega
  have old (x y z : W) (e : H.Adj x y) (p : H.Adj x z) (q : H.Adj y z) : G.Adj x y := by
    rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e
    · exact (impossible z p q).elim
    · exact (impossible z q p).elim
  refine ⟨H,inferInstance,?_,?_,?_⟩
  · intro S h
    obtain ⟨a,b,z,ab,az,bz,_⟩ := SimpleGraph.is3Clique_iff.mp h
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨old a b z ab az bz, old a z b az ab bz.symm, old b z a bz ab.symm az.symm⟩)
  · intro S h
    refine hi S ⟨?_,h.2⟩
    intro x hx y hy n
    exact ⟨n,fun e => (h.1 hx hy n).2 (Or.inl e)⟩
  intro x
  have d := l x
  change (N H x).card = 7
  by_cases xu : x = u
  · subst x
    have e : N H u = insert w (N G u) := by
      ext y
      simp [N,H,pair.ne,or_comm]
    rw [e,card_insert_of_notMem (by simp [N,pair.2])]
    simpa [N,pair.ne] using d
  by_cases xw : x = w
  · subst x
    have e : N H w = insert u (N G w) := by
      ext y
      simp [N,H,pair.symm.ne,or_comm]
    rw [e,card_insert_of_notMem (by simp [N,pair.symm.2])]
    simpa [N,pair.symm.ne] using d
  have e : N H x = N G x := by ext y; simp [N,H,xu,xw]
  rw [e]
  simpa [N,xu,xw] using d

#print axioms fill
end CleanRoot
