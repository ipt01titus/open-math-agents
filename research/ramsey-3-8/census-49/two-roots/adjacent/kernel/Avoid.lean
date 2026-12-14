import TestPair

/-! Three prechecked independent fives suffice for the two exceptional pairs. -/
namespace LastPair
open Finset SimpleGraph RamseyCensus Sixteen

variable {W : Type} [Fintype W] [DecidableEq W]
    {D : SimpleGraph W} [DecidableRel D.Adj] {g : Code} {e : V ↪ W}

theorem avoid (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (rep : ∀ i j, D.Adj (e i) (e j) ↔ edge g i j = true)
    (x y b : W) (xb : Dᶜ.Adj x b) (byy : D.Adj b y) (db : D.degree b = 4)
    (out : ∀ i, Dᶜ.Adj y (e i))
    (cover : ∀ z, z ≠ y → D.Adj b z → ∃ i, e i = z)
    (xx : ∀ u, e u ≠ x)
    {i j t : V} (contacts : ∀ u, D.Adj x (e u) ↔ u = i ∨ u = j)
    (cert : shields g i j t) : ¬D.Adj b (e t) := by
  intro bt
  let A := (D.neighborFinset b).erase y
  have et : e t ∈ A := mem_erase.mpr ⟨(out t).ne.symm,(D.mem_neighborFinset ..).mpr bt⟩
  have n : A.card = 3 := by
    unfold A
    rw [card_erase_of_mem ((D.mem_neighborFinset ..).mpr byy),card_neighborFinset_eq_degree,db]
  obtain ⟨p,q,_,eq⟩ := Finset.card_eq_two.mp (show (A.erase (e t)).card = 2 by
    rw [card_erase_of_mem et,n])
  have sub : ({p,q} : Finset W) ⊆ A := eq ▸ erase_subset _ _
  have lift (z : W) (hz : z ∈ A) : ∃ u, e u = z :=
    cover z (mem_erase.mp hz).1 ((D.mem_neighborFinset ..).mp (mem_erase.mp hz).2)
  obtain ⟨u,rfl⟩ := lift p (sub (by simp))
  obtain ⟨v,rfl⟩ := lift q (sub (by simp))
  have safe (l m : V) (h : e l ∈ A) (k : e m ∈ A) : edge g l m = false :=
    Bool.eq_false_iff.mpr (fun z => NextRoot.stable tri b (mem_erase.mp h).2
      (mem_erase.mp k).2 ((rep l m).mpr z))
  have hu := sub (show e u ∈ ({e u,e v} : Finset W) by simp)
  have hv := sub (show e v ∈ ({e u,e v} : Finset W) by simp)
  obtain ⟨r,good⟩ := cert.2 u v (safe _ _ et hu) (safe _ _ et hv) (safe _ _ hu hv)
  let F : Fin 5 ↪ W := ⟨fun k => e (five g r k),by
    intro k l h
    by_contra ne
    exact ((cert.1 r).2 k l ne).1 (e.injective h)⟩
  have h5 : Dᶜ.IsNClique 5 (univ.map F) := by
    refine ⟨?_,by rw [card_map,card_univ,Fintype.card_fin]⟩
    intro p hp q hq ne
    obtain ⟨k,_,rfl⟩ := mem_map.mp hp
    obtain ⟨l,_,rfl⟩ := mem_map.mp hq
    refine ⟨ne,fun a => ?_⟩
    have h := (rep (five g r k) (five g r l)).mp a
    rw [((cert.1 r).2 k l (fun h => ne (congrArg F h))).2] at h
    contradiction
  have h6 := h5.insert (a:=x) (by
    intro p hp
    obtain ⟨k,_,rfl⟩ := mem_map.mp hp
    refine ⟨(xx (five g r k)).symm,fun adj => ?_⟩
    have h := (cert.1 r).1 k
    exact ((contacts (five g r k)).mp adj).elim h.1 h.2.1)
  apply free _ (h6.insert (a:=b) ?_)
  intro p hp
  rcases mem_insert.mp hp with rfl|h
  · exact xb.symm
  obtain ⟨k,_,rfl⟩ := mem_map.mp h
  refine ⟨fun h => (out (five g r k)).2 (h ▸ byy.symm),fun adj => ?_⟩
  have a : e (five g r k) ∈ A.erase (e t) := mem_erase.mpr
    ⟨e.injective.ne ((cert.1 r).1 k).2.2,
      mem_erase.mpr ⟨(out _).ne.symm,(D.mem_neighborFinset ..).mpr adj⟩⟩
  rw [eq,mem_insert,mem_singleton] at a
  exact a.elim (e.injective.ne (good k).1) (e.injective.ne (good k).2)

#print axioms avoid
end LastPair
