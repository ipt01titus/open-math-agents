import RCRoot
namespace RamseyCensus
open Finset SimpleGraph
open scoped Classical
variable {V : Type*}
def Fits (G : SimpleGraph V) (z : V) (S : Set V) (n : Nat) (g : Code) : Prop :=
  ∃ (f : Fin n ↪ V) (hn : 0 < n), f ⟨0,hn⟩ = z ∧ (∀ i, f i ∈ S) ∧
    ∀ i j, G.Adj (f i) (f j) ↔ edge g i j = true
theorem extendFits {G : SimpleGraph V} {z w : V} {t n : Nat} {S : Set V} {g : Code} {dest : Array Code}
    (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree t) (h : Fits G z S n g)
    (out : w ∉ S) (adj : G.Adj w z) (step : RootStep t n g dest) :
    ∃ k : Fin dest.size, Fits G z (insert w S) (n+1) dest[k] := by
  classical
  obtain ⟨f,hn,hroot,inS,graph⟩ := h
  have fresh (i : Fin n) : f i ≠ w := fun e => out (e ▸ inS i)
  let ft := Fin.snoc (α := fun _ : Fin (n+1) => V) (fun i => f i) w
  have ftinj : Function.Injective ft := Fin.snoc_injective_iff.mpr ⟨f.injective, by
    rintro ⟨i,hi⟩
    exact fresh i hi⟩
  let bits := List.ofFn (fun i : Fin n => decide (G.Adj w (f i)))
  let bv := BitVec.ofBoolListLE bits
  let m := bv.toNat
  have bound : m < 2^n := by simpa [bits] using bv.isLt
  have test (i : Fin n) : m.testBit i = decide (G.Adj w (f i)) := by
    change bv.getLsbD i = _
    rw [show bv.getLsbD i.val = bits.getD i.val false from BitVec.getLsbD_ofBoolListLE]
    rw [List.getD_eq_getElem _ _ (by simpa [bits] using i.isLt)]
    simp [bits]
  have mixed (i j : Fin (n+1)) :
      G.Adj (ft i) (ft j) ↔ extended n g m i j = true := by
    change G.Adj (Fin.snoc (α := fun _ : Fin (n+1) => V) f w i) (Fin.snoc (α := fun _ : Fin (n+1) => V) f w j) ↔ _
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp [extended]
    · rename_i j
      simp [extended, test j, Nat.ne_of_lt j.isLt]
    · rename_i i
      simpa [extended, test i, Nat.ne_of_lt i.isLt] using
        (G.adj_comm (u := f i) (v := w))
    · rename_i i j
      simpa [extended, Nat.ne_of_lt i.isLt, Nat.ne_of_lt j.isLt] using graph i j
  have legal : Legal t n g m := by
    constructor
    · intro i j hi hj
      rw [test, decide_eq_true_eq] at hi hj
      apply Bool.eq_false_iff.mpr
      intro h
      have a := (graph i j).mpr h
      exact G.isIndepSet_neighborSet_of_triangleFree tri w hi hj a.ne a
    · intro s card independent
      by_contra! misses
      let F : Fin n ↪ V := f
      have cs : Gᶜ.IsNClique s.card (s.map F) := by
        refine ⟨?_, card_map _⟩
        intro x hx y hy xy
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
        refine ⟨xy, fun a => ?_⟩
        have h := independent i hi j hj (fun h => xy (congrArg F h))
        exact Bool.noConfusion (h.symm.trans ((graph i j).mp a))
      have inert (v) (hw : v ∈ s.map F) : Gᶜ.Adj w v := by
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
        refine ⟨(fresh i).symm, ?_⟩
        have h := misses i hi
        intro a
        have hit : m.testBit i = true := (test i).trans (decide_eq_true a)
        simp [hit] at h
      exact free _ (card ▸ cs.insert inert)
  have rb : m.testBit 0 := by
    have := test ⟨0,hn⟩
    change m.testBit 0 = decide (G.Adj w (f ⟨0,hn⟩)) at this
    simpa [this,hroot,adj]
  obtain ⟨k,p,fixed,hp⟩ := step m bound rb legal
  let e : Fin (n+1) ↪ V := ⟨fun i => ft (p.symm i),ftinj.comp p.symm.injective⟩
  have inv : p.symm 0 = 0 := p.symm_apply_eq.mpr fixed.symm
  have zero : (0 : Fin (n+1)) = (⟨0,hn⟩ : Fin n).castSucc := Fin.ext rfl
  refine ⟨k,e,Nat.zero_lt_succ _,?_,?_,?_⟩
  · change ft (p.symm 0) = z
    rw [inv,zero]
    change (Fin.snoc (α := fun _ : Fin (n+1) => V) (fun i => f i) w (⟨0,hn⟩ : Fin n).castSucc) = z
    rw [Fin.snoc_castSucc]
    exact hroot
  · intro j
    change ft (p.symm j) ∈ insert w S
    generalize p.symm j = i
    induction i using Fin.lastCases with
    | last => simp [ft]
    | cast i => simpa [ft] using (Set.mem_insert_of_mem w (inS i))
  · intro i j
    change G.Adj (ft (p.symm i)) (ft (p.symm j)) ↔ _
    rw [mixed,hp,p.apply_symm_apply,p.apply_symm_apply]
end RamseyCensus
