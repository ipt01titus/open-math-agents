import Boundary

/-! A verified insertion table and pair obstruction on twenty vertices. -/
namespace Audit
open SimpleGraph Finset
/-- Convert a row to a member of an insertion-closed covering family.
The first two fixed vertices a and c are both in the row. -/
lemma assign {V : Type} [Fintype V] [DecidableEq V] (D : SimpleGraph V)
    (g : Array ℕ) (f : Fin 20 ≃ V)
    (adj : ∀ i j, D.Adj (f i) (f j) ↔ (g[i.val]?.getD 0).testBit j.val = true)
    (a c : Fin 20) (p moves : ℕ)
    (next : ∀ (i : Fin 30) (v : Fin 20),
      let j := (moves >>> (5 * (20 * i.val + v.val))) % 32
      let r := (p >>> (20 * i.val)) % 1048576
      let t := (p >>> (20 * j)) % 1048576
      let u := r ^^^ (r &&& g[v.val]?.getD 0)
      (g[a.val]?.getD 0).testBit v.val = true ∨ (g[c.val]?.getD 0).testBit v.val = true ∨
        (j < 30 ∧ t.testBit v.val = true ∧ (u &&& t) = u))
    (S : Finset V) (cl : Dᶜ.IsClique S) (sa : f a ∈ S) (sc : f c ∈ S) :
    ∃ i : Fin 30, ∀ v : Fin 20, f v ∈ S →
      ((p >>> (20 * i.val)) % 1048576).testBit v.val = true := by
  let T : Finset (Fin 20) := univ.filter (fun v => f v ∈ S)
  have safe (x y : Fin 20) (hx : f x ∈ S) (hy : f y ∈ S) :
      (g[x.val]?.getD 0).testBit y.val = false := by
    by_contra! h
    have e := (adj x y).mpr (Bool.eq_true_of_not_eq_false h)
    exact (cl hx hy e.ne).2 e
  have cover (U : Finset (Fin 20)) (le : U ⊆ T) :
      ∃ i : Fin 30, ∀ v ∈ U, ((p >>> (20 * i.val)) % 1048576).testBit v.val = true := by
    induction U using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert v U _ ih =>
      have hv : f v ∈ S := (mem_filter.mp (le (mem_insert_self ..))).2
      have old : U ⊆ T := (subset_insert ..).trans le
      obtain ⟨i,sub⟩ := ih old
      have step := next i v
      dsimp only at step
      rcases step with bad|bad|⟨small,hit,inc⟩
      · simp [safe a v sa hv] at bad
      · simp [safe c v sc hv] at bad
      refine ⟨⟨_,small⟩,?_⟩
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact hit
      have he := congrArg (fun n : ℕ => n.testBit w.val) inc
      have hw' : f w ∈ S := (mem_filter.mp (old hw)).2
      simpa [Nat.testBit_and,Nat.testBit_xor,safe v w hv hw',sub w hw] using he
  obtain ⟨i,hi⟩ := cover T (by exact Subset.rfl)
  exact ⟨i,fun v h => hi v (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

lemma four_of_code {V : Type} [Fintype V] [DecidableEq V] (D : SimpleGraph V)
    [DecidableRel D.Adj] (g : Array ℕ) (f : Fin 20 ≃ V)
    (adj : ∀ i j, D.Adj (f i) (f j) ↔ (g[i.val]?.getD 0).testBit j.val = true)
    (v : Fin 20) (h : ((univ : Finset (Fin 20)).filter
      (fun x => (g[v.val]?.getD 0).testBit x.val)).card = 4) : D.degree (f v) = 4 := by
  have eq : D.neighborFinset (f v) =
      ((univ : Finset (Fin 20)).filter (fun x => (g[v.val]?.getD 0).testBit x.val)).map f.toEmbedding := by
    ext z
    obtain ⟨w,rfl⟩ := f.surjective z
    simp [adj]
  rw [← card_neighborFinset_eq_degree,eq,card_map,h]

set_option maxHeartbeats 1000000 in
lemma obstruct {V : Type} [Fintype V] [DecidableEq V] (D : SimpleGraph V)
    [DecidableRel D.Adj] (g : Array ℕ) (f : Fin 20 ≃ V)
    (adj : ∀ i j, D.Adj (f i) (f j) ↔ (g[i.val]?.getD 0).testBit j.val = true)
    (a b c : Fin 20) (p moves q w : ℕ)
    (path : (g[a.val]?.getD 0).testBit b.val = true ∧
      (g[b.val]?.getD 0).testBit c.val = true ∧ a ≠ c)
    (da : ((univ : Finset (Fin 20)).filter (fun x => (g[a.val]?.getD 0).testBit x.val)).card = 4)
    (db : ((univ : Finset (Fin 20)).filter (fun x => (g[b.val]?.getD 0).testBit x.val)).card = 4)
    (dc : ((univ : Finset (Fin 20)).filter (fun x => (g[c.val]?.getD 0).testBit x.val)).card = 4)
    (next : ∀ (i : Fin 30) (v : Fin 20),
      let j := (moves >>> (5 * (20 * i.val + v.val))) % 32
      let r := (p >>> (20 * i.val)) % 1048576
      let t := (p >>> (20 * j)) % 1048576
      let u := r ^^^ (r &&& g[v.val]?.getD 0)
      (g[a.val]?.getD 0).testBit v.val = true ∨ (g[c.val]?.getD 0).testBit v.val = true ∨
        (j < 30 ∧ t.testBit v.val = true ∧ (u &&& t) = u))
    (good : ∀ i : Fin 30,
      let m := (q >>> (20 * i.val)) % 1048576
      let S := (univ : Finset (Fin 20)).filter (fun x => m.testBit x.val)
      let xs := (List.finRange 20).filter (fun x => m.testBit x.val)
      (S.card == 6 && xs.all (fun x => xs.all (fun y =>
        !(g[x.val]?.getD 0).testBit y.val))) = true)
    (joint : ∀ i j : Fin 30,
      let k := (w >>> (5 * (30 * i.val + j.val))) % 32
      let r := (p >>> (20 * i.val)) % 1048576
      let s := (p >>> (20 * j.val)) % 1048576
      let m := (q >>> (20 * k)) % 1048576
      k < 30 ∧ ((r ||| s) &&& m) = 0) :
    (∃ a b c d e, D.degree a = 4 ∧ D.degree b = 4 ∧ D.degree c = 4 ∧
      D.degree d = 4 ∧ D.degree e = 4 ∧
      D.Adj a b ∧ D.Adj b c ∧ D.Adj c d ∧ D.Adj d e ∧ D.Adj e a) ∨
    (∃ a b c, D.degree a = 4 ∧ D.degree b = 4 ∧ D.degree c = 4 ∧
      a ≠ c ∧ D.Adj a b ∧ D.Adj b c ∧
      ∀ S T : Finset V, Dᶜ.IsClique S → S.card = 6 → a ∈ S → c ∈ S →
        Dᶜ.IsClique T → T.card = 6 → a ∈ T → c ∈ T →
        ∃ U : Finset V, Dᶜ.IsClique U ∧ U.card = 6 ∧ Disjoint S U ∧ Disjoint T U) := by
  right
  refine ⟨f a,f b,f c,four_of_code D g f adj a da,four_of_code D g f adj b db,
    four_of_code D g f adj c dc,fun e => path.2.2 (f.injective e),
    (adj a b).mpr path.1,(adj b c).mpr path.2.1,?_⟩
  intro S T hs _ sa sc ht _ ta tc
  obtain ⟨i,si⟩ := assign D g f adj a c p moves next S hs sa sc
  obtain ⟨j,tj⟩ := assign D g f adj a c p moves next T ht ta tc
  obtain ⟨hk,apart⟩ := joint i j
  let k : Fin 30 := ⟨_,hk⟩
  let m := (q >>> (20 * k.val)) % 1048576
  let U : Finset (Fin 20) := univ.filter (fun x => m.testBit x.val)
  have rep := good k
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_filter,List.mem_finRange,
    true_and,Bool.not_eq_true'] at rep
  refine ⟨U.map f.toEmbedding,?_,(card_map _).trans rep.1,?_,?_⟩
  · intro x hx y hy ne
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hx
    obtain ⟨s,hs',rfl⟩ := mem_map.mp hy
    refine ⟨ne,fun e => ?_⟩
    have neg := rep.2 r (mem_filter.mp hr).2 s (mem_filter.mp hs').2
    exact absurd ((adj r s).mp e) (by simp [neg])
  · apply Finset.disjoint_left.mpr
    intro x hx hu
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hu
    have h := congrArg (fun n : ℕ => n.testBit r.val) apart
    have inU := (mem_filter.mp hr).2
    unfold m k at inU
    simp [Nat.testBit_and,Nat.testBit_or,si r hx,inU] at h
  · apply Finset.disjoint_left.mpr
    intro x hx hu
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hu
    have h := congrArg (fun n : ℕ => n.testBit r.val) apart
    have inU := (mem_filter.mp hr).2
    unfold m k at inU
    simp [Nat.testBit_and,Nat.testBit_or,tj r hx,inU] at h

#print axioms obstruct
end Audit
