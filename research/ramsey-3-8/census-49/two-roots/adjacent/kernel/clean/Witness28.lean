import Windows28

/-! Lift a concrete independent eight to any relabelling of its graph and rows. -/
open Finset SimpleGraph RamseyNumbers RootCount
namespace CleanRoot

structure Entry where
  graph : Fin 20 → ℕ
  rows : Fin 7 → ℕ
  J : Finset (Fin 7)
  S : Finset (Fin 20)

def Valid (t : Entry) : Prop :=
  t.J.card ≤ 4 ∧ 8 ≤ t.J.card + t.S.card ∧
    (∀ x ∈ t.S, ∀ y ∈ t.S, (t.graph x).testBit y.val = false) ∧
    (∀ i ∈ t.J, ∀ x ∈ t.S, (t.rows i).testBit x.val = false)

def Checked (ts : List Entry) : Prop := ∀ t ∈ ts, Valid t

theorem push {t : Entry} {ts : List Entry} (h : Valid t) (all : Checked ts) :
    Checked (t :: ts) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | m
  · exact h
  · exact all u m

theorem done : Checked [] := by intro t h; simp at h

variable {V I : Type}

def Listed (ts : List Entry) (D : SimpleGraph V) (M : I → Finset V) : Prop :=
  ∃ t ∈ ts, ∃ (f : Fin 20 ↪ V) (g : Fin 7 ↪ I),
    (∀ x y, D.Adj (f x) (f y) ↔ (t.graph x).testBit y.val = true) ∧
    (∀ i x, f x ∈ M (g i) ↔ (t.rows i).testBit x.val = true)

theorem lift_entry {ts : List Entry} {D : SimpleGraph V} {M : I → Finset V}
    (checked : Checked ts) (hit : Listed ts D M) :
    ∃ (J : Finset I) (S : Finset V), J.card ≤ 4 ∧ Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card := by
  obtain ⟨t,mt,f,g,edges,rows⟩ := hit
  obtain ⟨size,total,stable,miss⟩ := checked t mt
  refine ⟨t.J.map g,t.S.map f,by rwa [card_map],?_,?_,by rwa [card_map,card_map]⟩
  · intro a ha b hb ne
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    refine ⟨ne,fun e => ?_⟩
    have := (edges x y).mp e
    rw [stable x hx y hy] at this
    contradiction
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  apply Finset.disjoint_left.mpr
  intro b mem hb
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hb
  have := (rows i x).mp mem
  rw [miss i hi x hx] at this
  contradiction

/-- The outstanding enumeration only has to cover the families passing every
two-row test. No triple or quadruple search occurs in this premise. -/
def Cover (ts : List Entry) (d e : ℕ) : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 49 →
    D.degree y = d → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 19 - d ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ e) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (48 ≤ D.edgeFinset.card → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    Spaced M → (∀ i, 4 ≤ (M i).card ∧ Eligible D (M i)) →
    (∀ i j, i ≠ j → ∀ S : Finset V, Dᶜ.IsClique S →
      Disjoint (M i) S → Disjoint (M j) S → S.card ≤ 5) →
    Listed ts D M

theorem window_of_cover {ts : List Entry} {d e : ℕ}
    (audit : Checked ts) (cover : Cover ts d e) : Window d e 4 := by
  intro V I fv dv fi di D dec y M n num tri free lb ub dy mn mx seed maximal sizes column sep good
  by_contra no
  apply no
  apply lift_entry audit
  apply cover V I D y M n num tri free lb ub dy mn mx seed maximal sizes column sep good
  intro i j ne S st a b
  by_contra! h
  apply no
  have sz : ({i,j} : Finset I).card = 2 := by simp [ne]
  refine ⟨{i,j},S,by omega,st,?_,by omega⟩
  intro k hk
  rcases mem_insert.mp hk with rfl|t
  · exact a
  rw [mem_singleton.mp t]
  exact b

#print axioms lift_entry
#print axioms window_of_cover
end CleanRoot
