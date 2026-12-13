import Sparse

/-! Verify relabellings and reject graphs above the 37-edge bound. -/
namespace Sixteen
open Finset SimpleGraph RamseyCensus

def volume (g : Code) : Nat :=
  ∑ i : V, ∑ j : V, if edge g i j = true then 1 else 0

theorem volume_eq {G : Graph} [DecidableRel G.Adj] {g : Code}
    (h : Represents G g) : volume g = 2 * G.edgeFinset.card := by
  obtain ⟨e,eq⟩ := h
  rw [← G.sum_degrees_eq_twice_card_edges, ← Equiv.sum_comp e (fun i => G.degree i)]
  apply sum_congr rfl
  intro i _
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have ct := Finset.sum_boole (R:=Nat) (G.Adj (e i)) (univ : Finset V)
  rw [Nat.cast_id] at ct
  rw [← ct, ← Equiv.sum_comp e (fun w => if G.Adj (e i) w then (1 : Nat) else 0)]
  simp only [eq]

def Route (g : Code) (xs : Array Code) (x : Nat × Nat) : Prop :=
  if x.1 < xs.size then
    let p := readOrder 15 x.2
    (∀ i j : V, p i = p j → i = j) ∧
    ∀ i j : V, edge g i j = edge (xs[x.1]?.getD #[]) (p i) (p j)
  else 74 < volume g

instance (g : Code) (xs : Array Code) (x : Nat × Nat) : Decidable (Route g xs x) := by
  unfold Route
  split <;> infer_instance

theorem routed {G : Graph} [DecidableRel G.Adj] {g : Code}
    {xs : Array Code} {x : Nat × Nat} (rep : Represents G g)
    (cap : G.edgeFinset.card ≤ 37) (ok : Route g xs x) : Covered G xs := by
  unfold Route at ok
  split at ok
  · rename_i lt
    obtain ⟨e,he⟩ := rep
    let p := readOrder 15 x.2
    let q := Equiv.ofBijective p ⟨ok.1,Finite.injective_iff_surjective.mp ok.1⟩
    refine ⟨⟨x.1,lt⟩,q.symm.trans e,?_⟩
    intro i j
    change G.Adj (e (q.symm i)) (e (q.symm j)) ↔ edge xs[x.1] i j = true
    have eq : ∀ a b : V, edge g a b = edge (xs[x.1]?.getD #[]) (q a) (q b) := ok.2
    simp [he,eq,lt]
  · have := volume_eq rep
    omega

def Migrates (src xs : Array Code) (targets : Array (Nat × Nat)) (i : Nat) : Prop :=
  Route (src[i]?.getD #[]) xs (targets[i]?.getD (0,0))

theorem migrate {G : Graph} [DecidableRel G.Adj] {src xs : Array Code}
    {targets : Array (Nat × Nat)} (cap : G.edgeFinset.card ≤ 37)
    (h : Covered G src) (ok : Window (Migrates src xs targets) 0 src.size) :
    Covered G xs := by
  obtain ⟨j,hj⟩ := h
  have step := ok j (Nat.zero_le _) (by simp)
  unfold Migrates at step
  simp only [Array.getElem?_eq_getElem j.isLt,Option.getD_some] at step
  exact routed hj cap step

end Sixteen
