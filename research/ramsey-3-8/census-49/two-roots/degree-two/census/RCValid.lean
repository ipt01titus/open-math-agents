import RCBase
namespace RamseyCensus
open Finset SimpleGraph
open scoped Classical

def searchSet {n : Nat} (g : Code) (a : Bool) : Nat → List (Fin n) → Bool
  | 0, _ => true
  | k+1, xs => xs.any fun v => searchSet g a k (xs.filter fun w => decide (v<w) && (edge g v w == a))

theorem search_complete {n : Nat} (g : Code) (b : Bool) (k : Nat) (xs : List (Fin n))
    (s : Finset (Fin n)) (card : s.card = k) (inside : ∀ i ∈ s, i ∈ xs)
    (pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → edge g i j = b) : searchSet g b k xs := by
  induction k generalizing s xs with
  | zero => rfl
  | succ k ih =>
    have nonempty : s.Nonempty := Finset.card_pos.mp (by omega)
    let v := s.min' nonempty
    have mem : v ∈ s := min'_mem _ _
    apply List.any_eq_true.mpr
    refine ⟨v,inside v mem,?_⟩
    apply ih _ (s.erase v)
    · rw [card_erase_of_mem mem,card]; omega
    · intro w hw
      obtain ⟨ne,sw⟩ := mem_erase.mp hw
      have lt : v<w := lt_of_le_of_ne (min'_le _ _ sw) ne.symm
      simp [inside w sw,lt,pair v mem w sw ne.symm]
    · intro i hi j hj
      exact pair i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)

def Checks (t n : Nat) (g : Code) : Prop :=
  (∀ i j : Fin n, edge g i j = edge g j i) ∧ (∀ i : Fin n, edge g i i = false) ∧
  searchSet g true 3 (List.finRange n) = false ∧ searchSet g false t (List.finRange n) = false

theorem realizes {n t : Nat} {g : Code} (h : Checks t n g) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ Gᶜ.CliqueFree t ∧
      ∀ i j : Fin n, G.Adj i j ↔ edge g i j = true := by
  obtain ⟨symm,irr,tri,free⟩ := h
  let G : SimpleGraph (Fin n) := {
    Adj := fun i j => edge g i j = true
    symm := ⟨fun i j e => (symm i j).symm.trans e⟩
    loopless := ⟨fun i e => by simp [irr] at e⟩ }
  refine ⟨G,?_,?_,fun _ _ => Iff.rfl⟩
  · intro s hs
    have b := search_complete g true 3 (List.finRange n) s hs.2 (fun i _ => List.mem_finRange i)
      (fun _ hi _ hj ne => hs.1 hi hj ne)
    simp [tri] at b
  · intro s hs
    have b := search_complete g false t (List.finRange n) s hs.2 (fun i _ => List.mem_finRange i)
      (fun _ hi _ hj ne => Bool.eq_false_iff.mpr (hs.1 hi hj ne).2)
    simp [free] at b

def tally {n : Nat} (p : Fin n → Bool) : Nat := ∑ i, (p i).toNat
theorem tally_perm {n : Nat} (e : Equiv.Perm (Fin n)) {p q : Fin n → Bool}
    (h : ∀ i, p i = q (e i)) : tally p = tally q :=
  Fintype.sum_equiv e _ _ fun i => congrArg Bool.toNat (h i)

def pairs {n : Nat} (p : Fin n → Fin n → Bool) : Nat := ∑ i, tally (p i)
theorem pairs_perm {n : Nat} (e : Equiv.Perm (Fin n)) {p q : Fin n → Fin n → Bool}
    (h : ∀ i j, p i j = q (e i) (e j)) : pairs p = pairs q :=
  Fintype.sum_equiv e _ _ fun i => tally_perm e (h i)

def signature (n : Nat) (g : Code) : Nat × Nat :=
  (pairs (n := n) (fun i j => edge g i j),
   pairs (n := n) (fun i j => decide (i ≠ j) &&
      (tally (n := n) (fun k => edge g i k && edge g j k) == 3)))

theorem signature_perm {n : Nat} {g h : Code} (e : Equiv.Perm (Fin n))
    (eq : ∀ i j : Fin n, edge g i j = edge h (e i) (e j)) : signature n g = signature n h := by
  apply Prod.ext
  · exact pairs_perm e eq
  · apply pairs_perm e
    intro i j
    have cov : tally (n := n) (fun k => edge g i k && edge g j k) =
        tally (n := n) (fun k => edge h (e i) k && edge h (e j) k) :=
      tally_perm e (fun k => by rw [eq i k,eq j k])
    simp [cov]
end RamseyCensus
