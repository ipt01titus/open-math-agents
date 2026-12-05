import Mathlib
/-! Finding many spaced mixed rows or columns of a balanced square grid. -/
namespace ScanGridBalance

def rows {I J : Type*} [DecidableEq I] (s : Finset (I × J)) := s.image Prod.fst

theorem few_mixed {k : ℕ} (a b : Finset (Fin (4*k) × Fin (4*k)))
    (ha : a.card = 8*k*k) (hb : b.card = 8*k*k) :
    2*k ≤ (rows a ∩ rows b).card ∨
    ((∃ i, i ∉ rows a) ∧ (∃ i, i ∉ rows b)) := by
  classical
  by_cases hm : 2*k ≤ (rows a ∩ rows b).card
  · exact Or.inl hm
  right
  have missing (x y : Finset (Fin (4*k) × Fin (4*k)))
      (count : y.card = 8*k*k) (small : (rows x ∩ rows y).card < 2*k) : ∃ i, i ∉ rows x := by
    by_contra! all
    have sub : y ⊆ (rows x ∩ rows y) ×ˢ Finset.univ := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨all p.1,
        Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩, Finset.mem_univ _⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, count] at bound
    have pos : 0 < 4*k := by omega
    have lt := Nat.mul_lt_mul_of_pos_right small pos
    nlinarith
  exact ⟨missing a b hb (by omega), missing b a ha (by rw [Finset.inter_comm]; omega)⟩

theorem step_on_fin {n : ℕ} (f : Fin (n+1) → Bool) (x y : Fin (n+1)) (h : f x ≠ f y) :
    ∃ i : Fin n, f i.castSucc ≠ f i.succ := by
  by_contra! he
  have hc (z : Fin (n+1)) : f z = f 0 :=
    Fin.induction rfl (fun i ih => (he i).symm.trans ih) z
  exact h ((hc x).trans (hc y).symm)

theorem one_parity {n k : ℕ} (s : Finset (Fin n)) (h : 2*k ≤ s.card) :
    k ≤ (s.filter (fun i => i.val % 2 = 0)).card ∨
    k ≤ (s.filter (fun i => i.val % 2 ≠ 0)).card := by
  have e := Finset.card_filter_add_card_filter_not (s:=s) (p:=fun i => i.val % 2 = 0)
  change (s.filter (fun i => i.val % 2 = 0)).card +
    (s.filter (fun i => i.val % 2 ≠ 0)).card = s.card at e
  omega

#print axioms few_mixed
#print axioms step_on_fin
#print axioms one_parity
end ScanGridBalance
