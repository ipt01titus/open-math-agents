import Shared

/-! Localise both units of deficit and count the vertices they miss. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

theorem extract_one (d : W → ℕ) {n : ℕ} (h : ∑ z, d z = n+1) :
    ∃ a : W, ∃ d' : W → ℕ, (∑ z, d' z) = n ∧ ∀ z, d z = d' z + if z = a then 1 else 0 := by
  have pos : ∃ a, 0 < d a := by
    by_contra! no
    have zero := sum_eq_zero (s:=univ) (f:=d) fun a _ => Nat.eq_zero_of_le_zero (no a)
    omega
  obtain ⟨a,ha⟩ := pos
  let d' (z : W) := d z - if z = a then 1 else 0
  have e (z : W) : d z = d' z + if z = a then 1 else 0 := by
    unfold d'
    by_cases hz : z = a <;> simp [hz]; omega
  refine ⟨a,d',?_,e⟩
  have t := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun z _ => e z)
  rw [sum_add_distrib] at t
  simpa [h] using t.symm

theorem extract_loss (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (m : G.edgeFinset.card = 97) :
    ∃ u w, Loss G u w := by
  obtain ⟨u,d,hd,hu⟩ := extract_one (debt G) (n:=1) (by have := total ht hi; omega)
  obtain ⟨w,f,hf,hw⟩ := extract_one d (n:=0) hd
  refine ⟨u,w,?_⟩
  intro z
  have e := hu z
  rw [hw] at e
  have t : f z ≤ ∑ x, f x := single_le_sum (fun x _ => Nat.zero_le (f x)) (mem_univ z)
  have := deg7 ht hi z
  unfold debt at e
  omega

def Pivots (G : SimpleGraph W) [DecidableRel G.Adj] :=
  ∀ x, clean G x → ∃ y, Gᶜ.Adj x y ∧ (priv G y x).card = 3

theorem separated (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    {u w : W} (l : Loss G u w) (li : Light G 12) (exists3 : Pivots G) :
    Gᶜ.Adj u w ∧ c G u w = 0 := by
  have all (x : W) (h : x ∈ Out G u w) : 4 ≤ c G u x + c G w x := by
    have cv := clean_out l h
    obtain ⟨xu,xw,m,n⟩ := out_iff.mp h
    obtain ⟨y,e,s⟩ := exists3 x cv
    by_contra! b
    exact forbid ht hi l li cv (by omega) (hit ht hi cv.1 xu (fun a => m a.symm))
      (hit ht hi cv.1 xw (fun a => n a.symm)) e s
  have cap : (Out G u w).card ≤ 15 := by
    by_contra! h
    have := (sharp_walks ht hi l all h.le).1
    omega
  have sz : (Out G u w).card + (insert u (insert w (N G u ∪ N G w))).card = 28 := by
    rw [Out,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
    rfl
  have du : (N G u).card = G.degree u := rfl
  have dw : (N G w).card = G.degree w := rfl
  have ne : u ≠ w := by
    intro eq
    subst w
    simp only [union_idempotent,insert_idem] at sz
    have := card_insert_le u (N G u)
    have := deg7 ht hi u
    omega
  have a : G.degree u = 6 := by have t := l u; simp [ne] at t; omega
  have b : G.degree w = 6 := by have t := l w; simp [Ne.symm ne] at t; omega
  have t := card_union_add_card_inter (N G u) (N G w)
  have pair : Gᶜ.Adj u w := by
    refine ⟨ne,?_⟩
    intro e
    rw [insert_eq_of_mem (mem_union_left (N G w) ((G.mem_neighborFinset ..).mpr e)),
        insert_eq_of_mem (mem_union_right (N G u) ((G.mem_neighborFinset ..).mpr e.symm))] at sz
    unfold N at sz t du dw
    omega
  have x : w ∉ N G u ∪ N G w := by simp [N,pair.2]
  have y : u ∉ insert w (N G u ∪ N G w) := by simp [N,ne,pair.symm.2]
  rw [card_insert_of_notMem y,card_insert_of_notMem x] at sz
  refine ⟨pair,?_⟩
  unfold c
  by_contra bad
  exact shared_stop ht hi l pair all (by omega) (by omega)

#print axioms separated
end CleanRoot
