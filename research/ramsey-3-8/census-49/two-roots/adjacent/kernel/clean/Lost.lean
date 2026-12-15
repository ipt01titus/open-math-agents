import Charged
import CleanWing

/-! Any clean first root in the 97-edge boundary case sends at least
four two-edge walks to the two units of degree deficit, counted with multiplicity. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

def Loss (G : SimpleGraph W) [DecidableRel G.Adj] (u w : W) : Prop :=
  ∀ z, G.degree z + (if z = u then 1 else 0) + (if z = w then 1 else 0) = 7

theorem loss_sum {u w : W} (loss : Loss G u w) (a : W) :
    load G a = (if u ∈ N G a then 1 else 0) + (if w ∈ N G a then 1 else 0) := by
  have d (z : W) : debt G z = (if z = u then 1 else 0) + (if z = w then 1 else 0) := by
    have := loss z
    unfold debt
    omega
  unfold load
  simp only [d,sum_add_distrib,Finset.sum_ite_eq',N]

theorem load_pair (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) {u w v y p q : W}
    (loss : Loss G u w) (dy : G.degree y = 7) (cv : clean G v)
    (pq : p ≠ q) (vy : Gᶜ.Adj v y) (size : (priv G v y).card = 3)
    (hp : p ∈ priv G y v) (hq : q ∈ priv G y v)
    (lp : priv G v y ⊆ N G p) (lq : priv G v y ⊆ N G q)
    (low : u ∈ N G y ∨ w ∈ N G y) : load G p + load G q ≤ 1 := by
  have yp := (G.mem_neighborFinset ..).mp (mem_sdiff.mp hp).1
  have yq := (G.mem_neighborFinset ..).mp (mem_sdiff.mp hq).1
  have notlow (z : W) (m : z ∈ N G y) : z ∉ N G p ∧ z ∉ N G q := by
    exact ⟨fun h => stable ht y (mem_sdiff.mp hp).1 m ((G.mem_neighborFinset ..).mp h),
           fun h => stable ht y (mem_sdiff.mp hq).1 m ((G.mem_neighborFinset ..).mp h)⟩
  have eq : insert y (priv G v y) = N G p ∩ N G q := by
    have nv : y ∉ priv G v y := fun m => vy.2 ((G.mem_neighborFinset ..).mp (mem_sdiff.mp m).1)
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr yp.symm,
        (G.mem_neighborFinset ..).mpr yq.symm⟩) (subset_inter lp lq)
    rw [card_insert_of_notMem nv,size]
    exact bound ht hi p q pq
  have avoid (z : W) (hz : z = u ∨ z = w) : ¬(z ∈ N G p ∧ z ∈ N G q) := by
    intro h
    have hz' : z ∈ N G p ∩ N G q := mem_inter.mpr h
    rw [← eq] at hz'
    have full : G.degree z = 7 := (mem_insert.mp hz').elim
      (fun a => a.symm ▸ dy) (fun t => cv.2 _ (mem_sdiff.mp t).1)
    have hh := loss z
    rcases hz with h|h <;> simp [h] at hh full <;> omega
  have a := avoid u (Or.inl rfl)
  have b := avoid w (Or.inr rfl)
  rw [loss_sum loss,loss_sum loss]
  rcases low with h|h
  · rw [if_neg (notlow u h).1, if_neg (notlow u h).2]
    split_ifs <;> first | omega | exact False.elim (by solve_by_elim [And.intro])
  · rw [if_neg (notlow w h).1, if_neg (notlow w h).2]
    split_ifs <;> first | omega | exact False.elim (by solve_by_elim [And.intro])

set_option maxHeartbeats 2200000 in
theorem forbid (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    {u w v y : W} (loss : Loss G u w) (li : Light G 12) (cv : clean G v)
    (bad : c G u v + c G w v ≤ 3) (pu : 1 ≤ c G u v) (pw : 1 ≤ c G w v)
    (pair : Gᶜ.Adj v y) (sy : (priv G y v).card = 3) : False := by
  have easy (z : W) : c G z v ≤ 3 → G.degree z < 7 →
      4 ≤ (priv G z v).card := by
    intro _ d
    have e := cut (G:=G) z v
    have f := loss z
    split_ifs at f <;> subst_vars <;> omega
  have dy : G.degree y = 7 := by
    have e := cut (G:=G) y v
    have f := loss y
    split_ifs at f <;> subst_vars <;> omega
  let X := priv G v y
  let Y := priv G y v
  have sx : X.card = 3 := (swap_size (cv.1.trans dy.symm)).trans sy
  have low (z : W) (hz : z ∈ Y) : 4 ≤ (priv G z v).card := by
    have h : c G z v ≤ 3 := (card_le_card (subcol ht hz)).trans sx.le
    by_cases d : G.degree z < 7
    · exact easy z h d
    have := cut (G:=G) z v
    omega
  have wt : (∑ z ∈ Y, (priv G z v).card) ≤ 12 := li v cv y pair sy
  have fixed (z : W) (hz : z ∈ Y) : (priv G z v).card = 4 := by
    by_contra h
    have l := sum_lt_sum low ⟨z,hz,lt_of_le_of_ne (low z hz) (Ne.symm h)⟩
    rw [sum_const,show Y.card = 3 from sy] at l
    norm_num at l
    omega
  have full (z : W) (hz : z ∈ Y) (dz : G.degree z = 7) : X ⊆ N G z := by
    have e := cut (G:=G) z v
    have := fixed z hz
    have eq : N G z ∩ N G v = X := eq_of_subset_of_card_le (subcol ht hz)
      (show X.card ≤ c G z v by omega)
    exact eq ▸ (inter_subset_left : N G z ∩ N G v ⊆ N G z)
  have existsLow : ∃ t ∈ Y, G.degree t ≠ 7 := by
    by_contra! h
    have cy : clean G y := by
      refine ⟨dy,?_⟩
      intro z hz
      by_cases m : z ∈ N G v
      · exact cv.2 z m
      exact h z (mem_sdiff.mpr ⟨hz,m⟩)
    exact noFull ht hi v y cv cy pair sx sy (fun a ha z hz =>
      ((G.mem_neighborFinset ..).mp (full z hz (h z hz) ha)).symm)
  obtain ⟨t,th,dt⟩ := existsLow
  have allHigh (z : W) (hz : z ∈ Y.erase t) : G.degree z = 7 := by
    obtain ⟨ne,hz⟩ := mem_erase.mp hz
    have a := cut (G:=G) z v
    have b := cut (G:=G) t v
    have f := fixed z hz
    have g := fixed t th
    have q := loss t
    have r := loss z
    by_contra hh
    split_ifs at q r <;> subst_vars <;> first | contradiction | omega
  have sz : (Y.erase t).card = 2 := by rw [card_erase_of_mem th,show Y.card = 3 from sy]
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp (show 1 < (Y.erase t).card by omega)
  have dp := allHigh p hp
  have dq := allHigh q hq
  have py := (mem_erase.mp hp).2
  have qy := (mem_erase.mp hq).2
  have pv : p ≠ v := by
    intro h
    exact pair.2 (h ▸ ((G.mem_neighborFinset ..).mp (mem_sdiff.mp py).1).symm)
  have qv : q ≠ v := by
    intro h
    exact pair.2 (h ▸ ((G.mem_neighborFinset ..).mp (mem_sdiff.mp qy).1).symm)
  have pl := full p py dp
  have ql := full q qy dq
  have small : load G p + load G q ≤ 1 := by
    apply load_pair ht hi loss dy cv pq pair sx py qy pl ql
    have h : t = u ∨ t = w := by
      have := loss t
      by_contra! hn
      simp [hn.1,hn.2] at this
      contradiction
    exact h.elim (fun h => Or.inl (h ▸ (mem_sdiff.mp th).1))
      (fun h => Or.inr (h ▸ (mem_sdiff.mp th).1))
  have z := load_zero cv.2
  have notin : y ∉ X := fun h => pair.2 ((G.mem_neighborFinset ..).mp (mem_sdiff.mp h).1)
  exact blockedHere ht hi dp dq cv.1 (bound ht hi)
    (near_of_budget ht hi li pq dp dq small (by omega))
    (near_of_budget ht hi li pv.symm cv.1 dp (by omega) (by omega)) sx pl ql sdiff_subset
    (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp
      (mem_sdiff.mp py).1).symm,notin⟩)
    (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp
      (mem_sdiff.mp qy).1).symm,notin⟩)
    (fun h => pair.2 ((G.mem_neighborFinset ..).mp h))
    (near_of_budget ht hi li pq.symm dq dp (by omega) (by omega))
    (near_of_budget ht hi li qv.symm cv.1 dq (by omega) (by omega))
    pq pv qv

#print axioms forbid
end CleanRoot
