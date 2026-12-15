import Lost

/-! Count two-step walks from roots missing the two exceptional vertices.
Each unit of deficit can receive at most 30 of them. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

def inside (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) (x : W) :=
  (N G x ∩ S).card

theorem flip (A B : Finset W) : (∑ x ∈ A, inside G B x) = ∑ y ∈ B, inside G A y := by
  have eq (S : Finset W) (x : W) : inside G S x = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
    have e : N G x ∩ S = S.filter (G.Adj x) := by ext; simp [N,and_comm]
    unfold inside
    rw [e]
    simp
  simp only [eq]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm]

theorem hit (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) {x u : W}
    (dx : G.degree x = 7) (_ne : x ≠ u) (miss : ¬G.Adj x u) : 1 ≤ c G u x := by
  have ns : Gᶜ.IsNClique 7 (N G x) := by
    refine ⟨?_,(G.card_neighborFinset_eq_degree x).trans dx⟩
    rw [show N G x = G.neighborFinset x from rfl,coe_neighborFinset,isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree ht x
  by_contra! h
  apply hi _ (ns.insert (a:=u) ?_)
  intro z hz
  have e := (G.mem_neighborFinset ..).mp hz
  refine ⟨fun eq => miss (eq.symm ▸ e),fun adj => ?_⟩
  have p : 0 < c G u x := card_pos.mpr
    ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr adj,hz⟩⟩
  omega

def Out (G : SimpleGraph W) [DecidableRel G.Adj] (u w : W) :=
  univ \ (insert u (insert w (N G u ∪ N G w)))

theorem out_iff {u w x : W} : x ∈ Out G u w ↔
    x ≠ u ∧ x ≠ w ∧ ¬G.Adj u x ∧ ¬G.Adj w x := by
  simp [Out,N]

theorem out_swap (u w : W) : Out G u w = Out G w u := by
  unfold Out
  rw [union_comm,insert_comm]

theorem swap_loss {u w : W} (l : Loss G u w) : Loss G w u := by
  intro z
  have := l z
  omega

theorem clean_out {u w v : W} (l : Loss G u w) (h : v ∈ Out G u w) : clean G v := by
  obtain ⟨nu,nw,mu,mw⟩ := out_iff.mp h
  refine ⟨by simpa [nu,nw] using l v,?_⟩
  intro a ha
  have e := ((G.mem_neighborFinset ..).mp ha).symm
  have au : a ≠ u := fun h => mu (h ▸ e)
  have aw : a ≠ w := fun h => mw (h ▸ e)
  simpa [au,aw] using l a

theorem limit30 (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    {u w : W} (l : Loss G u w) :
    (∑ x ∈ Out G u w, c G u x) ≤ 30 := by
  let C := Out G u w
  have du := l u
  have eq : (∑ x ∈ Out G u w, c G u x) = ∑ y ∈ N G u, inside G C y := by
    rw [flip]
    exact sum_congr rfl fun x _ => symmC u x
  rw [eq]
  have away (x : W) (h : x ∈ C) := out_iff.mp h
  have space (b : W) (hb : b ∈ N G u) : inside G C b ≤ 6 := by
    have ub := (G.mem_neighborFinset ..).mp hb
    have sub : insert u (N G b ∩ C) ⊆ N G b :=
      insert_subset_iff.mpr ⟨(G.mem_neighborFinset ..).mpr ub.symm,inter_subset_left⟩
    have h := card_le_card sub
    rw [card_insert_of_notMem (fun a => (away _ (mem_inter.mp a).2).1 rfl),
      show (N G b).card = G.degree b from rfl] at h
    have := deg7 ht hi b
    unfold inside
    omega
  by_cases same : u = w
  · have s := sum_le_sum space
    rw [sum_const,show (N G u).card = G.degree u from rfl] at s
    simp [same] at du
    norm_num at s
    subst w
    omega
  have size : (N G u).card = 6 := by
    change G.degree u = 6
    simp [same] at du
    omega
  by_cases e : G.Adj u w
  · have we := (G.mem_neighborFinset ..).mpr e
    have zero : inside G C w = 0 := by
      apply card_eq_zero.mpr
      exact disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr fun x h hx =>
        (away x hx).2.2.2 ((G.mem_neighborFinset ..).mp h))
    have s := sum_le_sum (s:=(N G u).erase w) (fun b hb => space b (mem_erase.mp hb).2)
    rw [← sum_erase_add _ _ we,zero,add_zero]
    rw [sum_const,card_erase_of_mem we,size] at s
    norm_num at s
    exact s
  have five (b : W) (hb : b ∈ N G u) : inside G C b ≤ 5 := by
    have ub := (G.mem_neighborFinset ..).mp hb
    have bw : b ≠ w := fun h => e (h ▸ ub)
    have db : G.degree b = 7 := by simpa [ub.ne.symm,bw] using l b
    have spare : ∃ t ∈ N G b, t ≠ u ∧ t ∉ C := by
      by_cases bw' : G.Adj b w
      · exact ⟨w,(G.mem_neighborFinset ..).mpr bw',Ne.symm same,fun h => (away w h).2.1 rfl⟩
      obtain ⟨t,tm⟩ := card_pos.mp (hit ht hi db bw bw')
      obtain ⟨wt,bt⟩ := mem_inter.mp tm
      have a := (G.mem_neighborFinset ..).mp wt
      exact ⟨t,bt,fun h => e (h ▸ a.symm),fun h => (away _ h).2.2.2 a⟩
    obtain ⟨t,tm,ne,nc⟩ := spare
    have sub : insert t (insert u (N G b ∩ C)) ⊆ N G b :=
      insert_subset_iff.mpr ⟨tm,insert_subset_iff.mpr ⟨(G.mem_neighborFinset ..).mpr ub.symm,
        inter_subset_left⟩⟩
    have h := card_le_card sub
    rw [card_insert_of_notMem (by simp [ne,nc]),
      card_insert_of_notMem (fun a => (away _ (mem_inter.mp a).2).1 rfl),
      show (N G b).card = G.degree b from rfl,db] at h
    unfold inside
    omega
  have s := sum_le_sum five
  rw [sum_const,size] at s
  norm_num at s
  exact s

#print axioms limit30
end CleanRoot
