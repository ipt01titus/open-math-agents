import TenEdges

/-! When there is one common neighbour, the two walk bounds are both sharp. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

theorem sharp_walks (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    {u w : W} (l : Loss G u w) (all : ∀ x ∈ Out G u w, 4 ≤ c G u x + c G w x)
    (n : 15 ≤ (Out G u w).card) :
    (Out G u w).card = 15 ∧ ∀ x ∈ Out G u w, c G u x + c G w x = 4 := by
  have one := limit30 ht hi l
  have two := limit30 ht hi (swap_loss l)
  rw [out_swap w u] at two
  have t := sum_le_sum all
  rw [sum_const,sum_add_distrib,nsmul_eq_mul] at t
  norm_num at t
  refine ⟨by omega,?_⟩
  intro x hx
  by_contra h
  have b := sum_lt_sum all ⟨x,hx,lt_of_le_of_ne (all x hx) (Ne.symm h)⟩
  rw [sum_const,sum_add_distrib,nsmul_eq_mul] at b
  norm_num at b
  omega

theorem outside_five {u w : W} (pair : Gᶜ.Adj u w) {S : Finset W}
    (hi : Gᶜ.CliqueFree 8) (sub : S ⊆ Out G u w) (st : Gᶜ.IsClique S) :
    S.card ≤ 5 := by
  by_contra! h
  have first : Gᶜ.IsNClique (S.card+1) (insert w S) := by
    apply (show Gᶜ.IsNClique S.card S from ⟨st,rfl⟩).insert
    intro x hx
    obtain ⟨_,xw,_,b⟩ := out_iff.mp (sub hx)
    exact ⟨Ne.symm xw,b⟩
  apply hi.mono (show 8 ≤ S.card+1+1 by omega) _ (first.insert (a:=u) ?_)
  intro x hx
  rcases mem_insert.mp hx with rfl | m
  · exact pair
  obtain ⟨xu,_,a,_⟩ := out_iff.mp (sub m)
  exact ⟨Ne.symm xu,a⟩

theorem shared_stop (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    {u w : W} (l : Loss G u w) (pair : Gᶜ.Adj u w)
    (all : ∀ x ∈ Out G u w, 4 ≤ c G u x + c G w x)
    (one : (N G u ∩ N G w).card = 1) (size : (Out G u w).card = 15) : False := by
  let C := Out G u w
  obtain ⟨z,eq⟩ := card_eq_one.mp one
  have ⟨uz,wz⟩ := mem_inter.mp (show z ∈ N G u ∩ N G w from eq.symm ▸ mem_singleton_self _)
  have zu := ((G.mem_neighborFinset ..).mp uz).symm
  have zw := ((G.mem_neighborFinset ..).mp wz).symm
  have dz : G.degree z = 7 := by simpa [zu.ne,zw.ne] using l z
  let A := N G z ∩ C
  have sub : A ⊆ C := inter_subset_right
  have adj (x : W) (hx : x ∈ A) := (G.mem_neighborFinset ..).mp (mem_inter.mp hx).1
  have sz : A.card = 5 := by
    have e : N G z = insert u (insert w A) := by
      ext x
      constructor
      · intro hx
        have zx := (G.mem_neighborFinset ..).mp hx
        by_cases xu : x = u
        · exact mem_insert.mpr (.inl xu)
        by_cases xw : x = w
        · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl xw)))
        exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_inter.mpr ⟨hx,out_iff.mpr
          ⟨xu,xw,stable ht z ((G.mem_neighborFinset ..).mpr zu) hx,
            stable ht z ((G.mem_neighborFinset ..).mpr zw) hx⟩⟩))))
      · intro h
        rcases mem_insert.mp h with rfl|b
        · exact (G.mem_neighborFinset ..).mpr zu
        rcases mem_insert.mp b with rfl|m
        · exact (G.mem_neighborFinset ..).mpr zw
        exact (mem_inter.mp m).1
    have nu : u ∉ A := fun h => (out_iff.mp (sub h)).1 rfl
    have nw : w ∉ A := fun h => (out_iff.mp (sub h)).2.1 rfl
    change (N G z).card = 7 at dz
    rw [e,card_insert_of_notMem (by simp [pair.ne,nu]),card_insert_of_notMem nw] at dz
    omega
  have ex (x : W) (hx : x ∈ C) : inside G C x = 3 + (if x ∈ A then 1 else 0) := by
    obtain ⟨_,_,ux,wx⟩ := out_iff.mp hx
    have h := (sharp_walks ht hi l all size.ge).2 x hx
    have d := (clean_out l hx).1
    have e : N G x ∩ C = N G x \ ((N G u ∩ N G x) ∪ (N G w ∩ N G x)) := by
      ext t
      simp only [mem_sdiff,mem_union,mem_inter]
      constructor
      · rintro ⟨p,m⟩
        obtain ⟨_,_,a,b⟩ := out_iff.mp m
        exact ⟨p,fun h => h.elim (fun q => a ((G.mem_neighborFinset ..).mp q.1))
          (fun q => b ((G.mem_neighborFinset ..).mp q.1))⟩
      · rintro ⟨p,m⟩
        have xt := ((G.mem_neighborFinset ..).mp p).symm
        exact ⟨p,out_iff.mpr ⟨fun q => ux (q ▸ xt),fun q => wx (q ▸ xt),
          fun a => m (.inl ⟨(G.mem_neighborFinset ..).mpr a,p⟩),
          fun b => m (.inr ⟨(G.mem_neighborFinset ..).mpr b,p⟩)⟩⟩
    have both : (N G u ∩ N G x) ∩ (N G w ∩ N G x) = {z} ∩ N G x := by
      rw [← eq]
      ext
      simp only [mem_inter]
      tauto
    have t := card_union_add_card_inter (N G u ∩ N G x) (N G w ∩ N G x)
    rw [both] at t
    have exact_size : ({z} ∩ N G x : Finset W).card = (if x ∈ A then 1 else 0) := by
      by_cases a : G.Adj z x
      · simp [A,hx,N,a,a.symm]
      · simp [A,hx,N,a,show ¬ G.Adj x z from fun b => a b.symm]
    unfold inside
    rw [e,card_sdiff_of_subset (union_subset inter_subset_right inter_subset_right),
      show (N G x).card = G.degree x from rfl,d]
    unfold c at h
    omega
  have st : Gᶜ.IsClique A := fun _ h _ k n =>
    ⟨n,stable ht z (mem_inter.mp h).1 (mem_inter.mp k).1⟩
  have v := remove_stable sub st
  have m : ∑ x ∈ A, inside G C x = 20 := by
    rw [sum_congr rfl fun x h => show inside G C x = 4 by rw [ex x (sub h),if_pos h],
      sum_const,sz]
    decide
  have big : vol G C = 50 := by
    have e : C.filter (fun x => x ∈ A) = A := by
      ext x; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
    unfold vol
    rw [sum_congr rfl ex,sum_add_distrib,sum_const,show C.card = 15 from size,
      ← sum_filter,e,sum_const,sz]
    decide
  rw [big,m] at v
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < A.card by omega)
  apply matching ht (S:=C \ A) (l:=a) (by rw [card_sdiff_of_subset sub,sz,show C.card = 15 from size]) (by omega) (fun h => (mem_sdiff.mp h).2 ma)
  intro T k s
  exact outside_five pair hi (k.trans (insert_subset_iff.mpr ⟨sub ma,sdiff_subset⟩)) s

#print axioms shared_stop
end CleanRoot
