import WalkBound

/-! A triangle-free graph with no independent six cannot contain ten vertices
spanning just five edges if an eleventh vertex is available. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

def vol (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) := ∑ x ∈ S, inside G S x

theorem decompose (S A : Finset W) (sub : A ⊆ S) (x : W) :
    inside G (S \ A) x + inside G A x = inside G S x := by
  have eq : N G x ∩ (S \ A) = (N G x ∩ S) \ (N G x ∩ A) := by
    ext z
    simp only [mem_sdiff,mem_inter]
    tauto
  unfold inside
  rw [eq,card_sdiff_add_card_eq_card (inter_subset_inter (Subset.refl _) sub)]

theorem remove_stable {S A : Finset W} (sub : A ⊆ S) (st : Gᶜ.IsClique A) :
    vol G (S \ A) + 2 * ∑ x ∈ A, inside G S x = vol G S := by
  have out (x : W) (hx : x ∈ A) : inside G A x = 0 := by
    apply card_eq_zero.mpr
    apply disjoint_iff_inter_eq_empty.mp
    apply Finset.disjoint_left.mpr
    intro y hy my
    have e := (G.mem_neighborFinset ..).mp hy
    exact (st hx my e.ne).2 e
  have h : (∑ x ∈ S \ A, inside G A x) = ∑ x ∈ A, inside G S x := by
    rw [flip]
    apply sum_congr rfl
    intro x hx
    simpa [out x hx] using decompose (G:=G) S A sub x
  have k := sum_congr (s₁:=S \ A) (s₂:=S \ A) rfl
    (fun x _ => decompose (G:=G) S A sub x)
  rw [sum_add_distrib,h] at k
  have t := sum_sdiff sub (f:=fun x => inside G S x)
  unfold vol
  rw [← t,← k, two_mul,add_assoc]

theorem remove_one {S : Finset W} {x : W} (hx : x ∈ S) :
    vol G (S.erase x) + 2 * inside G S x = vol G S := by
  simpa [sdiff_singleton_eq_erase] using remove_stable (G:=G) (singleton_subset_iff.mpr hx) (by simp)

theorem sparse_count (S : Finset W) :
    ∃ T ⊆ S, Gᶜ.IsClique T ∧ 2 * S.card ≤ 2 * T.card + vol G S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : Gᶜ.IsClique S
    · exact ⟨S,Subset.refl _,h,by omega⟩
    have e : ∃ x ∈ S, 0 < inside G S x := by
      by_contra! no
      apply h
      intro x hx y hy ne
      refine ⟨ne,fun xy => ?_⟩
      have z : 0 < inside G S x := card_pos.mpr
        ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr xy,hy⟩⟩
      exact (no x hx).not_gt z
    obtain ⟨x,hx,p⟩ := e
    obtain ⟨T,sub,st,b⟩ := ih (S.erase x) (erase_ssubset hx)
    have d := remove_one (G:=G) hx
    have q := card_erase_add_one hx
    exact ⟨T,sub.trans (erase_subset ..),st,by omega⟩

theorem matching (ht : G.CliqueFree 3) {S : Finset W} {l : W}
    (size : S.card = 10) (tiny : vol G S ≤ 10) (outside : l ∉ S)
    (cap : ∀ T ⊆ insert l S, Gᶜ.IsClique T → T.card ≤ 5) : False := by
  have lb (U : Finset W) (sub : U ⊆ S) : 2*U.card ≤ 10 + vol G U := by
    obtain ⟨T,h,s,b⟩ := sparse_count (G:=G) U
    have := cap T ((h.trans sub).trans (subset_insert ..)) s
    omega
  have small (x : W) (hx : x ∈ S) : inside G S x ≤ 1 := by
    have := lb (S.erase x) (erase_subset ..)
    have := card_erase_add_one hx
    have := remove_one (G:=G) hx
    omega
  have eq (x : W) (hx : x ∈ S) : inside G S x = 1 := by
    by_contra ne
    have z := sum_lt_sum small ⟨x,hx,lt_of_le_of_ne (small x hx) ne⟩
    rw [sum_const,size] at z
    norm_num at z
    have h := lb S (Subset.refl _)
    unfold vol at h
    omega
  let A := N G l ∩ S
  have sub : A ⊆ S := inter_subset_right
  have st : Gᶜ.IsClique A := fun _ h _ k n =>
    ⟨n,stable ht l (mem_inter.mp h).1 (mem_inter.mp k).1⟩
  have z := remove_stable sub st
  have cnt : ∑ x ∈ A, inside G S x = A.card := by
    rw [sum_congr rfl (fun x hx => eq x (sub hx))]
    simp
  rw [cnt] at z
  obtain ⟨T,h,s,b⟩ := sparse_count (G:=G) (S \ A)
  have incl : T ⊆ S := h.trans sdiff_subset
  have miss : l ∉ T := fun m => outside (incl m)
  have cl : Gᶜ.IsNClique (T.card+1) (insert l T) := by
    apply (show Gᶜ.IsNClique T.card T from ⟨s,rfl⟩).insert
    intro x hx
    exact ⟨fun e => miss (e.symm ▸ hx), fun adj => (mem_sdiff.mp (h hx)).2
      (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr adj,incl hx⟩)⟩
  have low := cap (insert l T) (insert_subset_insert l incl) cl.1
  rw [card_insert_of_notMem miss] at low
  rw [card_sdiff_of_subset sub] at b
  omega

#print axioms matching
end CleanRoot
