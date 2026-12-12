import Groups

/-! Transport a feasible contact along a permutation of the seven positions. -/
namespace TwoContacts.Kernel
open Finset RamseyCensus

def relabel (e : Equiv.Perm L) (A : Finset L) : Finset L :=
  univ.filter (fun i => e i ∈ A)

theorem relabel_feasible {g : Code} {T : Rows} {U : Finset X} {A : Finset L}
    (h : Feasible g T U A) (e : Equiv.Perm L) :
    Feasible g (T ∘ e) U (relabel e A) := by
  have move (J : Finset L) (S : Finset X)
      (av : Avoids (cut (T ∘ e) U (relabel e A)) J S) :
      Avoids (cut T U A) (J.map e.toEmbedding) S := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
    simpa [cut,relabel] using av i hi
  refine ⟨h.1,?_,?_⟩
  · intro J S st av
    simpa only [card_map] using h.2.1 _ _ st (move J S av)
  · intro J S st av extra
    rw [← card_map (s:=J) (f:=e.toEmbedding)]
    apply h.2.2 _ _ st (move J S av)
    rcases extra with part | ⟨dis,sep⟩
    · left
      intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
      exact (mem_filter.mp (part hi)).2
    · right
      refine ⟨Finset.disjoint_left.mpr ?_,sep⟩
      intro w hw ha
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
      exact Finset.disjoint_left.mp dis hi (mem_filter.mpr ⟨mem_univ _,ha⟩)

end TwoContacts.Kernel
