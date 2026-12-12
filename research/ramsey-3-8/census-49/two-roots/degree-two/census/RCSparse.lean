import RCRoot
namespace RamseyCensus
theorem rootSparse {t n : Nat} {g : Code} {dest : Array Code}
    (small : Code) (localDest : Array Code) (idx : Array Nat)
    (eqg : g = small)
    (links : ∀ j : Fin localDest.size,
      let k := idx[j.val]?.getD 0
      k < dest.size ∧ localDest[j] = (dest[k]?.getD #[]))
    (localProof : RootStep t n small localDest) : RootStep t n g dest := by
  subst g
  intro m hm bit legal
  obtain ⟨j,h⟩ := localProof m hm bit legal
  obtain ⟨bound,e⟩ := links j
  refine ⟨⟨idx[j.val]?.getD 0,bound⟩,?_⟩
  rw [e] at h
  simpa [bound] using h
end RamseyCensus
