import PNPScanStreamFingerprint

/-! A predetermined family of evaluations isolates each individual word in any
sufficiently small set, without knowing any of the words. -/
namespace ScanSparseIsolation
open ScanStreamFingerprint Finset
variable {K : Type} [Field K]

theorem isolate_selected (n : ℕ) (S : Finset (List Bool)) (a : List Bool) (ha : a ∈ S)
    (len : ∀ b ∈ S, b.length = n) (domain : Finset K)
    (room : (S.card - 1) * (n - 1) < domain.card) :
    ∃ z ∈ domain, ∀ b ∈ S, (poly K b).eval z = (poly K a).eval z → b = a := by
  classical
  let bad (b : List Bool) := domain.filter (fun z => (poly K b).eval z = (poly K a).eval z)
  have size : ((S.erase a).biUnion bad).card < domain.card := by
    calc
      _ ≤ ∑ b ∈ S.erase a, (bad b).card := card_biUnion_le
      _ ≤ ∑ _ ∈ S.erase a, (n - 1) := by
        apply sum_le_sum
        intro b hb
        have hlen := len b (mem_of_mem_erase hb)
        simpa [bad, hlen] using collisions b a (hlen.trans (len a ha).symm) (ne_of_mem_erase hb) domain
      _ = (S.card - 1) * (n - 1) := by simp [card_erase_of_mem ha]
      _ < _ := room
  obtain ⟨z,hz,ok⟩ := exists_mem_notMem_of_card_lt_card size
  refine ⟨z,hz,?_⟩
  intro b hb eq
  by_contra diff
  exact ok (mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨diff,hb⟩,mem_filter.mpr ⟨hz,eq⟩⟩)

#print axioms isolate_selected
end ScanSparseIsolation
