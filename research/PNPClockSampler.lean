import PNPClockQueries
/-! An exact matching sampler when the clock is partitioned into equal blocks. -/
namespace ClockSampler
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- Seed s reads block p exactly when the offset p - s is in the chosen mask. -/
theorem hit_count (mask : Finset G) (p : G) :
    (Finset.univ.filter (fun s : G => p - s ∈ mask)).card = mask.card := by
  apply Finset.card_bij (fun s _ => p - s)
  · intro s hs
    exact (Finset.mem_filter.mp hs).2
  · intro s _ t _ h
    exact sub_right_inj.mp h
  · intro y hy
    refine ⟨p - y, ?_, by simp⟩
    simpa using hy

theorem misses (mask : Finset G) (p : G) :
    (Finset.univ.filter (fun s : G => p - s ∉ mask)).card + mask.card = Fintype.card G := by
  rw [← hit_count mask p, Nat.add_comm]
  simpa using Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset G)) (p := fun s => p - s ∈ mask)

#print axioms hit_count
#print axioms misses
end ClockSampler
