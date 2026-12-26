import Weight

/-! Iteration of Boolean outer fixpoint: upper and lower approximations
coincide at a position after at most its board weight plus one rounds.
The complete quiet segment, not a single ply, is one round. -/
namespace ChessStaticThreshold
open ChessB7Rules

def iterate (seed : Position → Prop) : Nat → Position → Prop
  | 0 => seed
  | k+1 => Step (iterate seed k)

theorem iterate_mono {A C : Position → Prop} (inc : ∀ p, A p → C p)
    (k : Nat) (p : Position) : iterate A k p → iterate C k p := by
  induction k generalizing p with
  | zero => exact inc p
  | succ k ih => exact segment_mono ih 100 p

def lower : Nat → Position → Prop := iterate (fun _ => False)
def upper : Nat → Position → Prop := iterate (fun _ => True)

theorem lower_mono (k : Nat) (p : Position) : lower k p → lower (k+1) p := by
  induction k generalizing p with
  | zero => exact False.elim
  | succ k ih => exact segment_mono ih 100 p
theorem upper_anti (k : Nat) (p : Position) : upper (k+1) p → upper k p := by
  induction k generalizing p with
  | zero => exact fun _ => trivial
  | succ k ih => exact segment_mono ih 100 p
theorem enclosure (Z : Position → Prop) (fixed : ∀ p, Z p ↔ Step Z p)
    (k : Nat) (p : Position) : (lower k p → Z p) ∧ (Z p → upper k p) := by
  induction k generalizing p with
  | zero => exact ⟨False.elim,fun _ => trivial⟩
  | succ k ih =>
    exact ⟨fun h => (fixed p).mpr (segment_mono (fun q => (ih q).1) 100 p h),
      fun h => segment_mono (fun q => (ih q).2) 100 p ((fixed p).mp h)⟩

-- There is no dependency on the initial seed after sufficiently many
-- rounds for this material stratum. Exact and valid for raw positions.
theorem iterate_stable {B : Board → Nat} (rank : Ranked B)
    (A C : Position → Prop) (k l : Nat) (p : Position)
    (hk : B p.board < k) (hl : B p.board < l) :
    iterate A k p ↔ iterate C l p := by
  have stable (b : Nat) : ∀ k l p, B p.board = b → b < k → b < l →
      (iterate A k p ↔ iterate C l p) := by
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro k l p hp hk hl
      cases k with
      | zero => omega
      | succ k =>
        cases l with
        | zero => omega
        | succ l =>
          change Step (iterate A k) p ↔ Step (iterate C l) p
          apply step_local rank
          intro q hq
          exact ih _ (by omega) k l q rfl (by omega) (by omega)
  exact stable _ _ _ _ rfl hk hl

-- Arbitrary seeds, not merely lower/upper, give the same answer after
-- 129 rounds from the initial board; the earlier factor 101 disappears
-- from the outer iteration. This is not a computational feasibility claim.
theorem init_stable (A C : Position → Prop) (k l : Nat) (hk : 129 ≤ k) (hl : 129 ≤ l) :
    iterate A k initial.pos ↔ iterate C l initial.pos :=
  iterate_stable weight_ranked A C k l _ (by rw [weight_initial]; omega)
    (by rw [weight_initial]; omega)

theorem exact129 (bounds : H3) : H2 ↔ lower 129 initial.pos := by
  obtain ⟨Z,h⟩ := fixed_exists
  have e := enclosure Z h 129 initial.pos
  exact (segment_H2 bounds Z h).trans ⟨fun z => (init_stable _ _ _ _ (by decide)
    (by decide)).mpr (e.2 z),e.1⟩

theorem exact129_upper (bounds : H3) : H2 ↔ upper 129 initial.pos :=
  (exact129 bounds).trans (init_stable _ _ _ _ (by decide) (by decide))

-- Early stopping is sound on either side at EVERY iteration.
theorem lower_certificate (k : Nat) (proofOfSafety : lower k initial.pos) : H2 := by
  obtain ⟨Z,h⟩ := fixed_exists
  have root := (enclosure Z h k _).1 proofOfSafety
  exact segment_certificate Z root (fun p => (h p).mp)
theorem upper_refutation (bounds : H3) (k : Nat) (proofOfFailure : ¬ upper k initial.pos) : ¬ H2 := by
  obtain ⟨Z,h⟩ := fixed_exists
  exact fun ok => proofOfFailure ((enclosure Z h k _).2 ((segment_H2 bounds Z h).mp ok))

#print axioms iterate_stable
#print axioms init_stable
#print axioms exact129
#print axioms lower_certificate
#print axioms upper_refutation
end ChessStaticThreshold
