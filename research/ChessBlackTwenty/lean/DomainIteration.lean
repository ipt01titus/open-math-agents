import KingSeed

/-! The irreversibility rank may be needed only on a VALID chess
domain, and only before reaching an absorbing, certified-safe seed.
This permits use of the sharper pawn-file rank in the accepted H3. -/
namespace ChessStaticThreshold
open ChessB7Rules

structure DomainRank (V K : Position → Prop) (B : Position → Nat) : Prop where
  validStep : ∀ p m, V p → Legal p m → V (play p m)
  seedStep : ∀ p m, K p → Legal p m → K (play p m)
  seedSafe : ∀ p, K p → NotLost p
  rankStep : ∀ p m, V p → ¬ K p → Legal p m → ¬ K (play p m) →
    B (play p m) ≤ B p ∧ (reset p m → B (play p m) < B p)

theorem closed_seed_segment {K A : Position → Prop}
    (safe : ∀ p, K p → NotLost p)
    (closed : ∀ p m, K p → Legal p m → K (play p m))
    (inc : ∀ p, K p → A p) (n : Nat) (p : Position) :
    K p → Segment A n p := by
  induction n generalizing p with
  | zero => exact safe p
  | succ n ih =>
    intro h
    refine ⟨safe p h,?_⟩
    have next (m : Move) (hm : Legal p m) :
        if reset p m then A (play p m) else Segment A n (play p m) := by
      have seed := closed p m h hm
      split
      · exact inc _ seed
      · exact ih _ seed
    split
    · rintro ⟨m,hm⟩
      exact ⟨m,hm,next m hm⟩
    · exact next

-- No rank comparison is required after reaching the seed.
theorem domain_segment_local {V K A C : Position → Prop} {B : Position → Nat}
    (dr : DomainRank V K B) (incl : ∀ p, K p → C p)
    {b : Nat} (inc : ∀ q, V q → ¬ K q → B q < b → A q → C q)
    (n : Nat) (p : Position) (valid : V p) (bound : B p ≤ b)
    (np : ¬ K p) : Segment A n p → Segment C n p := by
  induction n generalizing p with
  | zero => exact id
  | succ n ih =>
    intro h
    obtain ⟨safe,next⟩ := h
    have child (m : Move) (hm : Legal p m) :
        (if reset p m then A (play p m) else Segment A n (play p m)) →
        (if reset p m then C (play p m) else Segment C n (play p m)) := by
      have hv := dr.validStep p m valid hm
      by_cases endSeed : K (play p m)
      · intro _
        split
        · exact incl _ endSeed
        · exact closed_seed_segment dr.seedSafe dr.seedStep incl _ _ endSeed
      · obtain ⟨le,lt⟩ := dr.rankStep p m valid np hm endSeed
        by_cases r : reset p m <;> simp only [r,↓reduceIte]
        · exact inc _ hv endSeed (Nat.lt_of_lt_of_le (lt r) bound)
        · exact ih _ hv (Nat.le_trans le bound) endSeed
    refine ⟨safe,?_⟩
    by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte] at next ⊢
    · intro ex
      obtain ⟨m,hm,ok⟩ := next ex
      exact ⟨m,hm,child m hm ok⟩
    · exact fun m hm => child m hm (next m hm)

theorem seed_iterate {V K A : Position → Prop} {B : Position → Nat}
    (dr : DomainRank V K B) (inc : ∀ p, K p → A p) (n : Nat) (p : Position) :
    K p → iterate A n p := by
  induction n generalizing p with
  | zero => exact inc p
  | succ n ih =>
    exact closed_seed_segment dr.seedSafe dr.seedStep ih 100 p

theorem domain_stable {V K A C : Position → Prop} {B : Position → Nat}
    (dr : DomainRank V K B) (a : ∀ p, K p → A p) (c : ∀ p, K p → C p)
    (k l : Nat) (p : Position) (valid : V p) (hk : B p < k) (hl : B p < l) :
    iterate A k p ↔ iterate C l p := by
  have stable (b : Nat) : ∀ k l p, V p → B p = b → b < k → b < l →
      (iterate A k p ↔ iterate C l p) := by
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro k l p vp hp hk hl
      by_cases kp : K p
      · exact ⟨fun _ => seed_iterate dr c l p kp,fun _ => seed_iterate dr a k p kp⟩
      cases k with
      | zero => omega
      | succ k =>
        cases l with
        | zero => omega
        | succ l =>
          change Segment (iterate A k) 100 p ↔ Segment (iterate C l) 100 p
          constructor
          · apply domain_segment_local dr (seed_iterate dr c l) (b:=b) ?_ 100 p vp (by omega) kp
            intro q vq _ lt
            exact (ih _ lt k l q vq rfl (by omega) (by omega)).mp
          · apply domain_segment_local dr (seed_iterate dr a k) (b:=b) ?_ 100 p vp (by omega) kp
            intro q vq _ lt
            exact (ih _ lt k l q vq rfl (by omega) (by omega)).mpr
  exact stable _ _ _ _ valid rfl hk hl

-- A closed safe seed is part of every exact fixed point.
theorem seed_in_fixed {V K Z : Position → Prop} {B : Position → Nat}
    (dr : DomainRank V K B) (fixed : ∀ p, Z p ↔ Step Z p) (p : Position) :
    K p → Z p :=
  postfixed_subset (closed_seed_segment dr.seedSafe dr.seedStep (fun _ => id) 100)
    (fun q => (fixed q).mpr) p

-- Applies in particular to Valid, Dead and the rank of the already
-- accepted ChessFacingBudget proof, with B(initial)=117. The formal
-- adapter to that Mathlib module is separate from this Std lemma.
theorem domain_exact {V K : Position → Prop} {B : Position → Nat}
    (bounds : H3) (dr : DomainRank V K B)
    (start : V initial.pos) (k : Nat) (h : B initial.pos < k) :
    H2 ↔ iterate K k initial.pos := by
  obtain ⟨Z,fixed⟩ := fixed_exists
  have eq (n : Nat) (p : Position) : iterate Z n p ↔ Z p := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      change Step (iterate Z n) p ↔ Z p
      exact ⟨fun hp => (fixed p).mpr (segment_mono (fun q => (ih q).mp) _ _ hp),
        fun hp => segment_mono (fun q => (ih q).mpr) _ _ ((fixed p).mp hp)⟩
  exact (segment_H2 bounds Z fixed).trans ((eq k _).symm.trans
    (domain_stable dr (seed_in_fixed dr fixed) (fun _ => id) k k _ start h h))

-- Seeded lower approximations are sound even before the convergence
-- rank is reached and without H3. Use any closed non-losing seed K.
theorem seeded_certificate {K : Position → Prop}
    (safe : ∀ p, K p → NotLost p)
    (closed : ∀ p m, K p → Legal p m → K (play p m))
    (k : Nat) (root : iterate K k initial.pos) : H2 := by
  obtain ⟨Z,fixed⟩ := fixed_exists
  have inc : ∀ p, K p → Z p :=
    postfixed_subset (closed_seed_segment safe closed (fun _ => id) 100)
      (fun p => (fixed p).mpr)
  have incl (n : Nat) (p : Position) : iterate K n p → Z p := by
    induction n generalizing p with
    | zero => exact inc p
    | succ n ih =>
      exact fun hp => (fixed p).mpr (segment_mono ih 100 p hp)
  exact segment_certificate Z (incl k _ root) (fun p => (fixed p).mp)

theorem dead_closed (p : Position) (m : Move) (h : Dead p) (hm : Legal p m) :
    Dead (play p m) := by
  rintro ⟨q,path,mate⟩
  exact h ⟨q,.head ⟨m,hm,rfl⟩ path,mate⟩

theorem dead_notLost (p : Position) (h : Dead p) : NotLost p := by
  intro mate
  exact (h ⟨p,.refl _,mate⟩).elim

-- In practice one may use Dead ∪ KingSeed as a strictly larger seed.
def CombinedSeed (p : Position) : Prop := Dead p ∨ KingSeed p
theorem combined_closed (p : Position) (m : Move) (h : CombinedSeed p) (hm : Legal p m) :
    CombinedSeed (play p m) :=
  h.elim (fun d => .inl (dead_closed p m d hm)) (fun k => .inr (kingSeed_next p m k hm))
theorem combined_safe (p : Position) (h : CombinedSeed p) : NotLost p :=
  h.elim (dead_notLost p) (kingSeed_noLoss p)

#print axioms domain_segment_local
#print axioms domain_stable
#print axioms domain_exact
#print axioms seeded_certificate
#print axioms combined_closed
end ChessStaticThreshold
