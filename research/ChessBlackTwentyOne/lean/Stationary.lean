import Segments

/-! A single position-only policy suffices simultaneously for every safe
clock. The dual also gives a single White policy for every losing clock.
Verification of a proposed Black policy is then a universal reachability
problem rather than alternating move selection. -/
namespace ChessStaticThreshold
open ChessB7Rules

abbrev BoardPolicy := Position → Move

def PolicySafeN (s : BoardPolicy) : Nat → Position → Nat → Prop
  | 0, _, _ => True
  | n+1, p, c => NotLost p ∧ (c < 100 →
      if p.turn = .black then (∃ m, Legal p m) →
        Legal p (s p) ∧ PolicySafeN s n (play p (s p)) (afterClock p c (s p))
      else ∀ m, Legal p m → PolicySafeN s n (play p m) (afterClock p c m))

def PolicySafe (s : BoardPolicy) (p : Position) (c : Nat) : Prop :=
  ∀ n, PolicySafeN s n p c

theorem policy_safe_sound (s : BoardPolicy) (n : Nat) (p : Position) (c : Nat) :
    PolicySafeN s n p c → SafeN n p c := by
  induction n generalizing p c with
  | zero => intro _; trivial
  | succ n ih =>
    rintro ⟨nm,hs⟩
    refine ⟨nm,fun small => ?_⟩
    have step := hs small
    by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte] at step ⊢
    · intro has
      obtain ⟨legal,h⟩ := step has
      exact ⟨s p,legal,ih _ _ h⟩
    · exact fun m hm => ih _ _ (step m hm)

def BlackRule (T : Position → Nat) (s : BoardPolicy) : Prop :=
  ∀ p, T p < 100 → p.turn = .black → (∃ m, Legal p m) →
    Legal p (s p) ∧ required T p (s p) ≤ T p

-- Choosing at the least safe clock gives one move that works for
-- every larger safe clock by monotonicity of the clock transition.
theorem black_rule_exists (T : Position → Nat) (sp : ExactSpec T) :
    ∃ s : BoardPolicy, BlackRule T s := by
  classical
  have pick (p : Position) : ∃ m : Move, T p < 100 → p.turn = .black →
      (∃ r, Legal p r) → Legal p m ∧ required T p m ≤ T p := by
    by_cases h : T p < 100 ∧ p.turn = .black ∧ ∃ r, Legal p r
    · obtain ⟨small,turn,has⟩ := h
      have step := ((sp.2 p (T p) (by omega)).mp (Nat.le_refl _)).2 small
      rw [if_pos turn] at step
      obtain ⟨m,hm,ok⟩ := step has
      exact ⟨m,fun _ _ _ => ⟨hm,(required_iff T p m small).mpr ok⟩⟩
    · exact ⟨⟨(0,0),(0,0),none⟩,fun a b c => (h ⟨a,b,c⟩).elim⟩
  exact ⟨fun p => Classical.choose (pick p),fun p => Classical.choose_spec (pick p)⟩

theorem black_rule_safe (T : Position → Nat) (sp : ExactSpec T)
    (s : BoardPolicy) (rule : BlackRule T s) (n : Nat) :
    ∀ p c, T p ≤ c → c ≤ 100 → PolicySafeN s n p c := by
  induction n with
  | zero => intro p c _ _; trivial
  | succ n ih =>
    intro p c mem cap
    obtain ⟨nm,step⟩ := (sp.2 p c cap).mp mem
    refine ⟨nm,fun small => ?_⟩
    have bound (m : Move) : afterClock p c m ≤ 100 := by
      simp only [afterClock,Game.next]; split <;> omega
    by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte] at step ⊢
    · intro has
      obtain ⟨hm,req⟩ := rule p (by omega) turn has
      exact ⟨hm,ih _ _ ((required_iff T p (s p) small).mp (by omega)) (bound _)⟩
    · exact fun m hm => ih _ _ (step small m hm) (bound m)

theorem universal_black_policy : ∃ s : BoardPolicy,
    ∀ p c, c ≤ 100 → (PolicySafe s p c ↔ Safe p c) := by
  obtain ⟨T,sp,char⟩ := exact_spec_exists
  obtain ⟨s,rule⟩ := black_rule_exists T sp
  exact ⟨s,fun p c cap => ⟨fun ok n => policy_safe_sound s n p c (ok n),
    fun ok n => black_rule_safe T sp s rule n p c ((char p c cap).mpr ok) cap⟩⟩

theorem stationary_H2 (bounds : H3) : H2 ↔ ∃ s : BoardPolicy, PolicySafe s initial.pos 0 := by
  constructor
  · intro h
    obtain ⟨s,all⟩ := universal_black_policy
    exact ⟨s,(all _ _ (by decide)).mpr (safe_of_guarantee (guarantee_of_H2 bounds h))⟩
  · rintro ⟨s,ok⟩
    have safe : Safe initial.pos 0 := fun n => policy_safe_sound s n _ _ (ok n)
    obtain ⟨T,lab,mem⟩ := (all_depths_iff initial.pos 0 (by decide)).mp safe
    exact sufficient T lab (Nat.eq_zero_of_le_zero mem)

-- White's choice can likewise be made at the greatest losing clock.
-- This is a strategy for the history-free game with the 100-ply rule,
-- not a statement that every arbitrary history can ignore repetitions.
def WhiteRule (T : Position → Nat) (w : BoardPolicy) : Prop :=
  ∀ p, NotLost p → 0 < T p → p.turn ≠ .black →
    Legal p (w p) ∧ T p ≤ required T p (w p)

theorem white_rule_exists (T : Position → Nat) (sp : ExactSpec T) :
    ∃ w : BoardPolicy, WhiteRule T w := by
  classical
  have pick (p : Position) : ∃ m : Move, NotLost p → 0 < T p →
      p.turn ≠ .black → Legal p m ∧ T p ≤ required T p m := by
    by_cases h : NotLost p ∧ 0 < T p ∧ p.turn ≠ .black
    · obtain ⟨nm,pos,turn⟩ := h
      have cap : T p ≤ 100 := (sp.2 p 100 (by decide)).mpr ⟨nm,by omega⟩
      let c := T p - 1
      have less : c < T p := by dsimp [c]; omega
      have small : c < 100 := by omega
      have ex : ∃ m, Legal p m ∧ T p ≤ required T p m := by
        apply Classical.byContradiction
        intro absent
        have hall (m : Move) (hm : Legal p m) : required T p m ≤ c := by
          have hlt : required T p m < T p := by
            apply Classical.byContradiction
            intro no
            exact absent ⟨m,hm,by omega⟩
          dsimp [c]; omega
        have safe := (sp.2 p c (by omega)).mpr ⟨nm,fun _ => by
          rw [if_neg turn]
          exact fun m hm => (required_iff T p m small).mp (hall m hm)⟩
        omega
      obtain ⟨m,hm,ok⟩ := ex
      exact ⟨m,fun _ _ _ => ⟨hm,ok⟩⟩
    · exact ⟨⟨(0,0),(0,0),none⟩,fun a b c => (h ⟨a,b,c⟩).elim⟩
  exact ⟨fun p => Classical.choose (pick p),fun p => Classical.choose_spec (pick p)⟩

inductive PolicyMate (w : BoardPolicy) : Position → Nat → Prop
  | mate (p c) : ¬ NotLost p → PolicyMate w p c
  | white (p c) : c < 100 → p.turn ≠ .black → Legal p (w p) →
      PolicyMate w (play p (w p)) (afterClock p c (w p)) → PolicyMate w p c
  | black (p c) : c < 100 → p.turn = .black → (∃ m, Legal p m) →
      (∀ m, Legal p m → PolicyMate w (play p m) (afterClock p c m)) →
      PolicyMate w p c

theorem policy_mate_sound (w : BoardPolicy) {p : Position} {c : Nat}
    (h : PolicyMate w p c) : ¬ Safe p c := by
  induction h with
  | mate p c nm =>
    exact fun safe => nm ((safe_iff p c).mp safe).1
  | white p c small turn hm _ ih =>
    intro safe
    have step := ((safe_iff p c).mp safe).2 small
    rw [if_neg turn] at step
    exact ih (step _ hm)
  | black p c small turn has _ ih =>
    intro safe
    have step := ((safe_iff p c).mp safe).2 small
    rw [if_pos turn] at step
    obtain ⟨m,hm,ok⟩ := step has
    exact ih m hm ok

theorem white_rule_mate (T : Position → Nat) (sp : ExactSpec T)
    (w : BoardPolicy) (rule : WhiteRule T w) :
    ∀ p c, c ≤ 100 → c < T p → PolicyMate w p c := by
  classical
  obtain ⟨R,down⟩ := ranked_edges
  have go (r : Nat) : ∀ p c, R p c = r → c ≤ 100 → c < T p → PolicyMate w p c := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro p c eq cap lose
      by_cases nm : NotLost p
      · have maxT : T p ≤ 100 := (sp.2 p 100 (by decide)).mpr ⟨nm,by omega⟩
        have small : c < 100 := by omega
        have child (m : Move) (hm : Legal p m) (h : afterClock p c m < T (play p m)) :
            PolicyMate w (play p m) (afterClock p c m) := by
          have d := down p c m small hm
          rw [eq] at d
          apply ih _ d _ _ rfl _ h
          simp only [afterClock,Game.next]; split <;> omega
        by_cases turn : p.turn = .black
        · have has : ∃ m, Legal p m := by
            apply Classical.byContradiction
            intro no
            have safe := (sp.2 p c cap).mpr ⟨nm,fun _ => by
              rw [if_pos turn]; exact fun h => (no h).elim⟩
            omega
          apply PolicyMate.black p c small turn has
          intro m hm
          apply child m hm
          apply Classical.byContradiction
          intro no
          have safe := (sp.2 p c cap).mpr ⟨nm,fun _ => by
            rw [if_pos turn]; exact fun _ => ⟨m,hm,by omega⟩⟩
          omega
        · obtain ⟨hm,req⟩ := rule p nm (by omega) turn
          apply PolicyMate.white p c small turn hm
          apply child (w p) hm
          apply Classical.byContradiction
          intro no
          have le := (required_iff T p (w p) small).mpr (by omega)
          omega
      · exact PolicyMate.mate p c nm
  exact fun p c cap lose => go _ p c rfl cap lose

theorem universal_white_policy : ∃ w : BoardPolicy,
    ∀ p c, c ≤ 100 → (PolicyMate w p c ↔ ¬ Safe p c) := by
  classical
  obtain ⟨T,sp,char⟩ := exact_spec_exists
  obtain ⟨w,rule⟩ := white_rule_exists T sp
  exact ⟨w,fun p c cap => ⟨policy_mate_sound w,fun no => white_rule_mate T sp w rule p c cap
    (by have h : ¬ T p ≤ c := fun le => no ((char p c cap).mp le); omega)⟩⟩

theorem stationary_refutation (bounds : H3) :
    ¬ H2 ↔ ∃ w : BoardPolicy, PolicyMate w initial.pos 0 := by
  classical
  constructor
  · intro no
    obtain ⟨w,all⟩ := universal_white_policy
    have loses : ¬ Safe initial.pos 0 := by
      intro safe
      obtain ⟨T,lab,mem⟩ := (all_depths_iff initial.pos 0 (by decide)).mp safe
      exact no (sufficient T lab (Nat.eq_zero_of_le_zero mem))
    exact ⟨w,(all _ _ (by decide)).mpr loses⟩
  · rintro ⟨w,mate⟩ h
    exact policy_mate_sound w mate (safe_of_guarantee (guarantee_of_H2 bounds h))

#print axioms universal_black_policy
#print axioms stationary_H2
#print axioms universal_white_policy
#print axioms stationary_refutation
end ChessStaticThreshold
