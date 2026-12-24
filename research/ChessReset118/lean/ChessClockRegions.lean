import ChessClockAttack

/-! A clock-dependent safety region is precisely the complement of the inductive
mating attack. The invariant and its chosen moves use no earlier-position list. -/
namespace ChessClockRegions
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack

def Closed (c : Color) (S : Position → Nat → Prop) : Prop :=
  ∀ p k, S p k → (p.turn = c → ¬ Checkmate p) ∧
    (k < 150 → (∃ m, Legal p m) →
      if p.turn = c then
        100 ≤ k ∨ ∃ m, Legal p m ∧ (100 ≤ nextClock p m k ∨ S (play p m) (nextClock p m k))
      else ∀ m, Legal p m → S (play p m) (nextClock p m k))

def Region (c : Color) (p : Position) (k : Nat) : Prop :=
  ∃ S : Position → Nat → Prop, S p k ∧ Closed c S

theorem excludes {c : Color} {S : Position → Nat → Prop} (closed : Closed c S)
    {p : Position} {k : Nat} (attack : Attack c p k) : ¬ S p k := by
  induction attack with
  | mate turn mat => exact fun member => (closed _ _ member).1 turn mat
  | own m turn under hm _ ih =>
    intro member
    have cont := (closed _ _ member).2 under ⟨m,hm⟩
    rw [if_neg turn] at cont
    exact ih (cont m hm)
  | reply turn has under early _ ih =>
    intro member
    have cont := (closed _ _ member).2 (by omega) has
    rw [if_pos turn] at cont
    rcases cont with now | ⟨m,hm,next|inside⟩
    · omega
    · exact (Nat.not_le.mpr (early m hm)) next
    · exact ih m hm inside

theorem complement_closed (c : Color) : Closed c (fun p k => ¬ Attack c p k) := by
  classical
  intro p k safe
  refine ⟨fun turn mat => safe (.mate turn mat),?_⟩
  intro under moves
  by_cases turn : p.turn = c
  · rw [if_pos turn]
    by_cases now : 100 ≤ k
    · exact .inl now
    · right
      by_contra absent
      have early (m : Move) (hm : Legal p m) : nextClock p m k < 100 :=
        Nat.lt_of_not_ge (fun claim => absent ⟨m,hm,.inl claim⟩)
      apply safe (.reply turn moves (Nat.lt_of_not_ge now) early ?_)
      exact fun m hm => Classical.byContradiction (fun no => absent ⟨m,hm,.inr no⟩)
  · rw [if_neg turn]
    exact fun m hm a => safe (.own m turn under hm a)

theorem region_iff_no_attack (c : Color) (p : Position) (k : Nat) :
    Region c p k ↔ ¬ Attack c p k := by
  constructor
  · rintro ⟨S,member,closed⟩ a
    exact excludes closed a member
  · exact fun safe => ⟨_,safe,complement_closed c⟩

#print axioms region_iff_no_attack
end ChessClockRegions

