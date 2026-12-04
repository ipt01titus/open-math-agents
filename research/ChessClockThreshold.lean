import ChessClockRegions

/-! A single lower clock threshold per position encodes the entire non-loss
region for a fresh game. At the smallest safe clock the same defending move is
valid for all larger clocks, with the fifty-move claim available as specified. -/
namespace ChessClockThreshold
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessClockRegions

def Table (c : Color) (L : Position → Nat) : Prop :=
  ∀ p, L p ≤ 150 → (p.turn = c → ¬ Checkmate p) ∧
    (L p < 150 → (∃ m,Legal p m) →
      if p.turn = c then
        100 ≤ L p ∨ ∃ m, Legal p m ∧
          (100 ≤ nextClock p m (L p) ∨ L (play p m) ≤ nextClock p m (L p))
      else ∀ m, Legal p m → L (play p m) ≤ nextClock p m (L p))

noncomputable def lower (c : Color) (p : Position) : Nat := by
  classical
  exact if h : ∃ k, k ≤ 150 ∧ ¬Attack c p k then Nat.find h else 151

theorem lower_spec {c : Color} {p : Position} {k : Nat} (under : k ≤ 150) :
    lower c p ≤ k ↔ ¬ Attack c p k := by
  classical
  unfold lower
  split
  · rename_i h
    obtain ⟨_,safe⟩ := Nat.find_spec h
    exact ⟨fun le bad => safe (bad.mono _ le),fun good => Nat.find_min' h ⟨under,good⟩⟩
  · rename_i no
    constructor
    · omega
    · exact fun safe => False.elim (no ⟨k,under,safe⟩)

theorem lower_range (c : Color) (p : Position) : lower c p ≤ 151 := by
  classical
  unfold lower
  split
  · rename_i h
    have := (Nat.find_spec h).1
    omega
  · rfl

theorem next_bound (p : Position) (m : Move) {k : Nat} (h : k < 150) :
    nextClock p m k ≤ 150 := by unfold nextClock; split <;> omega

theorem canonical_table (c : Color) : Table c (lower c) := by
  intro p enabled
  have safe := (lower_spec enabled).mp (Nat.le_refl _)
  have cond := complement_closed c p (lower c p) safe
  refine ⟨cond.1,fun limit has => ?_⟩
  have moves := cond.2 limit has
  by_cases t : p.turn = c
  · rw [if_pos t] at moves ⊢
    rcases moves with claim | ⟨m,hm,early|no⟩
    · exact .inl claim
    · exact .inr ⟨m,hm,.inl early⟩
    · exact .inr ⟨m,hm,.inr ((lower_spec (next_bound _ _ limit)).mpr no)⟩
  · rw [if_neg t] at moves ⊢
    exact fun m hm => (lower_spec (next_bound _ _ limit)).mpr (moves m hm)

theorem table_region {c : Color} {L : Position → Nat} (tab : Table c L) :
    Closed c (fun p k => L p ≤ k ∧ L p ≤ 150) := by
  rintro p k ⟨le,enabled⟩
  obtain ⟨safe,cont⟩ := tab p enabled
  refine ⟨safe,fun small moves => ?_⟩
  have limit : L p < 150 := by omega
  have step := cont limit moves
  by_cases t : p.turn = c
  · rw [if_pos t] at step ⊢
    rcases step with claim | ⟨m,hm,early|inside⟩
    · exact .inl (by omega)
    · exact .inr ⟨m,hm,.inl (early.trans (next_mono _ _ le))⟩
    · exact .inr ⟨m,hm,.inr ⟨inside.trans (next_mono _ _ le),inside.trans (next_bound _ _ limit)⟩⟩
  · rw [if_neg t] at step ⊢
    intro m hm
    exact ⟨(step m hm).trans (next_mono _ _ le),(step m hm).trans (next_bound _ _ limit)⟩

theorem table_iff (c : Color) (p : Position) (k : Nat) (small : k ≤ 150) :
    (∃ L, L p ≤ k ∧ Table c L) ↔ ¬ Attack c p k := by
  constructor
  · rintro ⟨L,le,tab⟩
    exact fun a => excludes (table_region tab) a ⟨le,le.trans small⟩
  · exact fun no => ⟨lower c,(lower_spec small).mpr no,canonical_table c⟩

#print axioms lower_spec
#print axioms canonical_table
#print axioms table_iff
end ChessClockThreshold
