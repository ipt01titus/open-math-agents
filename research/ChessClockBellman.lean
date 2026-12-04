import ChessClockThreshold

/-! A local recurrence for the minimum safe halfmove clock. The defender
minimizes over legal choices, and the attacker maximizes over legal replies. -/
namespace ChessClockBellman
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessClockThreshold
open ChessCompactSearch ChessMoveDecisions ChessExecutable

def resets (p : Position) (m : Move) :=
  decide (p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none)

def defenseCost (reset : Bool) (next : Nat) : Nat :=
  if reset then (if next = 0 then 0 else 100) else min 99 (next-1)

def attackCost (reset : Bool) (next : Nat) : Nat :=
  if reset then (if next = 0 then 0 else 150) else min 150 (next-1)

def best (f : Move → Nat) : List Move → Nat
  | [] => 100
  | m::ms => min (f m) (best f ms)

def worst (f : Move → Nat) : List Move → Nat
  | [] => 0
  | m::ms => max (f m) (worst f ms)

/-- The arithmetic update uses the official legal moves and checkmate predicate.
A label of 151 indicates that no clock at most 150 is safe. -/
def update (c : Color) (L : Position → Nat) (p : Position) : Nat :=
  if p.turn = c then
    if Checkmate p then 151 else
    if (moves p).isEmpty then 0 else
      best (fun m => defenseCost (resets p m) (L (play p m))) (moves p)
  else worst (fun m => attackCost (resets p m) (L (play p m))) (moves p)

theorem best_iff (f : Move → Nat) (ms : List Move) (k : Nat) :
    best f ms ≤ k ↔ 100 ≤ k ∨ ∃ m ∈ ms, f m ≤ k := by
  induction ms with
  | nil => simp [best]
  | cons m ms ih =>
    simp only [best,min_le_iff,ih,List.mem_cons,exists_eq_or_imp]
    tauto

theorem worst_iff (f : Move → Nat) (ms : List Move) (k : Nat) :
    worst f ms ≤ k ↔ ∀ m ∈ ms, f m ≤ k := by
  induction ms with
  | nil => simp [worst]
  | cons m ms ih => simp [worst,ih]

theorem defense_cost_iff (p : Position) (m : Move) (k n : Nat) :
    defenseCost (resets p m) n ≤ k ↔
    100 ≤ k ∨ 100 ≤ nextClock p m k ∨ n ≤ nextClock p m k := by
  by_cases reset : p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none
  · by_cases zero : n = 0 <;> simp [defenseCost,resets,nextClock,reset,zero]
  · simp [defenseCost,resets,nextClock,reset]; omega

theorem attack_cost_iff (p : Position) (m : Move) (k n : Nat) :
    attackCost (resets p m) n ≤ k ↔ 150 ≤ k ∨ n ≤ nextClock p m k := by
  by_cases reset : p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none
  · by_cases zero : n = 0 <;> simp [attackCost,resets,nextClock,reset,zero]
  · simp [attackCost,resets,nextClock,reset]

private theorem empty_no_attack {c : Color} {p : Position} {k : Nat} (nm : ¬ Checkmate p)
    (empty : ¬ ∃ m,Legal p m) : ¬ Attack c p k := by
  intro a
  cases a with
  | mate _ mat => exact nm mat
  | own m _ _ hm _ => exact empty ⟨m,hm⟩
  | reply _ has _ _ _ => exact empty has

private theorem defend_iff {c : Color} {p : Position} {k : Nat} (turn : p.turn = c)
    (nm : ¬ Checkmate p) (has : ∃ m,Legal p m) :
    ¬ Attack c p k ↔ 100 ≤ k ∨ ∃ m,Legal p m ∧ (100 ≤ nextClock p m k ∨ ¬ Attack c (play p m) (nextClock p m k)) := by
  constructor
  · intro no
    by_cases now : 100 ≤ k
    · exact .inl now
    · have step := (ChessClockRegions.complement_closed c p k no).2 (by omega) has
      rwa [if_pos turn] at step
  · intro ok a
    cases a with
    | mate _ mat => exact nm mat
    | own m flip _ _ _ => exact flip turn
    | reply _ _ low early children =>
      rcases ok with now|⟨m,hm,late|no⟩
      · omega
      · exact (Nat.not_le.mpr (early m hm)) late
      · exact no (children m hm)

private theorem attack_iff {c : Color} {p : Position} {k : Nat} (turn : p.turn ≠ c) :
    ¬ Attack c p k ↔ ∀ m,Legal p m → 150 ≤ k ∨ ¬ Attack c (play p m) (nextClock p m k) := by
  constructor
  · intro no m hm
    by_cases late : 150 ≤ k
    · exact .inl late
    · exact .inr (fun child => no (.own m turn (Nat.lt_of_not_ge late) hm child))
  · intro cert a
    cases a with
    | mate t _ => exact turn t
    | own m _ under hm child => exact ((cert m hm).resolve_left (Nat.not_le.mpr under)) child
    | reply t _ _ _ _ => exact turn t

private theorem best_bounded (f : Move → Nat) (ms : List Move) : best f ms ≤ 100 :=
  (best_iff f ms 100).mpr (.inl (Nat.le_refl _))

private theorem worst_bounded (p : Position) (L : Position → Nat) :
    worst (fun m => attackCost (resets p m) (L (play p m))) (moves p) ≤ 150 :=
  (worst_iff _ _ _).mpr (fun m _ => (attack_cost_iff p m 150 _).mpr (.inl (Nat.le_refl _)))

theorem update_bounded (c : Color) (p : Position) (L : Position → Nat) : update c L p ≤ 151 := by
  unfold update
  split
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.zero_le _
      · exact (best_bounded _ _).trans (by decide)
  · exact (worst_bounded _ _).trans (by decide)

/-- The cut at k reads only the cuts at genuinely legal successors. At k ≥ 150
terminal scoring makes every successor label irrelevant. -/
theorem update_agrees (c : Color) (p : Position) (k : Nat) (L M : Position → Nat)
    (children : ∀ m, Legal p m → k < 150 →
      (L (play p m) ≤ nextClock p m k ↔ M (play p m) ≤ nextClock p m k)) :
    update c L p ≤ k ↔ update c M p ≤ k := by
  unfold update
  by_cases turn : p.turn = c
  · simp only [if_pos turn]
    by_cases mat : Checkmate p
    · simp [mat]
    · simp only [if_neg mat]
      by_cases empty : (moves p).isEmpty = true
      · simp [empty]
      · simp only [if_neg empty,best_iff,mem_moves,defense_cost_iff]
        by_cases claim : 100 ≤ k
        · simp [claim]
        · simp only [claim,false_or]
          apply exists_congr; intro m
          refine and_congr_right (fun hm => ?_)
          exact or_congr_right (children m hm (by omega))
  · simp only [if_neg turn,worst_iff,mem_moves,attack_cost_iff]
    by_cases late : 150 ≤ k
    · simp [late]
    · simp only [late,false_or]
      apply forall_congr'; intro m
      apply forall_congr'; intro hm
      exact children m hm (Nat.lt_of_not_ge late)

/-- At each admissible clock, the test on the updated number is exactly
nonexistence of a finite attack against the defender. -/
theorem update_spec (c : Color) (p : Position) (k : Nat) (small : k ≤ 150) :
    update c (lower c) p ≤ k ↔ ¬ Attack c p k := by
  unfold update
  by_cases turn : p.turn = c
  · rw [if_pos turn]
    by_cases mat : Checkmate p
    · rw [if_pos mat]
      constructor
      · omega
      · intro safe; exact False.elim (safe (.mate turn mat))
    · rw [if_neg mat]
      by_cases empty : (moves p).isEmpty = true
      · rw [if_pos empty]
        exact ⟨fun _ => empty_no_attack mat (by
          rintro ⟨m,hm⟩
          have member := (mem_moves p m).mpr hm
          simp [List.isEmpty_iff.mp empty] at member),fun _ => Nat.zero_le _⟩
      · rw [if_neg empty,best_iff]
        have has : ∃ m,Legal p m := by
          cases h : moves p with
          | nil => simp [h] at empty
          | cons m ms => exact ⟨m,(mem_moves _ _).mp (by simp [h])⟩
        rw [defend_iff turn mat has]
        by_cases now : 100 ≤ k
        · simp [now]
        · simp only [now,false_or,mem_moves,defense_cost_iff]
          apply exists_congr
          intro m
          refine and_congr_right (fun hm => ?_)
          rw [lower_spec (next_bound p m (by omega : k < 150))]
  · rw [if_neg turn,worst_iff,attack_iff turn]
    simp only [mem_moves,attack_cost_iff]
    by_cases late : 150 ≤ k
    · simp [late]
    · simp only [late,false_or]
      apply forall_congr'; intro m
      apply forall_congr'; intro hm
      exact lower_spec (next_bound p m (Nat.lt_of_not_ge late))

/-- The canonical threshold is a fixed point of the local min/max recurrence. -/
theorem lower_update (c : Color) (p : Position) : lower c p = update c (lower c) p := by
  have obs (k : Nat) (hk : k ≤ 150) : lower c p ≤ k ↔ update c (lower c) p ≤ k :=
    (lower_spec hk).trans (update_spec c p k hk).symm
  have l := lower_range c p
  have u := update_bounded c p (lower c)
  by_contra diff
  rcases Nat.lt_or_gt_of_ne diff with smaller|larger
  · have eq := obs (lower c p) (by omega)
    have := eq.mp (Nat.le_refl _)
    omega
  · have eq := obs (update c (lower c) p) (by omega)
    have := eq.mpr (Nat.le_refl _)
    omega

/-- Among all adequate candidate tables the canonical lower label is smallest at
 every position, including positions outside a candidate's covered region. -/
theorem lower_le_table {c : Color} {L : Position → Nat} (valid : Table c L) (p : Position) :
    lower c p ≤ L p := by
  by_cases eligible : L p ≤ 150
  · apply (lower_spec eligible).2
    exact (table_iff c p (L p) eligible).mp ⟨L,Nat.le_refl _,valid⟩
  · have bound := lower_range c p
    omega

/-- Boundary cases distinguish an announced fifty-move claim, an automatic draw
 and a reset with a losing child. -/
theorem cost_boundaries :
    defenseCost false 151 = 99 ∧ attackCost false 151 = 150 ∧
    defenseCost true 1 = 100 ∧ attackCost true 1 = 150 ∧
    defenseCost true 0 = 0 ∧ attackCost true 0 = 0 := by decide

#print axioms lower_le_table
#print axioms lower_update
end ChessClockBellman
