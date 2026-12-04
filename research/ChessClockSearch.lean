import ChessClockAttack

/-! Executable minimax for a clock-only mating attack. The defender can claim a
draw on the current move or on any announced legal move reaching 100 half-moves.
A defender already checkmated is lost even at the automatic clock threshold. -/
namespace ChessClockSearch
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack
open ChessMoveDecisions ChessExecutable ChessPrunedSearch ChessCompactSearch
open ChessFiniteHorizon

/-- Zero fuel cannot certify a mate. One unit inspects the current board. -/
def test (c : Color) : Nat → Position → Nat → Bool
  | 0, _, _ => false
  | n+1, p, k =>
    if p.turn = c then
      decide (Checkmate p) || (decide (k < 100) && decide (∃ m, Legal p m) &&
        allMoves p (fun m => decide (nextClock p m k < 100) &&
          test c n (snapshot (play p m)) (nextClock p m k)))
    else decide (k < 150) && someMove p
      (fun m => test c n (snapshot (play p m)) (nextClock p m k))

private theorem defender {c p k n} (turn : p.turn = c) :
    test c (n+1) p k = true ↔ Checkmate p ∨ ((k < 100 ∧ ∃ m, Legal p m) ∧
      ∀ m, Legal p m → nextClock p m k < 100 ∧ test c n (play p m) (nextClock p m k) = true) := by
  simp only [test,if_pos turn,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    all_spec,List.all_eq_true,mem_moves,snapshot_eq]

private theorem attacker {c p k n} (turn : p.turn ≠ c) :
    test c (n+1) p k = true ↔ k < 150 ∧
      ∃ m, Legal p m ∧ test c n (play p m) (nextClock p m k) = true := by
  simp only [test,if_neg turn,Bool.and_eq_true,decide_eq_true_eq,
    some_spec,List.any_eq_true,mem_moves,snapshot_eq]

theorem sound {c p k n} (yes : test c n p k = true) : Attack c p k := by
  induction n generalizing p k with
  | zero => contradiction
  | succ n ih =>
    by_cases turn : p.turn = c
    · rcases (defender turn).mp yes with mate | ⟨⟨lim,moves⟩,children⟩
      · exact .mate turn mate
      · exact .reply turn moves lim (fun m hm => (children m hm).1)
          (fun m hm => ih (children m hm).2)
    · obtain ⟨lim,m,hm,child⟩ := (attacker turn).mp yes
      exact .own m turn lim hm (ih child)

/-- An arbitrary rank can bound the attack search if it drops along each
continuing edge of a valid attack. Only the defender's clock guards are needed. -/
theorem complete_with {c : Color} (D : Position → Prop) (value : Position → Nat → Nat)
    (drop : ∀ {p k m}, D p → Legal p m → k < 150 →
      (p.turn = c → k < 100 ∧ ∀ a, Legal p a → nextClock p a k < 100) →
      Attack c (play p m) (nextClock p m k) →
      D (play p m) ∧ value (play p m) (nextClock p m k) < value p k)
    {n p k} (valid : D p) (fuel : value p k < n) (a : Attack c p k) : test c n p k = true := by
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
    cases a with
    | mate turn mat => exact (defender turn).mpr (.inl mat)
    | own m turn lim hm child =>
      obtain ⟨next,lt⟩ := drop valid hm lim (fun h => (turn h).elim) child
      exact (attacker turn).mpr ⟨lim,m,hm,ih next (by omega) child⟩
    | reply turn has lim early children =>
      apply (defender turn).mpr
      refine .inr ⟨⟨lim,has⟩,fun m hm => ⟨early m hm,?_⟩⟩
      obtain ⟨next,lt⟩ := drop valid hm (by omega) (fun _ => ⟨lim,early⟩) (children m hm)
      exact ih next (by omega) (children m hm)

def height (p : Position) (k : Nat) := 150 * (budget p).toNat + (150-k)

private theorem falls {p k m} (hm : Legal p m) (lim : k < 150) :
    height (play p m) (nextClock p m k) < height p k := by
  have monotone := budget_le hm
  have low := budget_nonnegative (play p m)
  unfold height nextClock
  split
  · rename_i reset
    have := reset_strict hm reset
    omega
  · omega

/-- Exact, for every board and counter, even outside the legal starting domain. -/
theorem exact_at (c : Color) (p : Position) (k : Nat) :
    Attack c p k ↔ test c (height p k + 1) p k = true := by
  refine ⟨fun h => complete_with (fun _ => True) height ?_ trivial (by omega) h, sound⟩
  exact fun _ hm lim _ _ => ⟨trivial,falls hm lim⟩

theorem initial_exact (c : Color) : Attack c initial.pos 0 ↔
    test c 21751 initial.pos 0 = true := by
  have bound : height initial.pos 0 = 21750 := by rw [height,budget_initial]; decide
  simpa only [bound] using exact_at c initial.pos 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem mate_in_one :
    test .black 1 ChessSearchControls.start.pos 0 = false ∧
    test .black 2 ChessSearchControls.start.pos 0 = true ∧
    test .black 1 (play ChessSearchControls.start.pos ChessSearchControls.matingMove) 150 = true := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem no_immediate_initial_mate :
    test .white 2 initial.pos 0 = false ∧ test .black 2 initial.pos 0 = false := by decide

private def nf3 : Move := ⟨(6,0),(5,2),none⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem nf3_legal : Legal initial.pos nf3 := by decide

/-- At clock 99 White could announce the quiet move Nf3 to reach the claim threshold. -/
theorem announced_claim (n : Nat) : test .white n initial.pos 99 = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have a := sound yes
  cases a with
  | mate _ mat =>
    exact mat.2 ⟨_,nf3_legal⟩
  | own _ ht _ _ _ => exact ht rfl
  | reply _ _ _ early _ =>
    have high : nextClock initial.pos nf3 99 = 100 := by decide
    have low := early nf3 nf3_legal
    omega

#print axioms sound
#print axioms initial_exact
#print axioms mate_in_one
#print axioms no_immediate_initial_mate
#print axioms announced_claim
end ChessClockSearch
