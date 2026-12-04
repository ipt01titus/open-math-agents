import ChessCaptureBounds
namespace ChessOpeningCaptureBounds
open OMA.S_wp_first_move_advantage_in_chess ChessCaptureHistory ChessCaptureBounds ChessCompactSearch
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem two_full : (moves initial.pos).all (fun a =>
    (moves (play initial.pos a)).all fun b => decide (material (play (play initial.pos a) b).board = 32)) = true := by decide

theorem after_two {a b : Move} (hm : Legal initial.pos a) (hn : Legal (play initial.pos a) b) :
    material (play (play initial.pos a) b).board = 32 :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp two_full a ((mem_moves _ _).mpr hm))
    b ((mem_moves _ _).mpr hn))

private theorem first_two {p q : Position} {n : Nat} (h : Walk (n+2) p q) :
    ∃ a b, Legal p a ∧ Legal (play p a) b ∧ Walk n (play (play p a) b) q := by
  induction n generalizing q with
  | zero =>
    cases h with
    | move b earlier hb =>
      cases earlier with
      | move a first ha =>
        cases first
        exact ⟨a,b,ha,hb,.start _⟩
  | succ n ih =>
    cases h with
    | move m before hm =>
      obtain ⟨a,b,ha,hb,rest⟩ := ih before
      exact ⟨a,b,ha,hb,.move m rest hm⟩

theorem capture_budget {n : Nat} {q : Position} (h : Walk (n+2) initial.pos q) :
    32 - (n : Int) ≤ material q.board := by
  obtain ⟨a,b,ha,hb,rest⟩ := first_two h
  have bound := minimum rest
  rwa [after_two ha hb] at bound

theorem full_sixteen {n : Nat} {q : Position} (h : Walk n initial.pos q) (wall : ChessPawnWall.Sealed q) :
    16 ≤ n := by
  have enough := full_minimum h wall
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  have bound := capture_budget h
  rw [full_count wall] at bound
  omega

theorem sparse_limit {n : Nat} {q : Position} (pat : ChessSparseWalls.Pattern) (l : ChessSparseWalls.Level)
    (h : Walk n initial.pos q) (wall : ChessSealedPawns.Sealed (ChessSparseWalls.shape pat l) q) :
    (if pat.val < 4 then 26 else 24) ≤ n := by
  have enough := sparse_minimum pat l h wall
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by split at enough <;> omega⟩
  have bound := capture_budget h
  rw [sparse_count pat l wall] at bound
  split <;> split at bound <;> omega

#print axioms after_two
#print axioms full_sixteen
#print axioms sparse_limit
end ChessOpeningCaptureBounds
