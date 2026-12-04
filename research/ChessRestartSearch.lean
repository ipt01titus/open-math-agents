import ChessRootRestarts
import ChessSafetyGraph

/-! A computable, sound sufficient test for the original target. The first
four plies use the real move tree. At the frontier, returning to the root
is an immediate success. Other leaves use the exact finite horizon. -/
namespace ChessRestartSearch
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessRootRestarts
open ChessIrreversible ChessMoveDecisions ChessExecutable

def full (c : Color) (g : Game) :=
  ChessPrunedSearch.solve c (ChessFiniteHorizon.horizon g + 1) g

theorem full_iff {c : Color} {g : Game} (past : Past g) : full c g = true ↔ Safe c g := by
  rw [full, ChessPrunedSearch.solve_eq, ChessCompactSearch.search_spec _ _ _ past]
  exact (ChessBoundedSearch.exact_at c g).symm

def existsLegal (p : Position) (test : Move → Bool) :=
  (ChessSparseCandidates.candidates p).any fun m => decide (Legal p m) && test m

theorem exists_spec {p : Position} {f : Move → Bool} :
    existsLegal p f = true ↔ ∃ m, Legal p m ∧ f m = true := by
  simp only [existsLegal,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨m,_,l,h⟩ => ⟨m,l,h⟩,fun ⟨m,l,h⟩ => ⟨m,ChessSparseCandidates.covers l,l,h⟩⟩

def everyLegal (p : Position) (test : Move → Bool) :=
  (ChessSparseCandidates.candidates p).all fun m => !decide (Legal p m) || test m

theorem every_spec {p : Position} {f : Move → Bool} :
    everyLegal p f = true ↔ ∀ m, Legal p m → f m = true := by
  simp only [everyLegal,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · intro a m hm
    exact (a m (ChessSparseCandidates.covers hm)).resolve_left (not_not.mpr hm)
  · intro a m _
    by_cases hm : Legal p m
    · exact .inr (a m hm)
    · exact .inl hm

/-- Only legal moves are evaluated. A terminal position encountered before
the frontier may always fall back to the full evaluator. -/
def prefixTest (c : Color) (leaf : Game → Bool) : Nat → Game → Bool
  | 0,g => leaf g
  | n+1,g =>
    if existsLegal g.pos (fun _ => true) then
      if g.pos.turn = c then existsLegal g.pos (fun m => prefixTest c leaf n (g.next m))
      else everyLegal g.pos (fun m => prefixTest c leaf n (g.next m))
    else full c g

theorem soundPrefix {c : Color} {g : Game} {leaf : Game → Bool} {P : Game → Prop}
    (accept : ∀ z, Past z → leaf z = true → P z)
    (safe : ∀ z, Safe c z → P z) (n : Nat) (past : Past g)
    (passed : prefixTest c leaf n g = true) : Prefix c P n g := by
  induction n generalizing g with
  | zero => exact accept _ past passed
  | succ n ih =>
    rw [prefixTest] at passed
    split at passed
    · rename_i has
      obtain ⟨legalMove,legal,_⟩ := exists_spec.mp has
      split at passed
      · rename_i turn
        obtain ⟨m,hm,sub⟩ := exists_spec.mp passed
        exact Step.pick turn hm (ih (past_next past hm) sub)
      · rename_i turn
        exact Step.cover turn legal (fun m hm => ih (past_next past hm) (every_spec.mp passed m hm))
    · have h := (full_iff past).mp passed
      have unfoldAll (k : Nat) (z : Game) (hs : Safe c z) : Prefix c P k z := by
        induction k generalizing z with
        | zero => exact safe z hs
        | succ k hk => exact (unfold_safe hs).map hk
      exact unfoldAll _ _ h

def restartLeaf (c : Color) (g : Game) := ChessSafetyGraph.posEq g.pos initial.pos || full c g

theorem four_sound (c : Color) (pass : prefixTest c (restartLeaf c) 4 initial = true) :
    Safe c initial := by
  apply (exact_four c).mpr
  apply soundPrefix (leaf := restartLeaf c) _ (fun _ h => .inl h) _ initial_past pass
  intro z past yes
  rcases Bool.or_eq_true_iff.mp yes with board | tail
  · exact .inr (ChessSafetyGraph.posEq_sound board)
  · exact .inl ((full_iff past).mp tail)

theorem both (pass : (prefixTest .white (restartLeaf .white) 4 initial &&
    prefixTest .black (restartLeaf .black) 4 initial) = true) :
    type_of% @OMA.S_wp_first_move_advantage_in_chess.main :=
  ⟨four_sound _ (Bool.and_eq_true_iff.mp pass).1,four_sound _ (Bool.and_eq_true_iff.mp pass).2⟩

#print axioms both
end ChessRestartSearch
