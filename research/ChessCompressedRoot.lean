import ChessOpeningCompression
import ChessReserveIndex

namespace ChessCompressedRoot
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessRestartSearch ChessIrreversible
open ChessMoveDecisions ChessExecutable ChessMasterOpeningPolicy ChessMasterOpeningHistory

def choose (path : List Move) : Option Move :=
  match path with
  | [x,w] => if w = a1 ∧ x ∈ ChessSharedScandinavian.shared then some a5 else ChessMasterRoot.selected path
  | [d,kn,x,w] => if d = a2 ∧ kn = a5 ∧ w = a1 ∧ x ∈ ChessSharedScandinavian.shared then some a3
    else if kn = a3 ∧ x = a2 ∧ w = a1 ∧ d ∈ ChessSharedScandinavian.shared then some a5
    else ChessMasterRoot.selected path
  | _ => ChessMasterRoot.selected path

/-- At a safe-history lookup the exact clock-only test is sufficient. -/
def tailWith (cache : ChessCachedSearch.Cache) (c : Color) (g : Game) :=
  if cache.hit c g.pos then true else
  if ChessSingleVisits.distinctEarlier g then
    !ChessClockSearch.test c (ChessFiniteHorizon.horizon ⟨g.pos,g.clock,[]⟩ + 1) g.pos g.clock
  else ChessMasterRoot.tailWith cache c g

theorem tail_iff (cache : ChessCachedSearch.Cache) {c : Color} {g : Game} (past : Past g) :
    tailWith cache c g = true ↔ Safe c g := by
  unfold tailWith
  split
  · rename_i cached
    exact ⟨fun _ => (ChessHistoryDominance.dominates_fresh _).nonloss c (cache.sound c g.pos cached),fun _ => rfl⟩
  · split
    · rename_i distinct
      simp only [Bool.not_eq_true']
      exact (ChessSingleVisits.clockTest c g (ChessSingleVisits.of_distinct c distinct)).symm
    · exact ChessMasterRoot.tail_iff cache past

def solveWith (cache : ChessCachedSearch.Cache) (c : Color) : Nat → List Move → Game → Bool
  | 0,_,g => tailWith cache c g
  | n+1,path,g =>
    if g.pos.turn = c then
      match choose path with
      | none => tailWith cache c g
      | some m => decide (Legal g.pos m) && solveWith cache c n (m::path) (g.next m)
    else if existsLegal g.pos (fun _ => true) then
      everyLegal g.pos (fun m => solveWith cache c n (m::path) (g.next m))
    else tailWith cache c g

theorem soundWith (cache : ChessCachedSearch.Cache) (c : Color) (n : Nat) (path : List Move) (g : Game) (past : Past g)
    (passed : solveWith cache c n path g = true) : Safe c g := by
  induction n generalizing path g with
  | zero => exact (tail_iff cache past).mp passed
  | succ n ih =>
    rw [solveWith] at passed
    split at passed
    · rename_i turn
      split at passed
      · exact (tail_iff cache past).mp passed
      · rename_i m _
        obtain ⟨l,sub⟩ := Bool.and_eq_true_iff.mp passed
        have legal := of_decide_eq_true l
        exact ChessMasterRoot.fold (Step.pick turn legal (ih _ _ (past_next past legal) sub))
    · rename_i turn
      split at passed
      · rename_i has
        obtain ⟨m,legal,_⟩ := exists_spec.mp has
        exact ChessMasterRoot.fold (Step.cover turn legal (fun r hr => ih _ _ (past_next past hr) (every_spec.mp passed r hr)))
      · exact (tail_iff cache past).mp passed


def cleared (r : ChessMasterOpening.Row) : Game := ⟨(representative r).pos,(representative r).clock,[]⟩

theorem clear47 {r : ChessMasterOpening.Row} (mem : r ∈ ChessMasterOpening.rows) (c : Color) :
    Safe c (actual r) ↔ Safe c (cleared r) := by
  have all : ChessMasterOpening.rows.all (fun t => decide (ChessSingleVisits.distinctEarlier (representative t))) = true := by decide +kernel
  exact (exact_history mem c _).trans (ChessSingleVisits.forget c _ (ChessSingleVisits.of_distinct c (of_decide_eq_true (List.all_eq_true.mp all r mem))))

theorem root_sufficient (c : Color) (pass : solveWith ChessReserveIndex.cache c 7 [] initial = true) : Safe c initial :=
  soundWith _ c 7 [] initial initial_past pass

#print axioms tail_iff
#print axioms root_sufficient
#print axioms clear47
end ChessCompressedRoot
