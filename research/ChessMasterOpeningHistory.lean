import ChessMasterOpeningPolicy

namespace ChessMasterOpeningHistory
open OMA.S_wp_first_move_advantage_in_chess ChessMasterOpeningPolicy ChessMasterOpening
open ChessExecutable ChessMoveDecisions ChessIrreversible ChessReachableHistory ChessHistoryDominance
open ChessRestart
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def short5 : Game := {s5 with earlier := [s4.pos]}
def before (r : Row) := short5.next r.black
def actual (r : Row) := (s5.next r.black).next r.white
def representative (r : Row) := ChessCompactSearch.next (before r) r.white

private theorem past3 : Past s3 := by
  have p1 : Past s1 := edge1 ▸ past_next initial_past (m := a1) (by decide)
  have p2 : Past s2 := edge2 ▸ past_next p1 (m := a2) (by decide)
  exact edge3 ▸ past_next p2 (m := a3) (by decide)

private theorem eq4 : Agrees s4 (fresh s4.pos) := by
  have legal : Legal s3.pos a4 := by decide
  have a := ChessCompactSearch.next_agrees past3 legal
  have reset : (s3.next a4).clock = 0 := by decide
  rw [ChessCompactSearch.next,if_pos reset,edge4] at a
  exact a

private theorem next5 : (fresh s4.pos).next a5 = short5 :=
  ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl

private theorem eq5 : Agrees s5 short5 := by
  have a := eq4.next a5 (by decide)
  rwa [edge5,next5] at a

private theorem past5 : Past short5 := by
  have f : Past (fresh s4.pos) := by intro q h; cases h
  exact next5 ▸ past_next f (m := a5) (by decide)

/-- Every outcome predicate for either player is preserved by the shorter history. -/
theorem exact_history {r : Row} (mem : r ∈ rows) (c : Color) (goal : Outcome → Prop) :
    Guarantees c goal (actual r) ↔ Guarantees c goal (representative r) := by
  obtain ⟨black,pos,white,_⟩ := classification mem
  have first := eq5.next r.black black
  have legal : Legal (s5.next r.black).pos r.white := by
    change Legal (play start r.black) r.white
    rw [pos]
    exact white
  have second := first.next r.white legal
  have past := past_next past5 (m := r.black) black
  have compact := ChessCompactSearch.next_agrees past (m := r.white) (first.pos ▸ legal)
  exact (second.guarantees c goal).trans (compact.guarantees c goal)

def summaries : List Nat := rows.map fun r => (representative r).earlier.length
theorem sizes : (summaries.filter (· == 0)).length = 43 ∧
    (summaries.filter (· == 3)).length = 4 ∧ summaries.length = 47 := by decide +kernel

theorem sufficient (first : ∀ m ∈ off1, Safe .white (s1.next m))
    (second : ∀ m ∈ off3, Safe .white (s3.next m))
    (tails : ∀ r ∈ rows, Safe .white (representative r)) : Safe .white initial :=
  finite_root_cut first second (fun r mem => (exact_history mem .white _).mpr (tails r mem))

#print axioms exact_history
#print axioms sizes
#print axioms sufficient
end ChessMasterOpeningHistory
