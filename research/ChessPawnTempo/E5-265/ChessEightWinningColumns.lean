import ChessPairIndex
import ChessOutcomeDuality
import ChessPawnTempoA
import ChessPawnTempoB
import ChessPawnTempoC
import ChessPawnTempoD
import ChessPawnTempoE
import ChessPawnTempoF
import ChessPawnTempoG
import ChessPawnTempoH
namespace ChessEightWinningColumns

open OMA.S_wp_first_move_advantage_in_chess ChessPairIndex ChessRestart ChessOpeningFrontier ChessFrontierBranches
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
abbrev Draw := type_of% @OMA.S_wp_first_move_advantage_in_chess.main
def wins (n : Nat) := Guarantees .white (fun o => o = .whiteWins) (start n)
def aligned (rows : List Pair) (j i : Nat) : Bool :=
  match rows[i]? with
  | none => false
  | some (p,k) => decide (k = 0 ∧ (start (20*i+j)).clock = 0) &&
      ChessFrontierSame.samePosition (start (20*i+j)).pos p

theorem column {rows : List Pair} {j : Nat} (jlt : j < 20) (len : rows.length = 20)
    (ok : ∀ i : Fin 20, aligned rows j i.val = true)
    (root : Obligations .black (atRow rows) → Draw) (no : ¬ Draw) :
    ∃ i : Fin 20, wins (20*i.val+j) := by
  classical
  by_contra! h
  apply no
  apply root
  intro i p k yes
  change rows[i]? = some (p,k) at yes
  have small : i < rows.length := by
    by_contra! far
    rw [List.getElem?_eq_none far] at yes
    contradiction
  have ilt : i < 20 := len ▸ small
  let n := 20*i+j
  have legal := legalIndex n (by dsimp [n]; omega)
  have a := ok ⟨i,ilt⟩
  simp only [aligned,yes,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨rfl,z⟩,s⟩ := a
  have safe : Safe .black (start n) := by
    by_contra lost
    exact h ⟨i,ilt⟩ (ChessOutcomeDuality.win_iff.mpr lost)
  have reset := (ChessClockRoot.after_reset (ChessIrreversible.past_next ChessIrreversible.initial_past legal.2.1) legal.2.2 z .black).mp safe
  apply (ChessClockRoot.fresh .black p 0).mpr
  intro attack
  exact reset ((ChessClockSame.attack_iff (ChessFrontierSame.sound s)).mpr attack)

def doubleColumn : Fin 8 → Nat := ![1,5,7,9,11,13,17,19]
theorem columnsDistinct : Function.Injective doubleColumn := by decide +kernel
theorem forcedA (no : ¬ Draw) : ∃ i : Fin 20, wins (20*i.val+1) :=
  column (rows := ChessPawnTempoA.rows) (by decide) rfl (by decide +kernel) ChessPawnTempoA.sufficient no
theorem forcedB (no : ¬ Draw) : ∃ i : Fin 20, wins (20*i.val+5) :=
  column (rows := ChessPawnTempoB.rows) (by decide) rfl (by decide +kernel) ChessPawnTempoB.sufficient no
theorem forcedC (no : ¬ Draw) : ∃ i : Fin 20, wins (20*i.val+7) :=
  column (rows := ChessPawnTempoC.rows) (by decide) rfl (by decide +kernel) ChessPawnTempoC.sufficient no
theorem forcedD (no : ¬ Draw) : ∃ i : Fin 20, wins (20*i.val+9) :=
  column (rows := ChessPawnTempoD.rows) (by decide) rfl (by decide +kernel) ChessPawnTempoD.sufficient no
theorem forcedE (no : ¬ Draw) : ∃ i : Fin 20, wins (20*i.val+11) :=
  column (rows := ChessPawnTempoE.rows) (by decide) rfl (by decide +kernel) ChessPawnTempoE.sufficient no
theorem forcedF (no : ¬ Draw) : ∃ i : Fin 20, wins (20*i.val+13) :=
  column (rows := ChessPawnTempoF.rows) (by decide) rfl (by decide +kernel) ChessPawnTempoF.sufficient no
theorem forcedG (no : ¬ Draw) : ∃ i : Fin 20, wins (20*i.val+17) :=
  column (rows := ChessPawnTempoG.rows) (by decide) rfl (by decide +kernel) ChessPawnTempoG.sufficient no
theorem forcedH (no : ¬ Draw) : ∃ i : Fin 20, wins (20*i.val+19) :=
  column (rows := ChessPawnTempoH.rows) (by decide) rfl (by decide +kernel) ChessPawnTempoH.sufficient no
theorem everyFile (no : ¬ Draw) (f : Fin 8) : ∃ i : Fin 20, wins (20*i.val+doubleColumn f) := by
  fin_cases f
  · exact forcedA no
  · exact forcedB no
  · exact forcedC no
  · exact forcedD no
  · exact forcedE no
  · exact forcedF no
  · exact forcedG no
  · exact forcedH no
#print axioms everyFile
end ChessEightWinningColumns
