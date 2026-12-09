import ChessGenevaMaterial
namespace ChessGenevaFifthCore
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessSparseCandidates ChessGenevaMaterial
structure Entry where
  black : Move
  start : Position
  white : Move
  finish : Position

def test (p : Position) (bound : Move → Int) (e : Entry) : Bool :=
  ChessSafetyGraph.posEq (play p e.black) e.start && decide (Legal e.start e.white) &&
  ChessSafetyGraph.posEq (play e.start e.white) e.finish &&
  allLegal e.finish (fun m => !decide (Legal e.finish m) || decide (bound e.black ≤ score (play e.finish m)))

theorem holds {p : Position} {bound : Move → Int} {entries : List Entry}
    (cover : allLegal p (fun m => entries.any (fun e => decide (e.black = m))) = true)
    (ok : entries.all (test p bound) = true) :
    ∀ b, Legal p b → ∃ w, Reaches (play p b) w (bound b) := by
  intro b lb
  obtain ⟨e,he,hb⟩ := List.any_eq_true.mp ((allLegal_spec ..).mp cover b lb)
  have eq := of_decide_eq_true hb
  subst b
  have good := List.all_eq_true.mp ok e he
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at good
  rw [ChessSafetyGraph.posEq_sound good.1.1.1]
  exact ⟨e.white, lower good.1.1.2 (ChessSafetyGraph.posEq_sound good.1.2) good.2⟩
end ChessGenevaFifthCore
