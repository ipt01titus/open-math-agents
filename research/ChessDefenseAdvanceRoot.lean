import ChessDefenseAdvance00
import ChessDefenseAdvance01
import ChessDefenseAdvance02
import ChessDefenseAdvance03
import ChessDefenseAdvance04
import ChessDefenseAdvance05
import ChessDefenseAdvance06
import ChessDefenseAdvance07
import ChessDefenseAdvance08
import ChessDefenseAdvance09
import ChessDefenseAdvance10
import ChessDefenseAdvance11
import ChessDefenseAdvance12
import ChessDefenseAdvance13
import ChessDefenseAdvance14
import ChessDefenseAdvance15
import ChessDefenseAdvance16
import ChessDefenseAdvance17
import ChessDefenseAdvance18
import ChessDefenseAdvance19
import ChessClockBounded
namespace ChessDefenseAdvanceRoot
open OMA.S_wp_first_move_advantage_in_chess ChessDefenseAdvance
open ChessClockAttack ChessClockSearch ChessClockBounded
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem all_prefixes (i : Fin 20) : Prefix i := by
  fin_cases i
  · exact ChessDefenseAdvance00.branch
  · exact ChessDefenseAdvance01.branch
  · exact ChessDefenseAdvance02.branch
  · exact ChessDefenseAdvance03.branch
  · exact ChessDefenseAdvance04.branch
  · exact ChessDefenseAdvance05.branch
  · exact ChessDefenseAdvance06.branch
  · exact ChessDefenseAdvance07.branch
  · exact ChessDefenseAdvance08.branch
  · exact ChessDefenseAdvance09.branch
  · exact ChessDefenseAdvance10.branch
  · exact ChessDefenseAdvance11.branch
  · exact ChessDefenseAdvance12.branch
  · exact ChessDefenseAdvance13.branch
  · exact ChessDefenseAdvance14.branch
  · exact ChessDefenseAdvance15.branch
  · exact ChessDefenseAdvance16.branch
  · exact ChessDefenseAdvance17.branch
  · exact ChessDefenseAdvance18.branch
  · exact ChessDefenseAdvance19.branch

/-- Black has a policy from the real initial game covering every legal White
reply through the fourth White move. This is a finite-horizon result. -/
theorem black_eight : ChessBoundedSearch.Held .black 9 initial := root_of_prefix all_prefixes

theorem clock_test : test .black 9 initial.pos 0 = false :=
  (ChessClockBounded.fresh .black 9 initial.pos 0).mp black_eight

/-- Every legal first move has a Black defense at the corresponding remaining
finite horizon. This does not establish an unbounded non-loss guarantee. -/
theorem all_first_children {m : Move} (hm : Legal initial.pos m) :
    test .black 8 (play initial.pos m) (nextClock initial.pos m 0) = false := by
  apply Bool.eq_false_iff.mpr
  intro win
  have root := (ChessClockBounded.attacker (c := .black) (n := 8)
    (p := initial.pos) (k := 0) (by decide)).mpr ⟨by decide,m,hm,win⟩
  rw [clock_test] at root
  contradiction

#print axioms black_eight
#print axioms clock_test
#print axioms all_first_children
end ChessDefenseAdvanceRoot
