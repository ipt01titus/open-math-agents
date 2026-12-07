import ChessMirrorScores
import ChessReflections0
import ChessReflections1
import ChessReflections2
import ChessReflections3
import ChessReflections4
import ChessReflections5
import ChessReflections6
import ChessReflections7
import ChessReflections8
import ChessReflections9
import ChessReflections10
import ChessReflections11
import ChessReflections12
import ChessReflections13
import ChessReflections14
import ChessReflections15
namespace ChessMirroredValues
open ChessMirroredPrefixes ChessPawnScores ChessRestart
set_option maxRecDepth 8192
def pairs : List Example := ChessReflections0.entries ++ ChessReflections1.entries ++ ChessReflections2.entries ++ ChessReflections3.entries ++ ChessReflections4.entries ++ ChessReflections5.entries ++ ChessReflections6.entries ++ ChessReflections7.entries ++ ChessReflections8.entries ++ ChessReflections9.entries ++ ChessReflections10.entries ++ ChessReflections11.entries ++ ChessReflections12.entries ++ ChessReflections13.entries ++ ChessReflections14.entries ++ ChessReflections15.entries
theorem checked : pairs.all check = true := by simp [pairs,ChessReflections0.pass,ChessReflections1.pass,ChessReflections2.pass,ChessReflections3.pass,ChessReflections4.pass,ChessReflections5.pass,ChessReflections6.pass,ChessReflections7.pass,ChessReflections8.pass,ChessReflections9.pass,ChessReflections10.pass,ChessReflections11.pass,ChessReflections12.pass,ChessReflections13.pass,ChessReflections14.pass,ChessReflections15.pass]
theorem size : pairs.length = 969 := by decide +kernel
theorem bound (e : Example) (h : e ∈ pairs) : points (game e.left) + points (game e.right) ≤ 2 :=
  scoreBound (List.all_eq_true.mp checked e h)
#print axioms size
#print axioms bound
end ChessMirroredValues
