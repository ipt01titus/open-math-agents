import ChessMirrorBatch0
import ChessMirrorBatch1
import ChessMirrorBatch2
import ChessMirrorBatch3
import ChessMirrorBatch4
import ChessMirrorBatch5
import ChessMirrorBatch6
import ChessMirrorBatch7
namespace Chess64Defences
open ChessMirroredPrefixes ChessRestart
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
def pairs : List Example := ChessMirrorBatch0.entries ++ ChessMirrorBatch1.entries ++ ChessMirrorBatch2.entries ++ ChessMirrorBatch3.entries ++ ChessMirrorBatch4.entries ++ ChessMirrorBatch5.entries ++ ChessMirrorBatch6.entries ++ ChessMirrorBatch7.entries
theorem checked : pairs.all check = true := by simp [pairs,ChessMirrorBatch0.pass,ChessMirrorBatch1.pass,ChessMirrorBatch2.pass,ChessMirrorBatch3.pass,ChessMirrorBatch4.pass,ChessMirrorBatch5.pass,ChessMirrorBatch6.pass,ChessMirrorBatch7.pass]
theorem size : pairs.length = 64 := by decide +kernel
theorem disjoint : ((pairs.map Example.left) ++ (pairs.map Example.right)).Nodup := by decide +kernel
theorem cover (e : Example) (mem : e ∈ pairs) : Safe .black (game e.left) ∨ Safe .black (game e.right) :=
  oneHolds (List.all_eq_true.mp checked e mem)
#print axioms size
#print axioms disjoint
#print axioms cover
end Chess64Defences
