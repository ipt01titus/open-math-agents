import ChessDisjointChoices
import ChessOpeningPairsA
import ChessOpeningPairsB
import ChessOpeningPairsC
import ChessOpeningPairsD
import ChessOpeningPairsE
import ChessOpeningPairsF
import ChessOpeningPairsG
import ChessOpeningPairsH
namespace ChessNinetySix
open ChessPairIndex ChessDisjointChoices
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
def blocks : List (Nat × Nat) := List.flatten [ChessOpeningPairsA.block, ChessOpeningPairsB.block, ChessOpeningPairsC.block, ChessOpeningPairsD.block, ChessOpeningPairsE.block, ChessOpeningPairsF.block, ChessOpeningPairsG.block, ChessOpeningPairsH.block]
theorem count : blocks.length = 96 := by decide +kernel
theorem disjoint : (ends blocks).Nodup := by decide +kernel
theorem allGood (p : Nat × Nat) (h : p ∈ blocks) : Viable p.1 ∨ Viable p.2 := by
  simp only [blocks,List.flatten_cons,List.flatten_nil,List.mem_append,List.mem_nil_iff,or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ChessOpeningPairsA.allGood p h
  · exact ChessOpeningPairsB.allGood p h
  · exact ChessOpeningPairsC.allGood p h
  · exact ChessOpeningPairsD.allGood p h
  · exact ChessOpeningPairsE.allGood p h
  · exact ChessOpeningPairsF.allGood p h
  · exact ChessOpeningPairsG.allGood p h
  · exact ChessOpeningPairsH.allGood p h
theorem atLeast96 : ∃ codes : List Nat, codes.length=96 ∧ codes.Nodup ∧ ∀ i ∈ codes, Viable i := by
  obtain ⟨codes,len,uniq,good⟩ := choices Viable blocks disjoint allGood
  exact ⟨codes,len.trans count,uniq,fun i hi => (good i hi).2⟩
#print axioms atLeast96
end ChessNinetySix
