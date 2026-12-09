import ChessGenevaFourthC
import ChessGenevaFifthCore
namespace ChessGenevaFifthC
open OMA.S_wp_first_move_advantage_in_chess ChessGenevaMaterial ChessGenevaFifthCore ChessSparseCandidates ChessMoveDecisions
set_option maxHeartbeats 220000000
set_option maxRecDepth 22000
def start := ChessGenevaFourthC.mid
def entries : List Entry := [
  ⟨⟨(4,7),(4,6),none⟩,(ChessDefenseAdvance.packed 0x9ba00ab9ccc7c0cc0000000000000c0000060000000000006660666635410453 .white true false true false none),⟨(6,0),(5,2),none⟩,(ChessDefenseAdvance.packed 0x9ba00ab9ccc7c0cc0000000000000c0000060000005000006660666630410453 .black true false true false none)⟩,
  ⟨⟨(6,7),(4,6),none⟩,(ChessDefenseAdvance.packed 0x90a70ab9cccbc0cc0000000000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,0),(5,2),none⟩,(ChessDefenseAdvance.packed 0x90a70ab9cccbc0cc0000000000000c0000060000005000006660666630410453 .black true true true true none)⟩,
  ⟨⟨(5,7),(4,6),none⟩,(ChessDefenseAdvance.packed 0x9b070ab9cccac0cc0000000000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,0),(5,2),none⟩,(ChessDefenseAdvance.packed 0x9b070ab9cccac0cc0000000000000c0000060000005000006660666630410453 .black true true true true none)⟩]
def bound (_ : Move) : Int := 1
theorem cover : allLegal start (fun m => entries.any (fun e => decide (e.black = m))) = true := by decide +kernel
theorem tests : entries.all (test start bound) = true := by decide +kernel
theorem floorAfter (b : Move) (l : Legal start b) : ∃ w, Reaches (play start b) w (bound b) :=
  holds (entries := entries) cover tests b l
#print axioms floorAfter
end ChessGenevaFifthC
