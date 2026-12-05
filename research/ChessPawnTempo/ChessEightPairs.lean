import ChessPawnAlternative
namespace ChessEightPairs
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessOpeningFrontier ChessPawnAlternative
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
def directA : Game := (initial.next ⟨(0,1),(0,3),none⟩).next ⟨(0,6),(0,4),none⟩
def slowA : Game := (initial.next ⟨(0,1),(0,2),none⟩).next ⟨(0,6),(0,4),none⟩
theorem alternativeA : Safe .white directA ∨ Safe .white slowA :=
  alternative (ChessDefenseAdvance.packed 0x9ba78ab9ccccccc0000000000000000c00000006000000006666666035412453 .white true true true true none) _ _ (ChessOpeningFrontier.Tree.node [(⟨(0,2),(0,3),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9ccccccc0000000000000000c00000006000000006666666035412453 .black true true true true none,(ChessOpeningFrontier.Tree.leaf 0))]) (by decide +kernel) (by decide +kernel)
theorem legalA : Legal initial.pos ⟨(0,1),(0,3),none⟩ ∧ Legal (initial.next ⟨(0,1),(0,3),none⟩).pos ⟨(0,6),(0,4),none⟩ ∧ Legal initial.pos ⟨(0,1),(0,2),none⟩ ∧ Legal (initial.next ⟨(0,1),(0,2),none⟩).pos ⟨(0,6),(0,4),none⟩ := by decide +kernel
#print axioms alternativeA
def directB : Game := (initial.next ⟨(1,1),(1,3),none⟩).next ⟨(1,6),(1,4),none⟩
def slowB : Game := (initial.next ⟨(1,1),(1,2),none⟩).next ⟨(1,6),(1,4),none⟩
theorem alternativeB : Safe .white directB ∨ Safe .white slowB :=
  alternative (ChessDefenseAdvance.packed 0x9ba78ab9cccccc0c00000000000000c000000060000000006666660635412453 .white true true true true none) _ _ (ChessOpeningFrontier.Tree.node [(⟨(1,2),(1,3),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9cccccc0c00000000000000c000000060000000006666660635412453 .black true true true true none,(ChessOpeningFrontier.Tree.leaf 0))]) (by decide +kernel) (by decide +kernel)
theorem legalB : Legal initial.pos ⟨(1,1),(1,3),none⟩ ∧ Legal (initial.next ⟨(1,1),(1,3),none⟩).pos ⟨(1,6),(1,4),none⟩ ∧ Legal initial.pos ⟨(1,1),(1,2),none⟩ ∧ Legal (initial.next ⟨(1,1),(1,2),none⟩).pos ⟨(1,6),(1,4),none⟩ := by decide +kernel
#print axioms alternativeB
def directC : Game := (initial.next ⟨(2,1),(2,3),none⟩).next ⟨(2,6),(2,4),none⟩
def slowC : Game := (initial.next ⟨(2,1),(2,2),none⟩).next ⟨(2,6),(2,4),none⟩
theorem alternativeC : Safe .white directC ∨ Safe .white slowC :=
  alternative (ChessDefenseAdvance.packed 0x9ba78ab9ccccc0cc0000000000000c0000000600000000006666606635412453 .white true true true true none) _ _ (ChessOpeningFrontier.Tree.node [(⟨(2,2),(2,3),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9ccccc0cc0000000000000c0000000600000000006666606635412453 .black true true true true none,(ChessOpeningFrontier.Tree.leaf 0))]) (by decide +kernel) (by decide +kernel)
theorem legalC : Legal initial.pos ⟨(2,1),(2,3),none⟩ ∧ Legal (initial.next ⟨(2,1),(2,3),none⟩).pos ⟨(2,6),(2,4),none⟩ ∧ Legal initial.pos ⟨(2,1),(2,2),none⟩ ∧ Legal (initial.next ⟨(2,1),(2,2),none⟩).pos ⟨(2,6),(2,4),none⟩ := by decide +kernel
#print axioms alternativeC
def directD : Game := (initial.next ⟨(3,1),(3,3),none⟩).next ⟨(3,6),(3,4),none⟩
def slowD : Game := (initial.next ⟨(3,1),(3,2),none⟩).next ⟨(3,6),(3,4),none⟩
theorem alternativeD : Safe .white directD ∨ Safe .white slowD :=
  alternative (ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000c00000006000000000006666066635412453 .white true true true true none) _ _ (ChessOpeningFrontier.Tree.node [(⟨(3,2),(3,3),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000c00000006000000000006666066635412453 .black true true true true none,(ChessOpeningFrontier.Tree.leaf 0))]) (by decide +kernel) (by decide +kernel)
theorem legalD : Legal initial.pos ⟨(3,1),(3,3),none⟩ ∧ Legal (initial.next ⟨(3,1),(3,3),none⟩).pos ⟨(3,6),(3,4),none⟩ ∧ Legal initial.pos ⟨(3,1),(3,2),none⟩ ∧ Legal (initial.next ⟨(3,1),(3,2),none⟩).pos ⟨(3,6),(3,4),none⟩ := by decide +kernel
#print axioms alternativeD
def directE : Game := (initial.next ⟨(4,1),(4,3),none⟩).next ⟨(4,6),(4,4),none⟩
def slowE : Game := (initial.next ⟨(4,1),(4,2),none⟩).next ⟨(4,6),(4,4),none⟩
theorem alternativeE : Safe .white directE ∨ Safe .white slowE :=
  alternative (ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc00000000000c000000060000000000006660666635412453 .white true true true true none) _ _ (ChessOpeningFrontier.Tree.node [(⟨(4,2),(4,3),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc00000000000c000000060000000000006660666635412453 .black true true true true none,(ChessOpeningFrontier.Tree.leaf 0))]) (by decide +kernel) (by decide +kernel)
theorem legalE : Legal initial.pos ⟨(4,1),(4,3),none⟩ ∧ Legal (initial.next ⟨(4,1),(4,3),none⟩).pos ⟨(4,6),(4,4),none⟩ ∧ Legal initial.pos ⟨(4,1),(4,2),none⟩ ∧ Legal (initial.next ⟨(4,1),(4,2),none⟩).pos ⟨(4,6),(4,4),none⟩ := by decide +kernel
#print axioms alternativeE
def directF : Game := (initial.next ⟨(5,1),(5,3),none⟩).next ⟨(5,6),(5,4),none⟩
def slowF : Game := (initial.next ⟨(5,1),(5,2),none⟩).next ⟨(5,6),(5,4),none⟩
theorem alternativeF : Safe .white directF ∨ Safe .white slowF :=
  alternative (ChessDefenseAdvance.packed 0x9ba78ab9cc0ccccc0000000000c0000000600000000000006606666635412453 .white true true true true none) _ _ (ChessOpeningFrontier.Tree.node [(⟨(5,2),(5,3),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9cc0ccccc0000000000c0000000600000000000006606666635412453 .black true true true true none,(ChessOpeningFrontier.Tree.leaf 0))]) (by decide +kernel) (by decide +kernel)
theorem legalF : Legal initial.pos ⟨(5,1),(5,3),none⟩ ∧ Legal (initial.next ⟨(5,1),(5,3),none⟩).pos ⟨(5,6),(5,4),none⟩ ∧ Legal initial.pos ⟨(5,1),(5,2),none⟩ ∧ Legal (initial.next ⟨(5,1),(5,2),none⟩).pos ⟨(5,6),(5,4),none⟩ := by decide +kernel
#print axioms alternativeF
def directG : Game := (initial.next ⟨(6,1),(6,3),none⟩).next ⟨(6,6),(6,4),none⟩
def slowG : Game := (initial.next ⟨(6,1),(6,2),none⟩).next ⟨(6,6),(6,4),none⟩
theorem alternativeG : Safe .white directG ∨ Safe .white slowG :=
  alternative (ChessDefenseAdvance.packed 0x9ba78ab9c0cccccc000000000c00000006000000000000006066666635412453 .white true true true true none) _ _ (ChessOpeningFrontier.Tree.node [(⟨(6,2),(6,3),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c0cccccc000000000c00000006000000000000006066666635412453 .black true true true true none,(ChessOpeningFrontier.Tree.leaf 0))]) (by decide +kernel) (by decide +kernel)
theorem legalG : Legal initial.pos ⟨(6,1),(6,3),none⟩ ∧ Legal (initial.next ⟨(6,1),(6,3),none⟩).pos ⟨(6,6),(6,4),none⟩ ∧ Legal initial.pos ⟨(6,1),(6,2),none⟩ ∧ Legal (initial.next ⟨(6,1),(6,2),none⟩).pos ⟨(6,6),(6,4),none⟩ := by decide +kernel
#print axioms alternativeG
def directH : Game := (initial.next ⟨(7,1),(7,3),none⟩).next ⟨(7,6),(7,4),none⟩
def slowH : Game := (initial.next ⟨(7,1),(7,2),none⟩).next ⟨(7,6),(7,4),none⟩
theorem alternativeH : Safe .white directH ∨ Safe .white slowH :=
  alternative (ChessDefenseAdvance.packed 0x9ba78ab90ccccccc00000000c000000060000000000000000666666635412453 .white true true true true none) _ _ (ChessOpeningFrontier.Tree.node [(⟨(7,2),(7,3),none⟩,ChessDefenseAdvance.packed 0x9ba78ab90ccccccc00000000c000000060000000000000000666666635412453 .black true true true true none,(ChessOpeningFrontier.Tree.leaf 0))]) (by decide +kernel) (by decide +kernel)
theorem legalH : Legal initial.pos ⟨(7,1),(7,3),none⟩ ∧ Legal (initial.next ⟨(7,1),(7,3),none⟩).pos ⟨(7,6),(7,4),none⟩ ∧ Legal initial.pos ⟨(7,1),(7,2),none⟩ ∧ Legal (initial.next ⟨(7,1),(7,2),none⟩).pos ⟨(7,6),(7,4),none⟩ := by decide +kernel
#print axioms alternativeH
end ChessEightPairs
