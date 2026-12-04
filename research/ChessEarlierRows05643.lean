import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step5643 (h1700 : Safe .white (position 0x4c0700c0060604000000006060000000005010000 .black)) : Safe .white (position 0x400004c0700c0060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x4c0700c0060604000000006060000000005010000 .black)⟩]) (by decide) (.cons h1700 .nil)

theorem step5644  : Safe .white (position 0x5000040000c0060600000000000060000007000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5645  : Safe .white (position 0x5000040000c0060600000000000060000070000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5646  : Safe .white (position 0x5000040000c0060600000000000760000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5647  : Safe .white (position 0x5000040000c0060600000000070060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5648  : Safe .white (position 0x5000040000c0060600700000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5649  : Safe .white (position 0x500000000000060600c00000000060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5650  : Safe .white (position 0x500000000000060600c00000000060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5651  : Safe .white (position 0x500000000000060600c00000000760004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5652 (h5649 : Safe .white (position 0x500000000000060600c00000000060004007000010000 .white)) (h5650 : Safe .white (position 0x500000000000060600c00000000060004070000010000 .white)) (h5651 : Safe .white (position 0x500000000000060600c00000000760004000000010000 .white)) : Safe .white (position 0x500000000000060600c00000007060004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x500000000000060600c00000000060004007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x500000000000060600c00000000060004070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x500000000000060600c00000000760004000000010000 .white)⟩]) (by decide) (.cons h5649 (.cons h5650 (.cons h5651 .nil)))

theorem step5653 (h5652 : Safe .white (position 0x500000000000060600c00000007060004000000010000 .black)) : Safe .white (position 0x500004000000060600c00000007060000000000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x500000000000060600c00000007060004000000010000 .black)⟩]) (by decide) (.cons h5652 .nil)

theorem step5654 (h5644 : Safe .white (position 0x5000040000c0060600000000000060000007000010000 .white)) (h5645 : Safe .white (position 0x5000040000c0060600000000000060000070000010000 .white)) (h5646 : Safe .white (position 0x5000040000c0060600000000000760000000000010000 .white)) (h5647 : Safe .white (position 0x5000040000c0060600000000070060000000000010000 .white)) (h5648 : Safe .white (position 0x5000040000c0060600700000000060000000000010000 .white)) (h5653 : Safe .white (position 0x500004000000060600c00000007060000000000010000 .white)) : Safe .white (position 0x5000040000c0060600000000007060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x5000040000c0060600000000000060000007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x5000040000c0060600000000000060000070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x5000040000c0060600000000000760000000000010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x5000040000c0060600000000070060000000000010000 .white)⟩, ⟨⟨(2,2),(2,3),none⟩,some (position 0x5000040000c0060600700000000060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x500004000000060600c00000007060000000000010000 .white)⟩]) (by decide) (.cons h5644 (.cons h5645 (.cons h5646 (.cons h5647 (.cons h5648 (.cons h5653 .nil))))))

theorem step5655 (h5654 : Safe .white (position 0x5000040000c0060600000000007060000000000010000 .black)) : Safe .white (position 0x40000c0060605000000007060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(4,5),none⟩,some (position 0x5000040000c0060600000000007060000000000010000 .black)⟩]) (by decide) (.cons h5654 .nil)

theorem step5656  : Safe .white (position 0x40000c0060600000000076560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5657  : Safe .white (position 0x40000c0060670000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5658  : Safe .white (position 0x40000c0060700000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5659  : Safe .white (position 0x4000000060600c00000076060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5660  : Safe .white (position 0x4000000060700c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5661 (h5659 : Safe .white (position 0x4000000060600c00000076060000500000010000 .white)) (h5660 : Safe .white (position 0x4000000060700c00000006060000500000010000 .white)) : Safe .white (position 0x4000000060600c00000706060000500000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4000000060600c00000076060000500000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4000000060700c00000006060000500000010000 .white)⟩]) (by decide) (.cons h5659 (.cons h5660 .nil))

theorem step5662 (h5661 : Safe .white (position 0x4000000060600c00000706060000500000010000 .black)) : Safe .white (position 0x4000000060600c00000706560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4000000060600c00000706060000500000010000 .black)⟩]) (by decide) (.cons h5661 .nil)

theorem step5663 (h5656 : Safe .white (position 0x40000c0060600000000076560000000000010000 .white)) (h5657 : Safe .white (position 0x40000c0060670000000006560000000000010000 .white)) (h5658 : Safe .white (position 0x40000c0060700000000006560000000000010000 .white)) (h5662 : Safe .white (position 0x4000000060600c00000706560000000000010000 .white)) : Safe .white (position 0x40000c0060600000000706560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0060600000000076560000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0060670000000006560000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x40000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060600c00000706560000000000010000 .white)⟩]) (by decide) (.cons h5656 (.cons h5657 (.cons h5658 (.cons h5662 .nil))))

theorem step5664 (h5663 : Safe .white (position 0x40000c0060600000000706560000000000010000 .black)) : Safe .white (position 0x40000c0060605000000706060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x40000c0060600000000706560000000000010000 .black)⟩]) (by decide) (.cons h5663 .nil)

theorem step5665  : Safe .white (position 0x5000040000c0060600000000006760000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5666  : Safe .white (position 0x5000040000c0060600000000007060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5667  : Safe .white (position 0x5000040000c0060600000000076060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5668  : Safe .white (position 0x5000040000c7060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5669  : Safe .white (position 0x5000040007c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5670 (h5665 : Safe .white (position 0x5000040000c0060600000000006760000000000010000 .white)) (h5666 : Safe .white (position 0x5000040000c0060600000000007060000000000010000 .white)) (h5667 : Safe .white (position 0x5000040000c0060600000000076060000000000010000 .white)) (h5668 : Safe .white (position 0x5000040000c7060600000000006060000000000010000 .white)) (h5669 : Safe .white (position 0x5000040007c0060600000000006060000000000010000 .white)) : Safe .white (position 0x5000040000c0060600700000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(1,2),none⟩,some (position 0x5000040000c0060600000000006760000000000010000 .white)⟩, ⟨⟨(2,3),(2,2),none⟩,some (position 0x5000040000c0060600000000007060000000000010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0x5000040000c0060600000000076060000000000010000 .white)⟩, ⟨⟨(2,3),(1,4),none⟩,some (position 0x5000040000c7060600000000006060000000000010000 .white)⟩, ⟨⟨(2,3),(3,4),none⟩,some (position 0x5000040007c0060600000000006060000000000010000 .white)⟩]) (by decide) (.cons h5665 (.cons h5666 (.cons h5667 (.cons h5668 (.cons h5669 .nil)))))

theorem step5671 (h5670 : Safe .white (position 0x5000040000c0060600700000006060000000000010000 .black)) : Safe .white (position 0x40000c0060605700000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(4,5),none⟩,some (position 0x5000040000c0060600700000006060000000000010000 .black)⟩]) (by decide) (.cons h5670 .nil)

theorem step5672  : Safe .white (position 0x40000c0060600000000706560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5673  : Safe .white (position 0x40007c0060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5674  : Safe .white (position 0x40700c0060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5675  : Safe .white (position 0x4000000060600c00000706060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5676  : Safe .white (position 0x4000700060600c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5677  : Safe .white (position 0x4070000060600c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5678 (h5659 : Safe .white (position 0x4000000060600c00000076060000500000010000 .white)) (h5675 : Safe .white (position 0x4000000060600c00000706060000500000010000 .white)) (h5660 : Safe .white (position 0x4000000060700c00000006060000500000010000 .white)) (h5676 : Safe .white (position 0x4000700060600c00000006060000500000010000 .white)) (h5677 : Safe .white (position 0x4070000060600c00000006060000500000010000 .white)) : Safe .white (position 0x4000000060670c00000006060000500000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x4000000060600c00000076060000500000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x4000000060600c00000706060000500000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x4000000060700c00000006060000500000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x4000700060600c00000006060000500000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x4070000060600c00000006060000500000010000 .white)⟩]) (by decide) (.cons h5659 (.cons h5675 (.cons h5660 (.cons h5676 (.cons h5677 .nil)))))

theorem step5679 (h5678 : Safe .white (position 0x4000000060670c00000006060000500000010000 .black)) : Safe .white (position 0x4000000060670c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4000000060670c00000006060000500000010000 .black)⟩]) (by decide) (.cons h5678 .nil)

theorem step5680 (h5656 : Safe .white (position 0x40000c0060600000000076560000000000010000 .white)) (h5672 : Safe .white (position 0x40000c0060600000000706560000000000010000 .white)) (h5658 : Safe .white (position 0x40000c0060700000000006560000000000010000 .white)) (h5673 : Safe .white (position 0x40007c0060600000000006560000000000010000 .white)) (h5674 : Safe .white (position 0x40700c0060600000000006560000000000010000 .white)) (h5679 : Safe .white (position 0x4000000060670c00000006560000000000010000 .white)) : Safe .white (position 0x40000c0060670000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0060600000000076560000000000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0060600000000706560000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x40007c0060600000000006560000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0060600000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060670c00000006560000000000010000 .white)⟩]) (by decide) (.cons h5656 (.cons h5672 (.cons h5658 (.cons h5673 (.cons h5674 (.cons h5679 .nil))))))

theorem step5681 (h5680 : Safe .white (position 0x40000c0060670000000006560000000000010000 .black)) : Safe .white (position 0x40000c0060675000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x40000c0060670000000006560000000000010000 .black)⟩]) (by decide) (.cons h5680 .nil)

theorem step5682  : Safe .white (position 0x400000006060c000000076060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5683  : Safe .white (position 0x400000000000000000000060605c00000007060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5684  : Safe .white (position 0x400000000000000000000060605c00000706060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5685  : Safe .white (position 0x400000000000000000000060675c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5686 (h5683 : Safe .white (position 0x400000000000000000000060605c00000007060000000000010000 .white)) (h5684 : Safe .white (position 0x400000000000000000000060605c00000706060000000000010000 .white)) (h5685 : Safe .white (position 0x400000000000000000000060675c00000006060000000000010000 .white)) : Safe .white (position 0x400000000000000000000060605c00000076060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,2),none⟩,some (position 0x400000000000000000000060605c00000007060000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x400000000000000000000060605c00000706060000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x400000000000000000000060675c00000006060000000000010000 .white)⟩]) (by decide) (.cons h5683 (.cons h5684 (.cons h5685 .nil)))

theorem step5687 (h5686 : Safe .white (position 0x400000000000000000000060605c00000076060000000000010000 .black)) : Safe .white (position 0x4000000060605c00000076060000000000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,6),none⟩,some (position 0x400000000000000000000060605c00000076060000000000010000 .black)⟩]) (by decide) (.cons h5686 .nil)

theorem step5688 (h5655 : Safe .white (position 0x40000c0060605000000007060000000000010000 .white)) (h5664 : Safe .white (position 0x40000c0060605000000706060000000000010000 .white)) (h5671 : Safe .white (position 0x40000c0060605700000006060000000000010000 .white)) (h5681 : Safe .white (position 0x40000c0060675000000006060000000000010000 .white)) (h5682 : Safe .white (position 0x400000006060c000000076060000000000010000 .white)) (h5687 : Safe .white (position 0x4000000060605c00000076060000000000010000 .white)) : Safe .white (position 0x40000c0060605000000076060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,2),none⟩,some (position 0x40000c0060605000000007060000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x40000c0060605000000706060000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060605700000006060000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x40000c0060675000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x400000006060c000000076060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060605c00000076060000000000010000 .white)⟩]) (by decide) (.cons h5655 (.cons h5664 (.cons h5671 (.cons h5681 (.cons h5682 (.cons h5687 .nil))))))

theorem step5689 (h5688 : Safe .white (position 0x40000c0060605000000076060000000000010000 .black)) : Safe .white (position 0x40000c0060600000000076060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(3,3),none⟩,some (position 0x40000c0060605000000076060000000000010000 .black)⟩]) (by decide) (.cons h5688 .nil)

theorem step5690 (h5680 : Safe .white (position 0x40000c0060670000000006560000000000010000 .black)) : Safe .white (position 0x40000c0060670000000006060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x40000c0060670000000006560000000000010000 .black)⟩]) (by decide) (.cons h5680 .nil)

theorem step5691  : Safe .white (position 0x40000c0060000000000756060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5692  : Safe .white (position 0x40000c0060000000070056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5693  : Safe .white (position 0x40000c0060070000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5694  : Safe .white (position 0x40700c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5695 (h5691 : Safe .white (position 0x40000c0060000000000756060000000000010000 .white)) (h5692 : Safe .white (position 0x40000c0060000000070056060000000000010000 .white)) (h5693 : Safe .white (position 0x40000c0060070000000056060000000000010000 .white)) (h5694 : Safe .white (position 0x40700c0060000000000056060000000000010000 .white)) : Safe .white (position 0x40000c0060700000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x40000c0060000000000756060000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x40000c0060000000070056060000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x40000c0060070000000056060000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x40700c0060000000000056060000000000010000 .white)⟩]) (by decide) (.cons h5691 (.cons h5692 (.cons h5693 (.cons h5694 .nil))))

theorem step5696 (h5695 : Safe .white (position 0x40000c0060700000000056060000000000010000 .black)) : Safe .white (position 0x40000c0060700000000006060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(3,2),none⟩,some (position 0x40000c0060700000000056060000000000010000 .black)⟩]) (by decide) (.cons h5695 .nil)

theorem step5697  : Safe .white (position 0x60670c00000006060004000000010500 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5698  : Safe .white (position 0x60700c00000006060004000000010500 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5699 (h5697 : Safe .white (position 0x60670c00000006060004000000010500 .white)) (h5698 : Safe .white (position 0x60700c00000006060004000000010500 .white)) : Safe .white (position 0x60600c00000706060004000000010500 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0x60670c00000006060004000000010500 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x60700c00000006060004000000010500 .white)⟩]) (by decide) (.cons h5697 (.cons h5698 .nil))

theorem step5700 (h5699 : Safe .white (position 0x60600c00000706060004000000010500 .black)) : Safe .white (position 0x4000000060600c00000706060000000000010500 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x60600c00000706060004000000010500 .black)⟩]) (by decide) (.cons h5699 .nil)

theorem step5701 (h5690 : Safe .white (position 0x40000c0060670000000006060000000000010500 .white)) (h5696 : Safe .white (position 0x40000c0060700000000006060000000000010500 .white)) (h5700 : Safe .white (position 0x4000000060600c00000706060000000000010500 .white)) : Safe .white (position 0x40000c0060600000000706060000000000010500 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0060670000000006060000000000010500 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x40000c0060700000000006060000000000010500 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060600c00000706060000000000010500 .white)⟩]) (by decide) (.cons h5690 (.cons h5696 (.cons h5700 .nil)))

theorem step5702 (h5701 : Safe .white (position 0x40000c0060600000000706060000000000010500 .black)) : Safe .white (position 0x40000c0060600000000706060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,0),none⟩,some (position 0x40000c0060600000000706060000000000010500 .black)⟩]) (by decide) (.cons h5701 .nil)

theorem step5703  : Safe .white (position 0x4000000000000000000c0060600000000076560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5704  : Safe .white (position 0x4000000000000000000c0060600000007006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5705  : Safe .white (position 0x4000000000000000000c0060670000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5706  : Safe .white (position 0x4000000000000000000c0060700000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5707  : Safe .white (position 0x400000000000000000000060600c00000706560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5708 (h5703 : Safe .white (position 0x4000000000000000000c0060600000000076560000000000010000 .white)) (h5704 : Safe .white (position 0x4000000000000000000c0060600000007006560000000000010000 .white)) (h5705 : Safe .white (position 0x4000000000000000000c0060670000000006560000000000010000 .white)) (h5706 : Safe .white (position 0x4000000000000000000c0060700000000006560000000000010000 .white)) (h5707 : Safe .white (position 0x400000000000000000000060600c00000706560000000000010000 .white)) : Safe .white (position 0x4000000000000000000c0060600000000706560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4000000000000000000c0060600000000076560000000000010000 .white)⟩, ⟨⟨(4,2),(5,2),none⟩,some (position 0x4000000000000000000c0060600000007006560000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x4000000000000000000c0060670000000006560000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4000000000000000000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000000000060600c00000706560000000000010000 .white)⟩]) (by decide) (.cons h5703 (.cons h5704 (.cons h5705 (.cons h5706 (.cons h5707 .nil)))))

theorem step5709 (h5708 : Safe .white (position 0x4000000000000000000c0060600000000706560000000000010000 .black)) : Safe .white (position 0x4000000000000000000c0060600000000706060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x4000000000000000000c0060600000000706560000000000010000 .black)⟩]) (by decide) (.cons h5708 .nil)

theorem step5710  : Safe .white (position 0x4000000000000000000c0060600000000006560700000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5711  : Safe .white (position 0x4000000000000000000c0060600000000706560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5712  : Safe .white (position 0x4000000000000000000c0060600000070006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5713  : Safe .white (position 0x4000000000000000000c0067600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5714  : Safe .white (position 0x400000000000000000000060600c00007006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5715 (h5710 : Safe .white (position 0x4000000000000000000c0060600000000006560700000000010000 .white)) (h5711 : Safe .white (position 0x4000000000000000000c0060600000000706560000000000010000 .white)) (h5712 : Safe .white (position 0x4000000000000000000c0060600000070006560000000000010000 .white)) (h5705 : Safe .white (position 0x4000000000000000000c0060670000000006560000000000010000 .white)) (h5706 : Safe .white (position 0x4000000000000000000c0060700000000006560000000000010000 .white)) (h5713 : Safe .white (position 0x4000000000000000000c0067600000000006560000000000010000 .white)) (h5714 : Safe .white (position 0x400000000000000000000060600c00007006560000000000010000 .white)) : Safe .white (position 0x4000000000000000000c0060600000007006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,2),(6,1),none⟩,some (position 0x4000000000000000000c0060600000000006560700000000010000 .white)⟩, ⟨⟨(5,2),(4,2),none⟩,some (position 0x4000000000000000000c0060600000000706560000000000010000 .white)⟩, ⟨⟨(5,2),(6,2),none⟩,some (position 0x4000000000000000000c0060600000070006560000000000010000 .white)⟩, ⟨⟨(5,2),(4,3),none⟩,some (position 0x4000000000000000000c0060670000000006560000000000010000 .white)⟩, ⟨⟨(5,2),(5,3),none⟩,some (position 0x4000000000000000000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(5,2),(6,3),none⟩,some (position 0x4000000000000000000c0067600000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000000000060600c00007006560000000000010000 .white)⟩]) (by decide) (.cons h5710 (.cons h5711 (.cons h5712 (.cons h5705 (.cons h5706 (.cons h5713 (.cons h5714 .nil)))))))

theorem step5716 (h5715 : Safe .white (position 0x4000000000000000000c0060600000007006560000000000010000 .black)) : Safe .white (position 0x4000000000000000000c0060600000007006060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x4000000000000000000c0060600000007006560000000000010000 .black)⟩]) (by decide) (.cons h5715 .nil)

theorem step5717  : Safe .white (position 0x4000000000000000000c0060000000000756060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5718  : Safe .white (position 0x4000000000000000000c0060000000007056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5719  : Safe .white (position 0x4000000000000000000c0060000000070056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5720  : Safe .white (position 0x4000000000000000000c0060070000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5721  : Safe .white (position 0x4000000000000000000c0067000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5722  : Safe .white (position 0x4000000000000000700c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5723 (h5717 : Safe .white (position 0x4000000000000000000c0060000000000756060000000000010000 .white)) (h5718 : Safe .white (position 0x4000000000000000000c0060000000007056060000000000010000 .white)) (h5719 : Safe .white (position 0x4000000000000000000c0060000000070056060000000000010000 .white)) (h5720 : Safe .white (position 0x4000000000000000000c0060070000000056060000000000010000 .white)) (h5721 : Safe .white (position 0x4000000000000000000c0067000000000056060000000000010000 .white)) (h5722 : Safe .white (position 0x4000000000000000700c0060000000000056060000000000010000 .white)) : Safe .white (position 0x4000000000000000000c0060700000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x4000000000000000000c0060000000000756060000000000010000 .white)⟩, ⟨⟨(5,3),(5,2),none⟩,some (position 0x4000000000000000000c0060000000007056060000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x4000000000000000000c0060000000070056060000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x4000000000000000000c0060070000000056060000000000010000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0x4000000000000000000c0067000000000056060000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x4000000000000000700c0060000000000056060000000000010000 .white)⟩]) (by decide) (.cons h5717 (.cons h5718 (.cons h5719 (.cons h5720 (.cons h5721 (.cons h5722 .nil))))))

theorem step5724 (h5723 : Safe .white (position 0x4000000000000000000c0060700000000056060000000000010000 .black)) : Safe .white (position 0x4000000000000000000c0060700000000006060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(3,2),none⟩,some (position 0x4000000000000000000c0060700000000056060000000000010000 .black)⟩]) (by decide) (.cons h5723 .nil)

theorem step5725  : Safe .white (position 0x4000000070000000000c0060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5726  : Safe .white (position 0x400000000000000070000060600c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5727 (h5705 : Safe .white (position 0x4000000000000000000c0060670000000006560000000000010000 .white)) (h5706 : Safe .white (position 0x4000000000000000000c0060700000000006560000000000010000 .white)) (h5713 : Safe .white (position 0x4000000000000000000c0067600000000006560000000000010000 .white)) (h5725 : Safe .white (position 0x4000000070000000000c0060600000000006560000000000010000 .white)) (h5726 : Safe .white (position 0x400000000000000070000060600c00000006560000000000010000 .white)) : Safe .white (position 0x4000000000000000700c0060600000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4000000000000000000c0060670000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4000000000000000000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x4000000000000000000c0067600000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x4000000070000000000c0060600000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000070000060600c00000006560000000000010000 .white)⟩]) (by decide) (.cons h5705 (.cons h5706 (.cons h5713 (.cons h5725 (.cons h5726 .nil)))))

theorem step5728 (h5727 : Safe .white (position 0x4000000000000000700c0060600000000006560000000000010000 .black)) : Safe .white (position 0x4000000000000000700c0060600000000006060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x4000000000000000700c0060600000000006560000000000010000 .black)⟩]) (by decide) (.cons h5727 .nil)

theorem step5729  : Safe .white (position 0x400000000000000000000060670c00000006060000000000010500 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5730 (h5709 : Safe .white (position 0x4000000000000000000c0060600000000706060000000000010500 .white)) (h5716 : Safe .white (position 0x4000000000000000000c0060600000007006060000000000010500 .white)) (h5724 : Safe .white (position 0x4000000000000000000c0060700000000006060000000000010500 .white)) (h5728 : Safe .white (position 0x4000000000000000700c0060600000000006060000000000010500 .white)) (h5729 : Safe .white (position 0x400000000000000000000060670c00000006060000000000010500 .white)) : Safe .white (position 0x4000000000000000000c0060670000000006060000000000010500 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x4000000000000000000c0060600000000706060000000000010500 .white)⟩, ⟨⟨(4,3),(5,2),none⟩,some (position 0x4000000000000000000c0060600000007006060000000000010500 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x4000000000000000000c0060700000000006060000000000010500 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x4000000000000000700c0060600000000006060000000000010500 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000000000060670c00000006060000000000010500 .white)⟩]) (by decide) (.cons h5709 (.cons h5716 (.cons h5724 (.cons h5728 (.cons h5729 .nil)))))

theorem step5731 (h5730 : Safe .white (position 0x4000000000000000000c0060670000000006060000000000010500 .black)) : Safe .white (position 0x4000000000000000000c0060670000000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,0),none⟩,some (position 0x4000000000000000000c0060670000000006060000000000010500 .black)⟩]) (by decide) (.cons h5730 .nil)

theorem step5732  : Safe .white (position 0x4000000000000000000c7060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5733  : Safe .white (position 0x4000000000000700000c0060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5734  : Safe .white (position 0x4000000000070000000c0060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5735  : Safe .white (position 0x4000070000000000000c0060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5736  : Safe .white (position 0x4000700000000000000c0060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5737  : Safe .white (position 0x4007000000000000000c0060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5738  : Safe .white (position 0x400000000000700000000060600c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5739 (h5732 : Safe .white (position 0x4000000000000000000c7060600000000006560000000000010000 .white)) (h5733 : Safe .white (position 0x4000000000000700000c0060600000000006560000000000010000 .white)) (h5734 : Safe .white (position 0x4000000000070000000c0060600000000006560000000000010000 .white)) (h5735 : Safe .white (position 0x4000070000000000000c0060600000000006560000000000010000 .white)) (h5736 : Safe .white (position 0x4000700000000000000c0060600000000006560000000000010000 .white)) (h5737 : Safe .white (position 0x4007000000000000000c0060600000000006560000000000010000 .white)) (h5738 : Safe .white (position 0x400000000000700000000060600c00000006560000000000010000 .white)) : Safe .white (position 0x4000000000007000000c0060600000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(1,4),none⟩,some (position 0x4000000000000000000c7060600000000006560000000000010000 .white)⟩, ⟨⟨(1,5),(0,5),none⟩,some (position 0x4000000000000700000c0060600000000006560000000000010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x4000000000070000000c0060600000000006560000000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x4000070000000000000c0060600000000006560000000000010000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x4000700000000000000c0060600000000006560000000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x4007000000000000000c0060600000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000700000000060600c00000006560000000000010000 .white)⟩]) (by decide) (.cons h5732 (.cons h5733 (.cons h5734 (.cons h5735 (.cons h5736 (.cons h5737 (.cons h5738 .nil)))))))

theorem step5740 (h5739 : Safe .white (position 0x4000000000007000000c0060600000000006560000000000010000 .black)) : Safe .white (position 0x4000000000007000000c0060605000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x4000000000007000000c0060600000000006560000000000010000 .black)⟩]) (by decide) (.cons h5739 .nil)

theorem step5741  : Safe .white (position 0x4070000000000000000c0060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5742  : Safe .white (position 0x4700000000000000000c0060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessEarlierStrategy
