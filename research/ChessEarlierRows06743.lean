import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step6743 (h6735 : Safe .white (position 0xc000040060005000000706060004000000010000 .white)) (h6741 : Safe .white (position 0xc000040060005000070006060004000000010000 .white)) (h6742 : Safe .white (position 0xc000040060075000000006060004000000010000 .white)) (h6738 : Safe .white (position 0xc007040060005000000006060004000000010000 .white)) : Safe .white (position 0xc000040060705000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc000040060005000000706060004000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc000040060005000070006060004000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc000040060075000000006060004000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0xc007040060005000000006060004000000010000 .white)⟩]) (by decide) (.cons h6735 (.cons h6741 (.cons h6742 (.cons h6738 .nil))))

theorem step6744 (h6743 : Safe .white (position 0xc000040060705000000006060004000000010000 .black)) : Safe .white (position 0x4c000040060705000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000040060705000000006060004000000010000 .black)⟩]) (by decide) (.cons h6743 .nil)

theorem step6745  : Safe .white (position 0xc000040060005000700006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6746  : Safe .white (position 0xc000040070005000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6747 (h6741 : Safe .white (position 0xc000040060005000070006060004000000010000 .white)) (h6745 : Safe .white (position 0xc000040060005000700006060004000000010000 .white)) (h6736 : Safe .white (position 0xc000040060705000000006060004000000010000 .white)) (h6746 : Safe .white (position 0xc000040070005000000006060004000000010000 .white)) : Safe .white (position 0xc000040067005000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc000040060005000070006060004000000010000 .white)⟩, ⟨⟨(6,3),(7,2),none⟩,some (position 0xc000040060005000700006060004000000010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc000040060705000000006060004000000010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc000040070005000000006060004000000010000 .white)⟩]) (by decide) (.cons h6741 (.cons h6745 (.cons h6736 (.cons h6746 .nil))))

theorem step6748 (h6747 : Safe .white (position 0xc000040067005000000006060004000000010000 .black)) : Safe .white (position 0x4c000040067005000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000040067005000000006060004000000010000 .black)⟩]) (by decide) (.cons h6747 .nil)

theorem step6749  : Safe .white (position 0x700000c000040060005000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6750 (h6742 : Safe .white (position 0xc000040060075000000006060004000000010000 .white)) (h6736 : Safe .white (position 0xc000040060705000000006060004000000010000 .white)) (h6737 : Safe .white (position 0xc000740060005000000006060004000000010000 .white)) (h6749 : Safe .white (position 0x700000c000040060005000000006060004000000010000 .white)) : Safe .white (position 0xc007040060005000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0xc000040060075000000006060004000000010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0xc000040060705000000006060004000000010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0xc000740060005000000006060004000000010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x700000c000040060005000000006060004000000010000 .white)⟩]) (by decide) (.cons h6742 (.cons h6736 (.cons h6737 (.cons h6749 .nil))))

theorem step6751 (h6750 : Safe .white (position 0xc007040060005000000006060004000000010000 .black)) : Safe .white (position 0x4c007040060005000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc007040060005000000006060004000000010000 .black)⟩]) (by decide) (.cons h6750 .nil)

theorem step6752  : Safe .white (position 0x7000000c000040060005000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6753  : Safe .white (position 0x70000000000000c000040060005000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6754  : Safe .white (position 0x700000000000000c000040060005000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6755 (h6738 : Safe .white (position 0xc007040060005000000006060004000000010000 .white)) (h6752 : Safe .white (position 0x7000000c000040060005000000006060004000000010000 .white)) (h6753 : Safe .white (position 0x70000000000000c000040060005000000006060004000000010000 .white)) (h6754 : Safe .white (position 0x700000000000000c000040060005000000006060004000000010000 .white)) : Safe .white (position 0x700000c000040060005000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(4,4),none⟩,some (position 0xc007040060005000000006060004000000010000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x7000000c000040060005000000006060004000000010000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x70000000000000c000040060005000000006060004000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x700000000000000c000040060005000000006060004000000010000 .white)⟩]) (by decide) (.cons h6738 (.cons h6752 (.cons h6753 (.cons h6754 .nil))))

theorem step6756 (h6755 : Safe .white (position 0x700000c000040060005000000006060004000000010000 .black)) : Safe .white (position 0x700004c000040060005000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0x700000c000040060005000000006060004000000010000 .black)⟩]) (by decide) (.cons h6755 .nil)

theorem step6757  : Safe .white (position 0x70000000c000040060005000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6758  : Safe .white (position 0x7000000000000000c000040060005000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6759 (h6749 : Safe .white (position 0x700000c000040060005000000006060004000000010000 .white)) (h6757 : Safe .white (position 0x70000000c000040060005000000006060004000000010000 .white)) (h6753 : Safe .white (position 0x70000000000000c000040060005000000006060004000000010000 .white)) (h6754 : Safe .white (position 0x700000000000000c000040060005000000006060004000000010000 .white)) (h6758 : Safe .white (position 0x7000000000000000c000040060005000000006060004000000010000 .white)) : Safe .white (position 0x7000000c000040060005000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,5),none⟩,some (position 0x700000c000040060005000000006060004000000010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x70000000c000040060005000000006060004000000010000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x70000000000000c000040060005000000006060004000000010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x700000000000000c000040060005000000006060004000000010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x7000000000000000c000040060005000000006060004000000010000 .white)⟩]) (by decide) (.cons h6749 (.cons h6757 (.cons h6753 (.cons h6754 (.cons h6758 .nil)))))

theorem step6760 (h6759 : Safe .white (position 0x7000000c000040060005000000006060004000000010000 .black)) : Safe .white (position 0x7000004c000040060005000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0x7000000c000040060005000000006060004000000010000 .black)⟩]) (by decide) (.cons h6759 .nil)

theorem step6761 (h6740 : Safe .white (position 0x4c000040060075000000006060000000000010000 .white)) (h6744 : Safe .white (position 0x4c000040060705000000006060000000000010000 .white)) (h6748 : Safe .white (position 0x4c000040067005000000006060000000000010000 .white)) (h6751 : Safe .white (position 0x4c007040060005000000006060000000000010000 .white)) (h6756 : Safe .white (position 0x700004c000040060005000000006060000000000010000 .white)) (h6760 : Safe .white (position 0x7000004c000040060005000000006060000000000010000 .white)) : Safe .white (position 0x4c070040060005000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4c000040060075000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4c000040060705000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x4c000040067005000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x4c007040060005000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700004c000040060005000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000004c000040060005000000006060000000000010000 .white)⟩]) (by decide) (.cons h6740 (.cons h6744 (.cons h6748 (.cons h6751 (.cons h6756 (.cons h6760 .nil))))))

theorem step6762 (h6761 : Safe .white (position 0x4c070040060005000000006060000000000010000 .black)) : Safe .white (position 0x4c070040060000000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,3),none⟩,some (position 0x4c070040060005000000006060000000000010000 .black)⟩]) (by decide) (.cons h6761 .nil)

theorem step6763 (h1109 : Safe .white (position 0x4c000040060000000007006060000000000010000 .white)) (h6688 : Safe .white (position 0x4c000040060000000075006060000000000010000 .white)) (h6708 : Safe .white (position 0x4c000040060070000005006060000000000010000 .white)) (h6734 : Safe .white (position 0x4c000040067000000005006060000000000010000 .white)) (h6762 : Safe .white (position 0x4c070040060000000005006060000000000010000 .white)) : Safe .white (position 0x4c000040060700000005006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(5,2),none⟩,some (position 0x4c000040060000000007006060000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x4c000040060000000075006060000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x4c000040060070000005006060000000000010000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0x4c000040067000000005006060000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x4c070040060000000005006060000000000010000 .white)⟩]) (by decide) (.cons h1109 (.cons h6688 (.cons h6708 (.cons h6734 (.cons h6762 .nil)))))

theorem step6764 (h6763 : Safe .white (position 0x4c000040060700000005006060000000000010000 .black)) : Safe .white (position 0x4c0000c0060704000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,some (position 0x4c000040060700000005006060000000000010000 .black)⟩]) (by decide) (.cons h6763 .nil)

theorem step6765  : Safe .white (position 0xc000070060600000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6766  : Safe .white (position 0x700c000040060600000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6767  : Safe .white (position 0x70000c000040060600000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6768 (h6765 : Safe .white (position 0xc000070060600000000006060004500000010000 .white)) (h6766 : Safe .white (position 0x700c000040060600000000006060004500000010000 .white)) (h6767 : Safe .white (position 0x70000c000040060600000000006060004500000010000 .white)) : Safe .white (position 0xc000740060600000000006060004500000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0xc000070060600000000006060004500000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x700c000040060600000000006060004500000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70000c000040060600000000006060004500000010000 .white)⟩]) (by decide) (.cons h6765 (.cons h6766 (.cons h6767 .nil)))

theorem step6769 (h6768 : Safe .white (position 0xc000740060600000000006060004500000010000 .black)) : Safe .white (position 0x4c000740060600000000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000740060600000000006060004500000010000 .black)⟩]) (by decide) (.cons h6768 .nil)

theorem step6770  : Safe .white (position 0x700000c000040060600000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6771  : Safe .white (position 0x7000000c000040060600000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6772 (h6699 : Safe .white (position 0xc000040060700000000006060004500000010000 .white)) (h6767 : Safe .white (position 0x70000c000040060600000000006060004500000010000 .white)) (h6770 : Safe .white (position 0x700000c000040060600000000006060004500000010000 .white)) (h6771 : Safe .white (position 0x7000000c000040060600000000006060004500000010000 .white)) : Safe .white (position 0xc070040060600000000006060004500000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(5,3),none⟩,some (position 0xc000040060700000000006060004500000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c000040060600000000006060004500000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c000040060600000000006060004500000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000040060600000000006060004500000010000 .white)⟩]) (by decide) (.cons h6699 (.cons h6767 (.cons h6770 (.cons h6771 .nil))))

theorem step6773 (h6772 : Safe .white (position 0xc070040060600000000006060004500000010000 .black)) : Safe .white (position 0x4c070040060600000000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc070040060600000000006060004500000010000 .black)⟩]) (by decide) (.cons h6772 .nil)

theorem step6774 (h6693 : Safe .white (position 0x4c000040060700000000006060000500000010000 .white)) (h6769 : Safe .white (position 0x4c000740060600000000006060000500000010000 .white)) (h6773 : Safe .white (position 0x4c070040060600000000006060000500000010000 .white)) : Safe .white (position 0x4c000040060670000000006060000500000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(5,3),none⟩,some (position 0x4c000040060700000000006060000500000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x4c000740060600000000006060000500000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x4c070040060600000000006060000500000010000 .white)⟩]) (by decide) (.cons h6693 (.cons h6769 (.cons h6773 .nil)))

theorem step6775 (h6774 : Safe .white (position 0x4c000040060670000000006060000500000010000 .black)) : Safe .white (position 0x4c000040060670000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x4c000040060670000000006060000500000010000 .black)⟩]) (by decide) (.cons h6774 .nil)

theorem step6776 (h1714 : Safe .white (position 0x4c000070060600000000006060000000005010000 .black)) : Safe .white (position 0x4c000070060600000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(6,0),none⟩,some (position 0x4c000070060600000000006060000000005010000 .black)⟩]) (by decide) (.cons h1714 .nil)

theorem step6777  : Safe .white (position 0x70c000000060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6778 (h2364 : Safe .white (position 0xc000700060605000000006060004000000010000 .white)) (h6777 : Safe .white (position 0x70c000000060605000000006060004000000010000 .white)) (h2361 : Safe .white (position 0x7000c000000060605000000006060004000000010000 .white)) : Safe .white (position 0xc000070060605000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,4),(3,4),none⟩,some (position 0xc000700060605000000006060004000000010000 .white)⟩, ⟨⟨(2,4),(1,5),none⟩,some (position 0x70c000000060605000000006060004000000010000 .white)⟩, ⟨⟨(2,4),(3,5),none⟩,some (position 0x7000c000000060605000000006060004000000010000 .white)⟩]) (by decide) (.cons h2364 (.cons h6777 (.cons h2361 .nil)))

theorem step6779 (h6778 : Safe .white (position 0xc000070060605000000006060004000000010000 .black)) : Safe .white (position 0x4c000070060605000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000070060605000000006060004000000010000 .black)⟩]) (by decide) (.cons h6778 .nil)

theorem step6780  : Safe .white (position 0xc000040060675000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6781 (h6780 : Safe .white (position 0xc000040060675000000006060004000000010000 .white)) (h2360 : Safe .white (position 0xc000070060605000000006060004000000010000 .white)) : Safe .white (position 0xc000740060605000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0xc000040060675000000006060004000000010000 .white)⟩, ⟨⟨(3,4),(2,4),none⟩,some (position 0xc000070060605000000006060004000000010000 .white)⟩]) (by decide) (.cons h6780 (.cons h2360 .nil))

theorem step6782 (h6781 : Safe .white (position 0xc000740060605000000006060004000000010000 .black)) : Safe .white (position 0x4c000740060605000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000740060605000000006060004000000010000 .black)⟩]) (by decide) (.cons h6781 .nil)

theorem step6783  : Safe .white (position 0x7000000000c000040060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6784  : Safe .white (position 0x700000000000c000040060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6785  : Safe .white (position 0x700000000000000000c000040060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6786  : Safe .white (position 0x7000000000000000000c000040060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6787  : Safe .white (position 0x70000000000000000000c000040060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6788 (h6783 : Safe .white (position 0x7000000000c000040060605000000006060004000000010000 .white)) (h6784 : Safe .white (position 0x700000000000c000040060605000000006060004000000010000 .white)) (h6785 : Safe .white (position 0x700000000000000000c000040060605000000006060004000000010000 .white)) (h6786 : Safe .white (position 0x7000000000000000000c000040060605000000006060004000000010000 .white)) (h6787 : Safe .white (position 0x70000000000000000000c000040060605000000006060004000000010000 .white)) : Safe .white (position 0x70000000000c000040060605000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(1,6),none⟩,some (position 0x7000000000c000040060605000000006060004000000010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x700000000000c000040060605000000006060004000000010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x700000000000000000c000040060605000000006060004000000010000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x7000000000000000000c000040060605000000006060004000000010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x70000000000000000000c000040060605000000006060004000000010000 .white)⟩]) (by decide) (.cons h6783 (.cons h6784 (.cons h6785 (.cons h6786 (.cons h6787 .nil)))))

theorem step6789 (h6788 : Safe .white (position 0x70000000000c000040060605000000006060004000000010000 .black)) : Safe .white (position 0x70000000004c000040060605000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0x70000000000c000040060605000000006060004000000010000 .black)⟩]) (by decide) (.cons h6788 .nil)

theorem step6790  : Safe .white (position 0x70000000000c000040060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6791  : Safe .white (position 0x700000000000000000000c000040060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6792 (h6790 : Safe .white (position 0x70000000000c000040060605000000006060004000000010000 .white)) (h6786 : Safe .white (position 0x7000000000000000000c000040060605000000006060004000000010000 .white)) (h6787 : Safe .white (position 0x70000000000000000000c000040060605000000006060004000000010000 .white)) (h6791 : Safe .white (position 0x700000000000000000000c000040060605000000006060004000000010000 .white)) : Safe .white (position 0x700000000000c000040060605000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,6),none⟩,some (position 0x70000000000c000040060605000000006060004000000010000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x7000000000000000000c000040060605000000006060004000000010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x70000000000000000000c000040060605000000006060004000000010000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x700000000000000000000c000040060605000000006060004000000010000 .white)⟩]) (by decide) (.cons h6790 (.cons h6786 (.cons h6787 (.cons h6791 .nil))))

theorem step6793 (h6792 : Safe .white (position 0x700000000000c000040060605000000006060004000000010000 .black)) : Safe .white (position 0x700000000004c000040060605000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0x700000000000c000040060605000000006060004000000010000 .black)⟩]) (by decide) (.cons h6792 .nil)

theorem step6794 (h6779 : Safe .white (position 0x4c000070060605000000006060000000000010000 .white)) (h6782 : Safe .white (position 0x4c000740060605000000006060000000000010000 .white)) (h6789 : Safe .white (position 0x70000000004c000040060605000000006060000000000010000 .white)) (h6793 : Safe .white (position 0x700000000004c000040060605000000006060000000000010000 .white)) : Safe .white (position 0x704c000040060605000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(2,4),none⟩,some (position 0x4c000070060605000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0x4c000740060605000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x70000000004c000040060605000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x700000000004c000040060605000000006060000000000010000 .white)⟩]) (by decide) (.cons h6779 (.cons h6782 (.cons h6789 (.cons h6793 .nil))))

theorem step6795 (h6794 : Safe .white (position 0x704c000040060605000000006060000000000010000 .black)) : Safe .white (position 0x704c000040060600000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,3),none⟩,some (position 0x704c000040060605000000006060000000000010000 .black)⟩]) (by decide) (.cons h6794 .nil)

theorem step6796  : Safe .white (position 0x7000000c000040060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6797  : Safe .white (position 0x70000000000000c000040060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6798  : Safe .white (position 0x700000000000000c000040060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6799 (h6796 : Safe .white (position 0x7000000c000040060605000000006060004000000010000 .white)) (h6797 : Safe .white (position 0x70000000000000c000040060605000000006060004000000010000 .white)) (h6798 : Safe .white (position 0x700000000000000c000040060605000000006060004000000010000 .white)) : Safe .white (position 0x700000c000040060605000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(6,5),none⟩,some (position 0x7000000c000040060605000000006060004000000010000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x70000000000000c000040060605000000006060004000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x700000000000000c000040060605000000006060004000000010000 .white)⟩]) (by decide) (.cons h6796 (.cons h6797 (.cons h6798 .nil)))

theorem step6800 (h6799 : Safe .white (position 0x700000c000040060605000000006060004000000010000 .black)) : Safe .white (position 0x700004c000040060605000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0x700000c000040060605000000006060004000000010000 .black)⟩]) (by decide) (.cons h6799 .nil)

theorem step6801  : Safe .white (position 0x700000c000040060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6802  : Safe .white (position 0x70000000000000000000000c000040060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6803 (h6801 : Safe .white (position 0x700000c000040060605000000006060004000000010000 .white)) (h6796 : Safe .white (position 0x7000000c000040060605000000006060004000000010000 .white)) (h6798 : Safe .white (position 0x700000000000000c000040060605000000006060004000000010000 .white)) (h6791 : Safe .white (position 0x700000000000000000000c000040060605000000006060004000000010000 .white)) (h6802 : Safe .white (position 0x70000000000000000000000c000040060605000000006060004000000010000 .white)) : Safe .white (position 0x70000000000000c000040060605000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,6),(5,5),none⟩,some (position 0x700000c000040060605000000006060004000000010000 .white)⟩, ⟨⟨(5,6),(6,5),none⟩,some (position 0x7000000c000040060605000000006060004000000010000 .white)⟩, ⟨⟨(5,6),(6,6),none⟩,some (position 0x700000000000000c000040060605000000006060004000000010000 .white)⟩, ⟨⟨(5,6),(4,7),none⟩,some (position 0x700000000000000000000c000040060605000000006060004000000010000 .white)⟩, ⟨⟨(5,6),(6,7),none⟩,some (position 0x70000000000000000000000c000040060605000000006060004000000010000 .white)⟩]) (by decide) (.cons h6801 (.cons h6796 (.cons h6798 (.cons h6791 (.cons h6802 .nil)))))

theorem step6804 (h6803 : Safe .white (position 0x70000000000000c000040060605000000006060004000000010000 .black)) : Safe .white (position 0x70000000000004c000040060605000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0x70000000000000c000040060605000000006060004000000010000 .black)⟩]) (by decide) (.cons h6803 .nil)

theorem step6805 (h6782 : Safe .white (position 0x4c000740060605000000006060000000000010000 .white)) (h6800 : Safe .white (position 0x700004c000040060605000000006060000000000010000 .white)) (h6793 : Safe .white (position 0x700000000004c000040060605000000006060000000000010000 .white)) (h6804 : Safe .white (position 0x70000000000004c000040060605000000006060000000000010000 .white)) : Safe .white (position 0x70004c000040060605000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x4c000740060605000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x700004c000040060605000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x700000000004c000040060605000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x70000000000004c000040060605000000006060000000000010000 .white)⟩]) (by decide) (.cons h6782 (.cons h6800 (.cons h6793 (.cons h6804 .nil))))

theorem step6806 (h6805 : Safe .white (position 0x70004c000040060605000000006060000000000010000 .black)) : Safe .white (position 0x70004c000040060600000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,3),none⟩,some (position 0x70004c000040060605000000006060000000000010000 .black)⟩]) (by decide) (.cons h6805 .nil)

theorem step6807 (h6775 : Safe .white (position 0x4c000040060670000005006060000000000010000 .white)) (h6776 : Safe .white (position 0x4c000070060600000005006060000000000010000 .white)) (h6795 : Safe .white (position 0x704c000040060600000005006060000000000010000 .white)) (h6806 : Safe .white (position 0x70004c000040060600000005006060000000000010000 .white)) : Safe .white (position 0x4c000740060600000005006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0x4c000040060670000005006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,4),none⟩,some (position 0x4c000070060600000005006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x704c000040060600000005006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70004c000040060600000005006060000000000010000 .white)⟩]) (by decide) (.cons h6775 (.cons h6776 (.cons h6795 (.cons h6806 .nil))))

theorem step6808 (h6807 : Safe .white (position 0x4c000740060600000005006060000000000010000 .black)) : Safe .white (position 0x4c0007c0060604000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,some (position 0x4c000740060600000005006060000000000010000 .black)⟩]) (by decide) (.cons h6807 .nil)

theorem step6809 (h1664 : Safe .white (position 0x4c000040060700000000006060000000005010000 .black)) : Safe .white (position 0x4c000040060700000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(6,0),none⟩,some (position 0x4c000040060700000000006060000000005010000 .black)⟩]) (by decide) (.cons h1664 .nil)

theorem step6810  : Safe .white (position 0xc000040060600000000006065704000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6811  : Safe .white (position 0xc000040060600000700006065004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6812  : Safe .white (position 0xc000040070600000000006065004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6813 (h6810 : Safe .white (position 0xc000040060600000000006065704000000010000 .white)) (h1129 : Safe .white (position 0xc000040060600000000006067004000000010000 .white)) (h6811 : Safe .white (position 0xc000040060600000700006065004000000010000 .white)) (h6711 : Safe .white (position 0xc000040060700000000006065004000000010000 .white)) (h6812 : Safe .white (position 0xc000040070600000000006065004000000010000 .white)) : Safe .white (position 0xc000040060600000070006065004000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0xc000040060600000000006065704000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc000040060600000000006067004000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0xc000040060600000700006065004000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc000040060700000000006065004000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc000040070600000000006065004000000010000 .white)⟩]) (by decide) (.cons h6810 (.cons h1129 (.cons h6811 (.cons h6711 (.cons h6812 .nil)))))

theorem step6814 (h6813 : Safe .white (position 0xc000040060600000070006065004000000010000 .black)) : Safe .white (position 0x4c000040060600000070006065000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000040060600000070006065004000000010000 .black)⟩]) (by decide) (.cons h6813 .nil)

theorem step6815  : Safe .white (position 0xc000040060600000070006065004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6816 (h6810 : Safe .white (position 0xc000040060600000000006065704000000010000 .white)) (h1129 : Safe .white (position 0xc000040060600000000006067004000000010000 .white)) (h6815 : Safe .white (position 0xc000040060600000070006065004000000010000 .white)) (h6812 : Safe .white (position 0xc000040070600000000006065004000000010000 .white)) : Safe .white (position 0xc000040060600000700006065004000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0xc000040060600000000006065704000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0xc000040060600000000006067004000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0xc000040060600000070006065004000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0xc000040070600000000006065004000000010000 .white)⟩]) (by decide) (.cons h6810 (.cons h1129 (.cons h6815 (.cons h6812 .nil))))

theorem step6817 (h6816 : Safe .white (position 0xc000040060600000700006065004000000010000 .black)) : Safe .white (position 0x4c000040060600000700006065000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000040060600000700006065004000000010000 .black)⟩]) (by decide) (.cons h6816 .nil)

theorem step6818  : Safe .white (position 0xc000040000600000070006065004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6819  : Safe .white (position 0xc000040000600000700006065004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6820 (h6818 : Safe .white (position 0xc000040000600000070006065004000000010000 .white)) (h6819 : Safe .white (position 0xc000040000600000700006065004000000010000 .white)) : Safe .white (position 0xc000040070600000000006065004000000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0xc000040000600000070006065004000000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0xc000040000600000700006065004000000010000 .white)⟩]) (by decide) (.cons h6818 (.cons h6819 .nil))

theorem step6821 (h6820 : Safe .white (position 0xc000040070600000000006065004000000010000 .black)) : Safe .white (position 0x4c000040070600000000006065000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000040070600000000006065004000000010000 .black)⟩]) (by decide) (.cons h6820 .nil)

theorem step6822  : Safe .white (position 0xc000040060670000000006065004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6823  : Safe .white (position 0x70000c000040060600000000006065004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6824  : Safe .white (position 0x700000c000040060600000000006065004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6825  : Safe .white (position 0x7000000c000040060600000000006065004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6826 (h6822 : Safe .white (position 0xc000040060670000000006065004000000010000 .white)) (h6711 : Safe .white (position 0xc000040060700000000006065004000000010000 .white)) (h6823 : Safe .white (position 0x70000c000040060600000000006065004000000010000 .white)) (h6824 : Safe .white (position 0x700000c000040060600000000006065004000000010000 .white)) (h6825 : Safe .white (position 0x7000000c000040060600000000006065004000000010000 .white)) : Safe .white (position 0xc070040060600000000006065004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc000040060670000000006065004000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc000040060700000000006065004000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c000040060600000000006065004000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c000040060600000000006065004000000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000040060600000000006065004000000010000 .white)⟩]) (by decide) (.cons h6822 (.cons h6711 (.cons h6823 (.cons h6824 (.cons h6825 .nil)))))

theorem step6827 (h6826 : Safe .white (position 0xc070040060600000000006065004000000010000 .black)) : Safe .white (position 0x4c070040060600000000006065000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc070040060600000000006065004000000010000 .black)⟩]) (by decide) (.cons h6826 .nil)

theorem step6828 (h6814 : Safe .white (position 0x4c000040060600000070006065000000000010000 .white)) (h6817 : Safe .white (position 0x4c000040060600000700006065000000000010000 .white)) (h6722 : Safe .white (position 0x4c000040060700000000006065000000000010000 .white)) (h6821 : Safe .white (position 0x4c000040070600000000006065000000000010000 .white)) (h6827 : Safe .white (position 0x4c070040060600000000006065000000000010000 .white)) : Safe .white (position 0x4c000040067600000000006065000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x4c000040060600000070006065000000000010000 .white)⟩, ⟨⟨(6,3),(7,2),none⟩,some (position 0x4c000040060600000700006065000000000010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x4c000040060700000000006065000000000010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x4c000040070600000000006065000000000010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x4c070040060600000000006065000000000010000 .white)⟩]) (by decide) (.cons h6814 (.cons h6817 (.cons h6722 (.cons h6821 (.cons h6827 .nil)))))

theorem step6829 (h6828 : Safe .white (position 0x4c000040067600000000006065000000000010000 .black)) : Safe .white (position 0x4c000040067600000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,1),none⟩,some (position 0x4c000040067600000000006065000000000010000 .black)⟩]) (by decide) (.cons h6828 .nil)

theorem step6830 (h1724 : Safe .white (position 0x700004c000040060600000000006060000000005010000 .black)) : Safe .white (position 0x700004c000040060600000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(6,0),none⟩,some (position 0x700004c000040060600000000006060000000005010000 .black)⟩]) (by decide) (.cons h1724 .nil)

theorem step6831  : Safe .white (position 0xc005040060670000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6832  : Safe .white (position 0xc005040060700000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6833  : Safe .white (position 0x70000c005040060600000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6834  : Safe .white (position 0x700000c005040060600000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6835 (h6831 : Safe .white (position 0xc005040060670000000006060004000000010000 .white)) (h6832 : Safe .white (position 0xc005040060700000000006060004000000010000 .white)) (h6833 : Safe .white (position 0x70000c005040060600000000006060004000000010000 .white)) (h6834 : Safe .white (position 0x700000c005040060600000000006060004000000010000 .white)) : Safe .white (position 0xc075040060600000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc005040060670000000006060004000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc005040060700000000006060004000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c005040060600000000006060004000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c005040060600000000006060004000000010000 .white)⟩]) (by decide) (.cons h6831 (.cons h6832 (.cons h6833 (.cons h6834 .nil))))

theorem step6836 (h6835 : Safe .white (position 0xc075040060600000000006060004000000010000 .black)) : Safe .white (position 0x4c075040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc075040060600000000006060004000000010000 .black)⟩]) (by decide) (.cons h6835 .nil)

theorem step6837  : Safe .white (position 0xc075040060600000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6838  : Safe .white (position 0x700000000000000c005040060600000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6839 (h6837 : Safe .white (position 0xc075040060600000000006060004000000010000 .white)) (h6833 : Safe .white (position 0x70000c005040060600000000006060004000000010000 .white)) (h6838 : Safe .white (position 0x700000000000000c005040060600000000006060004000000010000 .white)) : Safe .white (position 0x700000c005040060600000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0xc075040060600000000006060004000000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x70000c005040060600000000006060004000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x700000000000000c005040060600000000006060004000000010000 .white)⟩]) (by decide) (.cons h6837 (.cons h6833 (.cons h6838 .nil)))

theorem step6840 (h6839 : Safe .white (position 0x700000c005040060600000000006060004000000010000 .black)) : Safe .white (position 0x700004c005040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0x700000c005040060600000000006060004000000010000 .black)⟩]) (by decide) (.cons h6839 .nil)

theorem step6841  : Safe .white (position 0x7000000000000000c005040060600000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6842 (h6838 : Safe .white (position 0x700000000000000c005040060600000000006060004000000010000 .white)) (h6841 : Safe .white (position 0x7000000000000000c005040060600000000006060004000000010000 .white)) : Safe .white (position 0x70000000c005040060600000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(7,5),(6,6),none⟩,some (position 0x700000000000000c005040060600000000006060004000000010000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x7000000000000000c005040060600000000006060004000000010000 .white)⟩]) (by decide) (.cons h6838 (.cons h6841 .nil))

end ChessEarlierStrategy
