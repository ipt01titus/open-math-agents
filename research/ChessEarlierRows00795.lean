import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step795  : Safe .white (position 0x7000c400000060600400050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step796 (h792 : Safe .white (position 0xc400000060600700050006060000000000010000 .white)) (h793 : Safe .white (position 0x70c400000060600400050006060000000000010000 .white)) (h794 : Safe .white (position 0x700c400000060600400050006060000000000010000 .white)) (h795 : Safe .white (position 0x7000c400000060600400050006060000000000010000 .white)) : Safe .white (position 0xc400070060600400050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,4),(2,3),none⟩,some (position 0xc400000060600700050006060000000000010000 .white)⟩, ⟨⟨(2,4),(1,5),none⟩,some (position 0x70c400000060600400050006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,5),none⟩,some (position 0x700c400000060600400050006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,5),none⟩,some (position 0x7000c400000060600400050006060000000000010000 .white)⟩]) (by decide) (.cons h792 (.cons h793 (.cons h794 (.cons h795 .nil))))

theorem step797 (h796 : Safe .white (position 0xc400070060600400050006060000000000010000 .black)) : Safe .white (position 0xc450070060600400000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0xc400070060600400050006060000000000010000 .black)⟩]) (by decide) (.cons h796 .nil)

theorem step798  : Safe .white (position 0xc400070060600400050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step799  : Safe .white (position 0x7000000000c400000060600400050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step800  : Safe .white (position 0x70000000000c400000060600400050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step801  : Safe .white (position 0x700000000000c400000060600400050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step802 (h798 : Safe .white (position 0xc400070060600400050006060000000000010000 .white)) (h793 : Safe .white (position 0x70c400000060600400050006060000000000010000 .white)) (h795 : Safe .white (position 0x7000c400000060600400050006060000000000010000 .white)) (h799 : Safe .white (position 0x7000000000c400000060600400050006060000000000010000 .white)) (h800 : Safe .white (position 0x70000000000c400000060600400050006060000000000010000 .white)) (h801 : Safe .white (position 0x700000000000c400000060600400050006060000000000010000 .white)) : Safe .white (position 0x700c400000060600400050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(2,4),none⟩,some (position 0xc400070060600400050006060000000000010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x70c400000060600400050006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x7000c400000060600400050006060000000000010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x7000000000c400000060600400050006060000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x70000000000c400000060600400050006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x700000000000c400000060600400050006060000000000010000 .white)⟩]) (by decide) (.cons h798 (.cons h793 (.cons h795 (.cons h799 (.cons h800 (.cons h801 .nil))))))

theorem step803 (h802 : Safe .white (position 0x700c400000060600400050006060000000000010000 .black)) : Safe .white (position 0x700c450000060600400000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x700c400000060600400050006060000000000010000 .black)⟩]) (by decide) (.cons h802 .nil)

theorem step804 (h787 : Safe .white (position 0xc450000060600700000006060000000000010000 .white)) (h791 : Safe .white (position 0xc450000060670400000006060000000000010000 .white)) (h797 : Safe .white (position 0xc450070060600400000006060000000000010000 .white)) (h803 : Safe .white (position 0x700c450000060600400000006060000000000010000 .white)) : Safe .white (position 0xc450700060600400000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0xc450000060600700000006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0xc450000060670400000006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,4),none⟩,some (position 0xc450070060600400000006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x700c450000060600400000006060000000000010000 .white)⟩]) (by decide) (.cons h787 (.cons h791 (.cons h797 (.cons h803 .nil))))

theorem step805 (h804 : Safe .white (position 0xc450700060600400000006060000000000010000 .black)) : Safe .white (position 0x4c450700060600c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,some (position 0xc450700060600400000006060000000000010000 .black)⟩]) (by decide) (.cons h804 .nil)

theorem step806 (h647 : Safe .white (position 0x4c4500c0060670000000006060000000000010000 .white)) (h724 : Safe .white (position 0x704c4500c0060600000000006060000000000010000 .white)) (h779 : Safe .white (position 0x70004c4500c0060600000000006060000000000010000 .white)) (h805 : Safe .white (position 0x4c450700060600c00000006060000000000010000 .white)) : Safe .white (position 0x4c4507c0060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0x4c4500c0060670000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x704c4500c0060600000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70004c4500c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4c450700060600c00000006060000000000010000 .white)⟩]) (by decide) (.cons h647 (.cons h724 (.cons h779 (.cons h805 .nil))))

theorem step807 (h806 : Safe .white (position 0x4c4507c0060600000000006060000000000010000 .black)) : Safe .white (position 0x4c4c07c0060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(5,4),none⟩,some (position 0x4c4507c0060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h806 .nil)

theorem step808  : Safe .white (position 0x4c000040060600000050006060000000700010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step809  : Safe .white (position 0x4c000040060600000050006060000007000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step810  : Safe .white (position 0x4c000040060600000050006060000070000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step811  : Safe .white (position 0x4c000040060600000050007060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step812 (h808 : Safe .white (position 0x4c000040060600000050006060000000700010000 .white)) (h809 : Safe .white (position 0x4c000040060600000050006060000007000010000 .white)) (h810 : Safe .white (position 0x4c000040060600000050006060000070000010000 .white)) (h811 : Safe .white (position 0x4c000040060600000050007060000000000010000 .white)) (h670 : Safe .white (position 0x4c000040060600007050006060000000000010000 .white)) : Safe .white (position 0x4c000040060600000050006760000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0x4c000040060600000050006060000000700010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0x4c000040060600000050006060000007000010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0x4c000040060600000050006060000070000010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0x4c000040060600000050007060000000000010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0x4c000040060600007050006060000000000010000 .white)⟩]) (by decide) (.cons h808 (.cons h809 (.cons h810 (.cons h811 (.cons h670 .nil)))))

theorem step813 (h812 : Safe .white (position 0x4c000040060600000050006760000000000010000 .black)) : Safe .white (position 0x4c050040060600000000006760000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x4c000040060600000050006760000000000010000 .black)⟩]) (by decide) (.cons h812 .nil)

theorem step814 (h813 : Safe .white (position 0x4c050040060600000000006760000000000010000 .white)) (h673 : Safe .white (position 0x4c050040760600000000006060000000000010000 .white)) : Safe .white (position 0x4c050040060600007000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(1,2),none⟩,some (position 0x4c050040060600000000006760000000000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0x4c050040760600000000006060000000000010000 .white)⟩]) (by decide) (.cons h813 (.cons h673 .nil))

theorem step815 (h814 : Safe .white (position 0x4c050040060600007000006060000000000010000 .black)) : Safe .white (position 0x4c0c0040060600007050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(5,4),none⟩,some (position 0x4c050040060600007000006060000000000010000 .black)⟩]) (by decide) (.cons h814 .nil)

theorem step816  : Safe .white (position 0xc000040060600007050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step817 (h816 : Safe .white (position 0xc000040060600007050006060000000000010000 .white)) (h675 : Safe .white (position 0xc000047060600000050006060000000000010000 .white)) (h671 : Safe .white (position 0x7c000040060600000050006060000000000010000 .white)) : Safe .white (position 0xc000040760600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,4),(0,3),none⟩,some (position 0xc000040060600007050006060000000000010000 .white)⟩, ⟨⟨(0,4),(1,4),none⟩,some (position 0xc000047060600000050006060000000000010000 .white)⟩, ⟨⟨(0,4),(0,5),none⟩,some (position 0x7c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h816 (.cons h675 (.cons h671 .nil)))

theorem step818 (h817 : Safe .white (position 0xc000040760600000050006060000000000010000 .black)) : Safe .white (position 0xc050040760600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0xc000040760600000050006060000000000010000 .black)⟩]) (by decide) (.cons h817 .nil)

theorem step819  : Safe .white (position 0xc000040060600700050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step820  : Safe .white (position 0xc000070060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step821  : Safe .white (position 0x700c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step822 (h816 : Safe .white (position 0xc000040060600007050006060000000000010000 .white)) (h819 : Safe .white (position 0xc000040060600700050006060000000000010000 .white)) (h674 : Safe .white (position 0xc000040760600000050006060000000000010000 .white)) (h820 : Safe .white (position 0xc000070060600000050006060000000000010000 .white)) (h671 : Safe .white (position 0x7c000040060600000050006060000000000010000 .white)) (h821 : Safe .white (position 0x700c000040060600000050006060000000000010000 .white)) : Safe .white (position 0xc000047060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,4),(0,3),none⟩,some (position 0xc000040060600007050006060000000000010000 .white)⟩, ⟨⟨(1,4),(2,3),none⟩,some (position 0xc000040060600700050006060000000000010000 .white)⟩, ⟨⟨(1,4),(0,4),none⟩,some (position 0xc000040760600000050006060000000000010000 .white)⟩, ⟨⟨(1,4),(2,4),none⟩,some (position 0xc000070060600000050006060000000000010000 .white)⟩, ⟨⟨(1,4),(0,5),none⟩,some (position 0x7c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(1,4),(2,5),none⟩,some (position 0x700c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h816 (.cons h819 (.cons h674 (.cons h820 (.cons h671 (.cons h821 .nil))))))

theorem step823 (h822 : Safe .white (position 0xc000047060600000050006060000000000010000 .black)) : Safe .white (position 0xc050047060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0xc000047060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h822 .nil)

theorem step824  : Safe .white (position 0x70000000000c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step825  : Safe .white (position 0x70000000000000000c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step826  : Safe .white (position 0x700000000000000000c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step827  : Safe .white (position 0x7000000000000000000c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step828 (h671 : Safe .white (position 0x7c000040060600000050006060000000000010000 .white)) (h821 : Safe .white (position 0x700c000040060600000050006060000000000010000 .white)) (h824 : Safe .white (position 0x70000000000c000040060600000050006060000000000010000 .white)) (h825 : Safe .white (position 0x70000000000000000c000040060600000050006060000000000010000 .white)) (h826 : Safe .white (position 0x700000000000000000c000040060600000050006060000000000010000 .white)) (h827 : Safe .white (position 0x7000000000000000000c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x7000000000c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,6),(0,5),none⟩,some (position 0x7c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(1,6),(2,5),none⟩,some (position 0x700c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(1,6),(2,6),none⟩,some (position 0x70000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(1,6),(0,7),none⟩,some (position 0x70000000000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(1,6),(1,7),none⟩,some (position 0x700000000000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(1,6),(2,7),none⟩,some (position 0x7000000000000000000c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h671 (.cons h821 (.cons h824 (.cons h825 (.cons h826 (.cons h827 .nil))))))

theorem step829 (h828 : Safe .white (position 0x7000000000c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x7000000000c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x7000000000c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h828 .nil)

theorem step830 (h818 : Safe .white (position 0xc050040760600000000006060000000000010000 .white)) (h823 : Safe .white (position 0xc050047060600000000006060000000000010000 .white)) (h829 : Safe .white (position 0x7000000000c050040060600000000006060000000000010000 .white)) : Safe .white (position 0x7c050040060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,5),(0,4),none⟩,some (position 0xc050040760600000000006060000000000010000 .white)⟩, ⟨⟨(0,5),(1,4),none⟩,some (position 0xc050047060600000000006060000000000010000 .white)⟩, ⟨⟨(0,5),(1,6),none⟩,some (position 0x7000000000c050040060600000000006060000000000010000 .white)⟩]) (by decide) (.cons h818 (.cons h823 (.cons h829 .nil)))

theorem step831 (h830 : Safe .white (position 0x7c050040060600000000006060000000000010000 .black)) : Safe .white (position 0x7c0c0040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(5,4),none⟩,some (position 0x7c050040060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h830 .nil)

theorem step832 (h815 : Safe .white (position 0x4c0c0040060600007050006060000000000010000 .white)) (h831 : Safe .white (position 0x7c0c0040060600000050006060000000000010000 .white)) : Safe .white (position 0x4c0c0040760600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,4),(0,3),none⟩,some (position 0x4c0c0040060600007050006060000000000010000 .white)⟩, ⟨⟨(0,4),(0,5),none⟩,some (position 0x7c0c0040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h815 (.cons h831 .nil))

theorem step833 (h832 : Safe .white (position 0x4c0c0040760600000050006060000000000010000 .black)) : Safe .white (position 0x4000000000004c0c00c0760600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,some (position 0x4c0c0040760600000050006060000000000010000 .black)⟩]) (by decide) (.cons h832 .nil)

theorem step834  : Safe .white (position 0xc000040060600000050006760000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step835 (h834 : Safe .white (position 0xc000040060600000050006760000000000010000 .white)) (h674 : Safe .white (position 0xc000040760600000050006060000000000010000 .white)) (h675 : Safe .white (position 0xc000047060600000050006060000000000010000 .white)) : Safe .white (position 0xc000040060600007050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(1,2),none⟩,some (position 0xc000040060600000050006760000000000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0xc000040760600000050006060000000000010000 .white)⟩, ⟨⟨(0,3),(1,4),none⟩,some (position 0xc000047060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h834 (.cons h674 (.cons h675 .nil)))

theorem step836 (h835 : Safe .white (position 0xc000040060600007050006060000000000010000 .black)) : Safe .white (position 0xc050040060600007000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0xc000040060600007050006060000000000010000 .black)⟩]) (by decide) (.cons h835 .nil)

theorem step837 (h836 : Safe .white (position 0xc050040060600007000006060000000000010000 .white)) (h823 : Safe .white (position 0xc050047060600000000006060000000000010000 .white)) (h678 : Safe .white (position 0x7c050040060600000000006060000000000010000 .white)) : Safe .white (position 0xc050040760600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,4),(0,3),none⟩,some (position 0xc050040060600007000006060000000000010000 .white)⟩, ⟨⟨(0,4),(1,4),none⟩,some (position 0xc050047060600000000006060000000000010000 .white)⟩, ⟨⟨(0,4),(0,5),none⟩,some (position 0x7c050040060600000000006060000000000010000 .white)⟩]) (by decide) (.cons h836 (.cons h823 (.cons h678 .nil)))

theorem step838 (h837 : Safe .white (position 0xc050040760600000000006060000000000010000 .black)) : Safe .white (position 0xc0c0040760600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(5,4),none⟩,some (position 0xc050040760600000000006060000000000010000 .black)⟩]) (by decide) (.cons h837 .nil)

theorem step839  : Safe .white (position 0xc000040060600000050007060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step840  : Safe .white (position 0xc000040060600000050076060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step841  : Safe .white (position 0xc000740060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step842 (h834 : Safe .white (position 0xc000040060600000050006760000000000010000 .white)) (h839 : Safe .white (position 0xc000040060600000050007060000000000010000 .white)) (h840 : Safe .white (position 0xc000040060600000050076060000000000010000 .white)) (h675 : Safe .white (position 0xc000047060600000050006060000000000010000 .white)) (h820 : Safe .white (position 0xc000070060600000050006060000000000010000 .white)) (h841 : Safe .white (position 0xc000740060600000050006060000000000010000 .white)) : Safe .white (position 0xc000040060600700050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(1,2),none⟩,some (position 0xc000040060600000050006760000000000010000 .white)⟩, ⟨⟨(2,3),(2,2),none⟩,some (position 0xc000040060600000050007060000000000010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0xc000040060600000050076060000000000010000 .white)⟩, ⟨⟨(2,3),(1,4),none⟩,some (position 0xc000047060600000050006060000000000010000 .white)⟩, ⟨⟨(2,3),(2,4),none⟩,some (position 0xc000070060600000050006060000000000010000 .white)⟩, ⟨⟨(2,3),(3,4),none⟩,some (position 0xc000740060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h834 (.cons h839 (.cons h840 (.cons h675 (.cons h820 (.cons h841 .nil))))))

theorem step843 (h842 : Safe .white (position 0xc000040060600700050006060000000000010000 .black)) : Safe .white (position 0xc050040060600700000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0xc000040060600700050006060000000000010000 .black)⟩]) (by decide) (.cons h842 .nil)

theorem step844  : Safe .white (position 0xc000000060600700050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step845  : Safe .white (position 0xc000007060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step846  : Safe .white (position 0xc000700060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step847  : Safe .white (position 0x70c000000060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step848  : Safe .white (position 0x700c000000060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step849  : Safe .white (position 0x7000c000000060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step850 (h844 : Safe .white (position 0xc000000060600700050006060000000000010000 .white)) (h845 : Safe .white (position 0xc000007060600000050006060000000000010000 .white)) (h846 : Safe .white (position 0xc000700060600000050006060000000000010000 .white)) (h847 : Safe .white (position 0x70c000000060600000050006060000000000010000 .white)) (h848 : Safe .white (position 0x700c000000060600000050006060000000000010000 .white)) (h849 : Safe .white (position 0x7000c000000060600000050006060000000000010000 .white)) : Safe .white (position 0xc000070060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,4),(2,3),none⟩,some (position 0xc000000060600700050006060000000000010000 .white)⟩, ⟨⟨(2,4),(1,4),none⟩,some (position 0xc000007060600000050006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,4),none⟩,some (position 0xc000700060600000050006060000000000010000 .white)⟩, ⟨⟨(2,4),(1,5),none⟩,some (position 0x70c000000060600000050006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,5),none⟩,some (position 0x700c000000060600000050006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,5),none⟩,some (position 0x7000c000000060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h844 (.cons h845 (.cons h846 (.cons h847 (.cons h848 (.cons h849 .nil))))))

theorem step851 (h850 : Safe .white (position 0xc000070060600000050006060000000000010000 .black)) : Safe .white (position 0xc050070060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0xc000070060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h850 .nil)

theorem step852  : Safe .white (position 0x700000000000c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step853 (h675 : Safe .white (position 0xc000047060600000050006060000000000010000 .white)) (h820 : Safe .white (position 0xc000070060600000050006060000000000010000 .white)) (h841 : Safe .white (position 0xc000740060600000050006060000000000010000 .white)) (h676 : Safe .white (position 0x7000000000c000040060600000050006060000000000010000 .white)) (h824 : Safe .white (position 0x70000000000c000040060600000050006060000000000010000 .white)) (h852 : Safe .white (position 0x700000000000c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x700c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(1,4),none⟩,some (position 0xc000047060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(2,4),none⟩,some (position 0xc000070060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0xc000740060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x7000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x70000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x700000000000c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h675 (.cons h820 (.cons h841 (.cons h676 (.cons h824 (.cons h852 .nil))))))

theorem step854 (h853 : Safe .white (position 0x700c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x700c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x700c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h853 .nil)

theorem step855 (h836 : Safe .white (position 0xc050040060600007000006060000000000010000 .white)) (h843 : Safe .white (position 0xc050040060600700000006060000000000010000 .white)) (h818 : Safe .white (position 0xc050040760600000000006060000000000010000 .white)) (h851 : Safe .white (position 0xc050070060600000000006060000000000010000 .white)) (h678 : Safe .white (position 0x7c050040060600000000006060000000000010000 .white)) (h854 : Safe .white (position 0x700c050040060600000000006060000000000010000 .white)) : Safe .white (position 0xc050047060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,4),(0,3),none⟩,some (position 0xc050040060600007000006060000000000010000 .white)⟩, ⟨⟨(1,4),(2,3),none⟩,some (position 0xc050040060600700000006060000000000010000 .white)⟩, ⟨⟨(1,4),(0,4),none⟩,some (position 0xc050040760600000000006060000000000010000 .white)⟩, ⟨⟨(1,4),(2,4),none⟩,some (position 0xc050070060600000000006060000000000010000 .white)⟩, ⟨⟨(1,4),(0,5),none⟩,some (position 0x7c050040060600000000006060000000000010000 .white)⟩, ⟨⟨(1,4),(2,5),none⟩,some (position 0x700c050040060600000000006060000000000010000 .white)⟩]) (by decide) (.cons h836 (.cons h843 (.cons h818 (.cons h851 (.cons h678 (.cons h854 .nil))))))

theorem step856 (h855 : Safe .white (position 0xc050047060600000000006060000000000010000 .black)) : Safe .white (position 0xc0c0047060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(5,4),none⟩,some (position 0xc050047060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h855 .nil)

theorem step857  : Safe .white (position 0x70000000000000000000c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step858 (h821 : Safe .white (position 0x700c000040060600000050006060000000000010000 .white)) (h676 : Safe .white (position 0x7000000000c000040060600000050006060000000000010000 .white)) (h852 : Safe .white (position 0x700000000000c000040060600000050006060000000000010000 .white)) (h826 : Safe .white (position 0x700000000000000000c000040060600000050006060000000000010000 .white)) (h827 : Safe .white (position 0x7000000000000000000c000040060600000050006060000000000010000 .white)) (h857 : Safe .white (position 0x70000000000000000000c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x70000000000c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(2,5),none⟩,some (position 0x700c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,6),(1,6),none⟩,some (position 0x7000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x700000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x700000000000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x7000000000000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x70000000000000000000c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h821 (.cons h676 (.cons h852 (.cons h826 (.cons h827 (.cons h857 .nil))))))

theorem step859 (h858 : Safe .white (position 0x70000000000c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x70000000000c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x70000000000c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h858 .nil)

theorem step860 (h676 : Safe .white (position 0x7000000000c000040060600000050006060000000000010000 .white)) (h826 : Safe .white (position 0x700000000000000000c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x70000000000000000c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,7),(1,6),none⟩,some (position 0x7000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(0,7),(1,7),none⟩,some (position 0x700000000000000000c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h676 (.cons h826 .nil))

theorem step861 (h860 : Safe .white (position 0x70000000000000000c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x70000000000000000c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x70000000000000000c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h860 .nil)

theorem step862 (h676 : Safe .white (position 0x7000000000c000040060600000050006060000000000010000 .white)) (h824 : Safe .white (position 0x70000000000c000040060600000050006060000000000010000 .white)) (h825 : Safe .white (position 0x70000000000000000c000040060600000050006060000000000010000 .white)) (h827 : Safe .white (position 0x7000000000000000000c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x700000000000000000c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,7),(1,6),none⟩,some (position 0x7000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(1,7),(2,6),none⟩,some (position 0x70000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(1,7),(0,7),none⟩,some (position 0x70000000000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(1,7),(2,7),none⟩,some (position 0x7000000000000000000c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h676 (.cons h824 (.cons h825 (.cons h827 .nil))))

theorem step863 (h862 : Safe .white (position 0x700000000000000000c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x700000000000000000c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x700000000000000000c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h862 .nil)

theorem step864 (h676 : Safe .white (position 0x7000000000c000040060600000050006060000000000010000 .white)) (h824 : Safe .white (position 0x70000000000c000040060600000050006060000000000010000 .white)) (h852 : Safe .white (position 0x700000000000c000040060600000050006060000000000010000 .white)) (h826 : Safe .white (position 0x700000000000000000c000040060600000050006060000000000010000 .white)) (h857 : Safe .white (position 0x70000000000000000000c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x7000000000000000000c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,7),(1,6),none⟩,some (position 0x7000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,7),(2,6),none⟩,some (position 0x70000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,7),(3,6),none⟩,some (position 0x700000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,7),(1,7),none⟩,some (position 0x700000000000000000c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,7),(3,7),none⟩,some (position 0x70000000000000000000c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h676 (.cons h824 (.cons h852 (.cons h826 (.cons h857 .nil)))))

theorem step865 (h864 : Safe .white (position 0x7000000000000000000c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x7000000000000000000c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x7000000000000000000c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h864 .nil)

theorem step866 (h678 : Safe .white (position 0x7c050040060600000000006060000000000010000 .white)) (h854 : Safe .white (position 0x700c050040060600000000006060000000000010000 .white)) (h859 : Safe .white (position 0x70000000000c050040060600000000006060000000000010000 .white)) (h861 : Safe .white (position 0x70000000000000000c050040060600000000006060000000000010000 .white)) (h863 : Safe .white (position 0x700000000000000000c050040060600000000006060000000000010000 .white)) (h865 : Safe .white (position 0x7000000000000000000c050040060600000000006060000000000010000 .white)) : Safe .white (position 0x7000000000c050040060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,6),(0,5),none⟩,some (position 0x7c050040060600000000006060000000000010000 .white)⟩, ⟨⟨(1,6),(2,5),none⟩,some (position 0x700c050040060600000000006060000000000010000 .white)⟩, ⟨⟨(1,6),(2,6),none⟩,some (position 0x70000000000c050040060600000000006060000000000010000 .white)⟩, ⟨⟨(1,6),(0,7),none⟩,some (position 0x70000000000000000c050040060600000000006060000000000010000 .white)⟩, ⟨⟨(1,6),(1,7),none⟩,some (position 0x700000000000000000c050040060600000000006060000000000010000 .white)⟩, ⟨⟨(1,6),(2,7),none⟩,some (position 0x7000000000000000000c050040060600000000006060000000000010000 .white)⟩]) (by decide) (.cons h678 (.cons h854 (.cons h859 (.cons h861 (.cons h863 (.cons h865 .nil))))))

theorem step867 (h866 : Safe .white (position 0x7000000000c050040060600000000006060000000000010000 .black)) : Safe .white (position 0x7000000000c0c0040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(5,4),none⟩,some (position 0x7000000000c050040060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h866 .nil)

theorem step868 (h838 : Safe .white (position 0xc0c0040760600000050006060000000000010000 .white)) (h856 : Safe .white (position 0xc0c0047060600000050006060000000000010000 .white)) (h867 : Safe .white (position 0x7000000000c0c0040060600000050006060000000000010000 .white)) : Safe .white (position 0x7c0c0040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,5),(0,4),none⟩,some (position 0xc0c0040760600000050006060000000000010000 .white)⟩, ⟨⟨(0,5),(1,4),none⟩,some (position 0xc0c0047060600000050006060000000000010000 .white)⟩, ⟨⟨(0,5),(1,6),none⟩,some (position 0x7000000000c0c0040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h838 (.cons h856 (.cons h867 .nil)))

theorem step869 (h868 : Safe .white (position 0x7c0c0040060600000050006060000000000010000 .black)) : Safe .white (position 0x4000000000007c0c00c0060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,some (position 0x7c0c0040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h868 .nil)

theorem step870  : Safe .white (position 0x70004c000000060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step871 (h658 : Safe .white (position 0x4c000070060600000050006060000000000010000 .white)) (h654 : Safe .white (position 0x704c000000060600000050006060000000000010000 .white)) (h655 : Safe .white (position 0x7004c000000060600000050006060000000000010000 .white)) (h870 : Safe .white (position 0x70004c000000060600000050006060000000000010000 .white)) : Safe .white (position 0x4c000700060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x4c000070060600000050006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x704c000000060600000050006060000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x7004c000000060600000050006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70004c000000060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h658 (.cons h654 (.cons h655 (.cons h870 .nil))))

theorem step872 (h871 : Safe .white (position 0x4c000700060600000050006060000000000010000 .black)) : Safe .white (position 0x4c050700060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x4c000700060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h871 .nil)

theorem step873  : Safe .white (position 0x4c000000760600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step874  : Safe .white (position 0x7c000000060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step875  : Safe .white (position 0x700000004c000000060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step876  : Safe .white (position 0x70000000004c000000060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step877 (h873 : Safe .white (position 0x4c000000760600000050006060000000000010000 .white)) (h658 : Safe .white (position 0x4c000070060600000050006060000000000010000 .white)) (h874 : Safe .white (position 0x7c000000060600000050006060000000000010000 .white)) (h654 : Safe .white (position 0x704c000000060600000050006060000000000010000 .white)) (h875 : Safe .white (position 0x700000004c000000060600000050006060000000000010000 .white)) (h876 : Safe .white (position 0x70000000004c000000060600000050006060000000000010000 .white)) : Safe .white (position 0x74c000000060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,some (position 0x4c000000760600000050006060000000000010000 .white)⟩, ⟨⟨(1,5),(2,4),none⟩,some (position 0x4c000070060600000050006060000000000010000 .white)⟩, ⟨⟨(1,5),(0,5),none⟩,some (position 0x7c000000060600000050006060000000000010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x704c000000060600000050006060000000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x700000004c000000060600000050006060000000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x70000000004c000000060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h873 (.cons h658 (.cons h874 (.cons h654 (.cons h875 (.cons h876 .nil))))))

theorem step878 (h877 : Safe .white (position 0x74c000000060600000050006060000000000010000 .black)) : Safe .white (position 0x74c050000060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x74c000000060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h877 .nil)

theorem step879  : Safe .white (position 0x700000000004c000000060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step880 (h658 : Safe .white (position 0x4c000070060600000050006060000000000010000 .white)) (h652 : Safe .white (position 0x4c000700060600000050006060000000000010000 .white)) (h653 : Safe .white (position 0x74c000000060600000050006060000000000010000 .white)) (h655 : Safe .white (position 0x7004c000000060600000050006060000000000010000 .white)) (h876 : Safe .white (position 0x70000000004c000000060600000050006060000000000010000 .white)) (h879 : Safe .white (position 0x700000000004c000000060600000050006060000000000010000 .white)) : Safe .white (position 0x704c000000060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(2,4),none⟩,some (position 0x4c000070060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0x4c000700060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x74c000000060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x7004c000000060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x70000000004c000000060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x700000000004c000000060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h658 (.cons h652 (.cons h653 (.cons h655 (.cons h876 (.cons h879 .nil))))))

theorem step881 (h880 : Safe .white (position 0x704c000000060600000050006060000000000010000 .black)) : Safe .white (position 0x704c050000060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x704c000000060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h880 .nil)

theorem step882 (h872 : Safe .white (position 0x4c050700060600000000006060000000000010000 .white)) (h878 : Safe .white (position 0x74c050000060600000000006060000000000010000 .white)) (h881 : Safe .white (position 0x704c050000060600000000006060000000000010000 .white)) : Safe .white (position 0x4c050070060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,4),(3,4),none⟩,some (position 0x4c050700060600000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(1,5),none⟩,some (position 0x74c050000060600000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,5),none⟩,some (position 0x704c050000060600000000006060000000000010000 .white)⟩]) (by decide) (.cons h872 (.cons h878 (.cons h881 .nil)))

theorem step883 (h882 : Safe .white (position 0x4c050070060600000000006060000000000010000 .black)) : Safe .white (position 0x4c0c0070060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(5,4),none⟩,some (position 0x4c050070060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h882 .nil)

theorem step884 (h668 : Safe .white (position 0x4c050740060600000000006060000000000010000 .black)) : Safe .white (position 0x4c0c0740060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(5,4),none⟩,some (position 0x4c050740060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h668 .nil)

theorem step885 (h695 : Safe .white (position 0x70000000004c050040060600000000006060000000000010000 .black)) : Safe .white (position 0x70000000004c0c0040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(5,4),none⟩,some (position 0x70000000004c050040060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h695 .nil)

theorem step886 (h700 : Safe .white (position 0x700000000004c050040060600000000006060000000000010000 .black)) : Safe .white (position 0x700000000004c0c0040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(5,4),none⟩,some (position 0x700000000004c050040060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h700 .nil)

theorem step887 (h883 : Safe .white (position 0x4c0c0070060600000050006060000000000010000 .white)) (h884 : Safe .white (position 0x4c0c0740060600000050006060000000000010000 .white)) (h885 : Safe .white (position 0x70000000004c0c0040060600000050006060000000000010000 .white)) (h886 : Safe .white (position 0x700000000004c0c0040060600000050006060000000000010000 .white)) : Safe .white (position 0x704c0c0040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(2,4),none⟩,some (position 0x4c0c0070060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0x4c0c0740060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x70000000004c0c0040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x700000000004c0c0040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h883 (.cons h884 (.cons h885 (.cons h886 .nil))))

theorem step888 (h887 : Safe .white (position 0x704c0c0040060600000050006060000000000010000 .black)) : Safe .white (position 0x4000000000704c0c00c0060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,some (position 0x704c0c0040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h887 .nil)

theorem step889 (h692 : Safe .white (position 0x700000000000000004c050040060600000000006060000000000010000 .white)) : Safe .white (position 0x70000000000000004c050040060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,7),(1,7),none⟩,some (position 0x700000000000000004c050040060600000000006060000000000010000 .white)⟩]) (by decide) (.cons h692 .nil)

theorem step890 (h889 : Safe .white (position 0x70000000000000004c050040060600000000006060000000000010000 .black)) : Safe .white (position 0x70000000000000004c0c0040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(5,4),none⟩,some (position 0x70000000000000004c050040060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h889 .nil)

theorem step891 (h680 : Safe .white (position 0x700000000000000004c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x70000000000000004c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,7),(1,7),none⟩,some (position 0x700000000000000004c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h680 .nil)

theorem step892 (h891 : Safe .white (position 0x70000000000000004c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x70000000000000004c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x70000000000000004c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h891 .nil)

theorem step893 (h683 : Safe .white (position 0x70000000004c050040060600000000006060000000000010000 .white)) (h892 : Safe .white (position 0x70000000000000004c050040060600000000006060000000000010000 .white)) : Safe .white (position 0x700000000000000004c050040060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,7),(2,6),none⟩,some (position 0x70000000004c050040060600000000006060000000000010000 .white)⟩, ⟨⟨(1,7),(0,7),none⟩,some (position 0x70000000000000004c050040060600000000006060000000000010000 .white)⟩]) (by decide) (.cons h683 (.cons h892 .nil))

theorem step894 (h893 : Safe .white (position 0x700000000000000004c050040060600000000006060000000000010000 .black)) : Safe .white (position 0x700000000000000004c0c0040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(5,4),none⟩,some (position 0x700000000000000004c050040060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h893 .nil)

end ChessEarlierStrategy
