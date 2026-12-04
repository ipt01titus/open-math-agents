import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step6694  : Safe .white (position 0x40000c0060600606000000500000000000010070 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6695  : Safe .white (position 0x40000c0060600606000000500000000700010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6696  : Safe .white (position 0x40000c0060600606000000500000007000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6697 (h6694 : Safe .white (position 0x40000c0060600606000000500000000000010070 .white)) (h6695 : Safe .white (position 0x40000c0060600606000000500000000700010000 .white)) (h6696 : Safe .white (position 0x40000c0060600606000000500000007000010000 .white)) : Safe .white (position 0x40000c0060600606000000500000000000010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(1,0),none⟩,some (position 0x40000c0060600606000000500000000000010070 .white)⟩, ⟨⟨(0,0),(0,1),none⟩,some (position 0x40000c0060600606000000500000000700010000 .white)⟩, ⟨⟨(0,0),(1,1),none⟩,some (position 0x40000c0060600606000000500000007000010000 .white)⟩]) (by decide) (.cons h6694 (.cons h6695 (.cons h6696 .nil)))

theorem step6698 (h6697 : Safe .white (position 0x40000c0060600606000000500000000000010007 .black)) : Safe .white (position 0x40000c0560600606000000000000000000010007 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060600606000000500000000000010007 .black)⟩]) (by decide) (.cons h6697 .nil)

theorem step6699  : Safe .white (position 0x40000c0060600606000000500000070000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6700 (h6695 : Safe .white (position 0x40000c0060600606000000500000000700010000 .white)) (h6696 : Safe .white (position 0x40000c0060600606000000500000007000010000 .white)) (h6699 : Safe .white (position 0x40000c0060600606000000500000070000010000 .white)) : Safe .white (position 0x40000c0060600606000000500000000000010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,1),none⟩,some (position 0x40000c0060600606000000500000000700010000 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0x40000c0060600606000000500000007000010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0x40000c0060600606000000500000070000010000 .white)⟩]) (by decide) (.cons h6695 (.cons h6696 (.cons h6699 .nil)))

theorem step6701 (h6700 : Safe .white (position 0x40000c0060600606000000500000000000010070 .black)) : Safe .white (position 0x40000c0560600606000000000000000000010070 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060600606000000500000000000010070 .black)⟩]) (by decide) (.cons h6700 .nil)

theorem step6702 (h6694 : Safe .white (position 0x40000c0060600606000000500000000000010070 .white)) (h6696 : Safe .white (position 0x40000c0060600606000000500000007000010000 .white)) (h6699 : Safe .white (position 0x40000c0060600606000000500000070000010000 .white)) : Safe .white (position 0x40000c0060600606000000500000000000010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,0),none⟩,some (position 0x40000c0060600606000000500000000000010070 .white)⟩, ⟨⟨(2,0),(1,1),none⟩,some (position 0x40000c0060600606000000500000007000010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0x40000c0060600606000000500000070000010000 .white)⟩]) (by decide) (.cons h6694 (.cons h6696 (.cons h6699 .nil)))

theorem step6703 (h6702 : Safe .white (position 0x40000c0060600606000000500000000000010700 .black)) : Safe .white (position 0x40000c0560600606000000000000000000010700 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060600606000000500000000000010700 .black)⟩]) (by decide) (.cons h6702 .nil)

theorem step6704  : Safe .white (position 0x500000000040000c0060600606000000000000000000010007 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6705  : Safe .white (position 0x500000000040000c0060600606000000000000000000010070 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6706  : Safe .white (position 0x500000000040000c0060600606000000000000007000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6707  : Safe .white (position 0x500000000040000c0060600606000000070000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6708  : Safe .white (position 0x500000000040000c0060600606000000700000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6709 (h6704 : Safe .white (position 0x500000000040000c0060600606000000000000000000010007 .white)) (h6705 : Safe .white (position 0x500000000040000c0060600606000000000000000000010070 .white)) (h6706 : Safe .white (position 0x500000000040000c0060600606000000000000007000010000 .white)) (h6707 : Safe .white (position 0x500000000040000c0060600606000000070000000000010000 .white)) (h6708 : Safe .white (position 0x500000000040000c0060600606000000700000000000010000 .white)) : Safe .white (position 0x500000000040000c0060600606000000000000000700010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0x500000000040000c0060600606000000000000000000010007 .white)⟩, ⟨⟨(0,1),(1,0),none⟩,some (position 0x500000000040000c0060600606000000000000000000010070 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0x500000000040000c0060600606000000000000007000010000 .white)⟩, ⟨⟨(0,1),(0,2),none⟩,some (position 0x500000000040000c0060600606000000070000000000010000 .white)⟩, ⟨⟨(0,1),(1,2),none⟩,some (position 0x500000000040000c0060600606000000700000000000010000 .white)⟩]) (by decide) (.cons h6704 (.cons h6705 (.cons h6706 (.cons h6707 (.cons h6708 .nil)))))

theorem step6710 (h6709 : Safe .white (position 0x500000000040000c0060600606000000000000000700010000 .black)) : Safe .white (position 0x40000c0560600606000000000000000700010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,6),none⟩,some (position 0x500000000040000c0060600606000000000000000700010000 .black)⟩]) (by decide) (.cons h6709 .nil)

theorem step6711  : Safe .white (position 0x500000000040000c0060600606000000000000000000010700 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6712  : Safe .white (position 0x500000000040000c0060600606000007000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6713  : Safe .white (position 0x500000000040000c0060600606000070000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6714 (h6705 : Safe .white (position 0x500000000040000c0060600606000000000000000000010070 .white)) (h6711 : Safe .white (position 0x500000000040000c0060600606000000000000000000010700 .white)) (h6706 : Safe .white (position 0x500000000040000c0060600606000000000000007000010000 .white)) (h6708 : Safe .white (position 0x500000000040000c0060600606000000700000000000010000 .white)) (h6712 : Safe .white (position 0x500000000040000c0060600606000007000000000000010000 .white)) (h6713 : Safe .white (position 0x500000000040000c0060600606000070000000000000010000 .white)) : Safe .white (position 0x500000000040000c0060600606000000000000070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x500000000040000c0060600606000000000000000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x500000000040000c0060600606000000000000000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x500000000040000c0060600606000000000000007000010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x500000000040000c0060600606000000700000000000010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x500000000040000c0060600606000007000000000000010000 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x500000000040000c0060600606000070000000000000010000 .white)⟩]) (by decide) (.cons h6705 (.cons h6711 (.cons h6706 (.cons h6708 (.cons h6712 (.cons h6713 .nil))))))

theorem step6715 (h6714 : Safe .white (position 0x500000000040000c0060600606000000000000070000010000 .black)) : Safe .white (position 0x40000c0560600606000000000000070000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,6),none⟩,some (position 0x500000000040000c0060600606000000000000070000010000 .black)⟩]) (by decide) (.cons h6714 .nil)

theorem step6716  : Safe .white (position 0x500000000040000c0060600606000000000000000700010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6717  : Safe .white (position 0x500000000040000c0060600607000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6718  : Safe .white (position 0x500000000040000c0060600676000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6719 (h6716 : Safe .white (position 0x500000000040000c0060600606000000000000000700010000 .white)) (h6706 : Safe .white (position 0x500000000040000c0060600606000000000000007000010000 .white)) (h6708 : Safe .white (position 0x500000000040000c0060600606000000700000000000010000 .white)) (h6717 : Safe .white (position 0x500000000040000c0060600607000000000000000000010000 .white)) (h6718 : Safe .white (position 0x500000000040000c0060600676000000000000000000010000 .white)) : Safe .white (position 0x500000000040000c0060600606000000070000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0x500000000040000c0060600606000000000000000700010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0x500000000040000c0060600606000000000000007000010000 .white)⟩, ⟨⟨(0,2),(1,2),none⟩,some (position 0x500000000040000c0060600606000000700000000000010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0x500000000040000c0060600607000000000000000000010000 .white)⟩, ⟨⟨(0,2),(1,3),none⟩,some (position 0x500000000040000c0060600676000000000000000000010000 .white)⟩]) (by decide) (.cons h6716 (.cons h6706 (.cons h6708 (.cons h6717 (.cons h6718 .nil)))))

theorem step6720 (h6719 : Safe .white (position 0x500000000040000c0060600606000000070000000000010000 .black)) : Safe .white (position 0x40000c0560600606000000070000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,6),none⟩,some (position 0x500000000040000c0060600606000000070000000000010000 .black)⟩]) (by decide) (.cons h6719 .nil)

theorem step6721  : Safe .white (position 0x500000000040000c0060600606000000000000070000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6722  : Safe .white (position 0x500000000040000c0060600706000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6723  : Safe .white (position 0x500000000040000c0060607606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6724 (h6706 : Safe .white (position 0x500000000040000c0060600606000000000000007000010000 .white)) (h6721 : Safe .white (position 0x500000000040000c0060600606000000000000070000010000 .white)) (h6708 : Safe .white (position 0x500000000040000c0060600606000000700000000000010000 .white)) (h6713 : Safe .white (position 0x500000000040000c0060600606000070000000000000010000 .white)) (h6718 : Safe .white (position 0x500000000040000c0060600676000000000000000000010000 .white)) (h6722 : Safe .white (position 0x500000000040000c0060600706000000000000000000010000 .white)) (h6723 : Safe .white (position 0x500000000040000c0060607606000000000000000000010000 .white)) : Safe .white (position 0x500000000040000c0060600606000007000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x500000000040000c0060600606000000000000007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x500000000040000c0060600606000000000000070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x500000000040000c0060600606000000700000000000010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x500000000040000c0060600606000070000000000000010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0x500000000040000c0060600676000000000000000000010000 .white)⟩, ⟨⟨(2,2),(2,3),none⟩,some (position 0x500000000040000c0060600706000000000000000000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x500000000040000c0060607606000000000000000000010000 .white)⟩]) (by decide) (.cons h6706 (.cons h6721 (.cons h6708 (.cons h6713 (.cons h6718 (.cons h6722 (.cons h6723 .nil)))))))

theorem step6725 (h6724 : Safe .white (position 0x500000000040000c0060600606000007000000000000010000 .black)) : Safe .white (position 0x40000c0560600606000007000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,6),none⟩,some (position 0x500000000040000c0060600606000007000000000000010000 .black)⟩]) (by decide) (.cons h6724 .nil)

theorem step6726 (h6698 : Safe .white (position 0x40000c0560600606000000000000000000010007 .white)) (h6701 : Safe .white (position 0x40000c0560600606000000000000000000010070 .white)) (h6703 : Safe .white (position 0x40000c0560600606000000000000000000010700 .white)) (h6710 : Safe .white (position 0x40000c0560600606000000000000000700010000 .white)) (h6715 : Safe .white (position 0x40000c0560600606000000000000070000010000 .white)) (h6720 : Safe .white (position 0x40000c0560600606000000070000000000010000 .white)) (h6725 : Safe .white (position 0x40000c0560600606000007000000000000010000 .white)) : Safe .white (position 0x40000c0560600606000000000000007000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x40000c0560600606000000000000000000010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x40000c0560600606000000000000000000010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x40000c0560600606000000000000000000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x40000c0560600606000000000000000700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x40000c0560600606000000000000070000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x40000c0560600606000000070000000000010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x40000c0560600606000007000000000000010000 .white)⟩]) (by decide) (.cons h6698 (.cons h6701 (.cons h6703 (.cons h6710 (.cons h6715 (.cons h6720 (.cons h6725 .nil)))))))

theorem step6727 (h6726 : Safe .white (position 0x40000c0560600606000000000000007000010000 .black)) : Safe .white (position 0xc0000c0560600606000000000004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x40000c0560600606000000000000007000010000 .black)⟩]) (by decide) (.cons h6726 .nil)

theorem step6728 (h6704 : Safe .white (position 0x500000000040000c0060600606000000000000000000010007 .white)) (h6705 : Safe .white (position 0x500000000040000c0060600606000000000000000000010070 .white)) (h6711 : Safe .white (position 0x500000000040000c0060600606000000000000000000010700 .white)) (h6716 : Safe .white (position 0x500000000040000c0060600606000000000000000700010000 .white)) (h6721 : Safe .white (position 0x500000000040000c0060600606000000000000070000010000 .white)) (h6707 : Safe .white (position 0x500000000040000c0060600606000000070000000000010000 .white)) (h6708 : Safe .white (position 0x500000000040000c0060600606000000700000000000010000 .white)) (h6712 : Safe .white (position 0x500000000040000c0060600606000007000000000000010000 .white)) : Safe .white (position 0x500000000040000c0060600606000000000000007000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x500000000040000c0060600606000000000000000000010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x500000000040000c0060600606000000000000000000010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x500000000040000c0060600606000000000000000000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x500000000040000c0060600606000000000000000700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x500000000040000c0060600606000000000000070000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x500000000040000c0060600606000000070000000000010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x500000000040000c0060600606000000700000000000010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x500000000040000c0060600606000007000000000000010000 .white)⟩]) (by decide) (.cons h6704 (.cons h6705 (.cons h6711 (.cons h6716 (.cons h6721 (.cons h6707 (.cons h6708 (.cons h6712 .nil))))))))

theorem step6729 (h6728 : Safe .white (position 0x500000000040000c0060600606000000000000007000010000 .black)) : Safe .white (position 0x40000c0560600606000000000000007000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,6),none⟩,some (position 0x500000000040000c0060600606000000000000007000010000 .black)⟩]) (by decide) (.cons h6728 .nil)

theorem step6730  : Safe .white (position 0x40000c0060600606000007500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6731  : Safe .white (position 0x40000c0060600606000700500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6732  : Safe .white (position 0x40000c0060600706000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6733  : Safe .white (position 0x40000c0060670606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6734 (h6699 : Safe .white (position 0x40000c0060600606000000500000070000010000 .white)) (h6730 : Safe .white (position 0x40000c0060600606000007500000000000010000 .white)) (h6731 : Safe .white (position 0x40000c0060600606000700500000000000010000 .white)) (h6732 : Safe .white (position 0x40000c0060600706000000500000000000010000 .white)) (h6733 : Safe .white (position 0x40000c0060670606000000500000000000010000 .white)) : Safe .white (position 0x40000c0060600606000070500000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x40000c0060600606000000500000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x40000c0060600606000007500000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x40000c0060600606000700500000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060600706000000500000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x40000c0060670606000000500000000000010000 .white)⟩]) (by decide) (.cons h6699 (.cons h6730 (.cons h6731 (.cons h6732 (.cons h6733 .nil)))))

theorem step6735 (h6734 : Safe .white (position 0x40000c0060600606000070500000000000010000 .black)) : Safe .white (position 0x40000c0560600606000070000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060600606000070500000000000010000 .black)⟩]) (by decide) (.cons h6734 .nil)

theorem step6736 (h6701 : Safe .white (position 0x40000c0560600606000000000000000000010070 .white)) (h6703 : Safe .white (position 0x40000c0560600606000000000000000000010700 .white)) (h6729 : Safe .white (position 0x40000c0560600606000000000000007000010000 .white)) (h6725 : Safe .white (position 0x40000c0560600606000007000000000000010000 .white)) (h6735 : Safe .white (position 0x40000c0560600606000070000000000000010000 .white)) : Safe .white (position 0x40000c0560600606000000000000070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x40000c0560600606000000000000000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x40000c0560600606000000000000000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x40000c0560600606000000000000007000010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x40000c0560600606000007000000000000010000 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x40000c0560600606000070000000000000010000 .white)⟩]) (by decide) (.cons h6701 (.cons h6703 (.cons h6729 (.cons h6725 (.cons h6735 .nil)))))

theorem step6737 (h6736 : Safe .white (position 0x40000c0560600606000000000000070000010000 .black)) : Safe .white (position 0xc0000c0560600606000000000004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x40000c0560600606000000000000070000010000 .black)⟩]) (by decide) (.cons h6736 .nil)

theorem step6738  : Safe .white (position 0xc000050060600606000000000004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6739  : Safe .white (position 0xc000050060600606000000000004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6740  : Safe .white (position 0xc000050060600676000000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6741 (h6738 : Safe .white (position 0xc000050060600606000000000004000700010000 .white)) (h6739 : Safe .white (position 0xc000050060600606000000000004007000010000 .white)) (h6740 : Safe .white (position 0xc000050060600676000000000004000000010000 .white)) : Safe .white (position 0xc000050060600606000000070004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0xc000050060600606000000000004000700010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0xc000050060600606000000000004007000010000 .white)⟩, ⟨⟨(0,2),(1,3),none⟩,some (position 0xc000050060600676000000000004000000010000 .white)⟩]) (by decide) (.cons h6738 (.cons h6739 (.cons h6740 .nil)))

theorem step6742 (h6741 : Safe .white (position 0xc000050060600606000000070004000000010000 .black)) : Safe .white (position 0x5000000000c0000c0060600606000000070004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,some (position 0xc000050060600606000000070004000000010000 .black)⟩]) (by decide) (.cons h6741 .nil)

theorem step6743  : Safe .white (position 0xc000050060600606000000000004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6744  : Safe .white (position 0xc000050060600606000000070004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6745  : Safe .white (position 0xc000050060600606000007000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6746 (h6738 : Safe .white (position 0xc000050060600606000000000004000700010000 .white)) (h6739 : Safe .white (position 0xc000050060600606000000000004007000010000 .white)) (h6743 : Safe .white (position 0xc000050060600606000000000004070000010000 .white)) (h6744 : Safe .white (position 0xc000050060600606000000070004000000010000 .white)) (h6745 : Safe .white (position 0xc000050060600606000007000004000000010000 .white)) (h6740 : Safe .white (position 0xc000050060600676000000000004000000010000 .white)) : Safe .white (position 0xc000050060600606000000700004000000010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0xc000050060600606000000000004000700010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0xc000050060600606000000000004007000010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0xc000050060600606000000000004070000010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0xc000050060600606000000070004000000010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0xc000050060600606000007000004000000010000 .white)⟩, ⟨⟨(1,2),(1,3),none⟩,some (position 0xc000050060600676000000000004000000010000 .white)⟩]) (by decide) (.cons h6738 (.cons h6739 (.cons h6743 (.cons h6744 (.cons h6745 (.cons h6740 .nil))))))

theorem step6747 (h6746 : Safe .white (position 0xc000050060600606000000700004000000010000 .black)) : Safe .white (position 0x5000000000c0000c0060600606000000700004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,some (position 0xc000050060600606000000700004000000010000 .black)⟩]) (by decide) (.cons h6746 .nil)

theorem step6748  : Safe .white (position 0xc000050060607606000000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6749 (h6739 : Safe .white (position 0xc000050060600606000000000004007000010000 .white)) (h6743 : Safe .white (position 0xc000050060600606000000000004070000010000 .white)) (h6740 : Safe .white (position 0xc000050060600676000000000004000000010000 .white)) (h6748 : Safe .white (position 0xc000050060607606000000000004000000010000 .white)) : Safe .white (position 0xc000050060600606000007000004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0xc000050060600606000000000004007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0xc000050060600606000000000004070000010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0xc000050060600676000000000004000000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0xc000050060607606000000000004000000010000 .white)⟩]) (by decide) (.cons h6739 (.cons h6743 (.cons h6740 (.cons h6748 .nil))))

theorem step6750 (h6749 : Safe .white (position 0xc000050060600606000007000004000000010000 .black)) : Safe .white (position 0x5000000000c0000c0060600606000007000004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,some (position 0xc000050060600606000007000004000000010000 .black)⟩]) (by decide) (.cons h6749 .nil)

theorem step6751  : Safe .white (position 0xc000050060600600000000070004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6752  : Safe .white (position 0xc000050060600670000000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6753  : Safe .white (position 0xc000050760600600000000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6754 (h6751 : Safe .white (position 0xc000050060600600000000070004000000010000 .white)) (h6752 : Safe .white (position 0xc000050060600670000000000004000000010000 .white)) (h6753 : Safe .white (position 0xc000050760600600000000000004000000010000 .white)) : Safe .white (position 0xc000050060600607000000000004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0xc000050060600600000000070004000000010000 .white)⟩, ⟨⟨(0,3),(1,3),none⟩,some (position 0xc000050060600670000000000004000000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0xc000050760600600000000000004000000010000 .white)⟩]) (by decide) (.cons h6751 (.cons h6752 (.cons h6753 .nil)))

theorem step6755 (h6754 : Safe .white (position 0xc000050060600607000000000004000000010000 .black)) : Safe .white (position 0x5000000000c0000c0060600607000000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,some (position 0xc000050060600607000000000004000000010000 .black)⟩]) (by decide) (.cons h6754 .nil)

theorem step6756 (h6742 : Safe .white (position 0x5000000000c0000c0060600606000000070004000000010000 .white)) (h6747 : Safe .white (position 0x5000000000c0000c0060600606000000700004000000010000 .white)) (h6750 : Safe .white (position 0x5000000000c0000c0060600606000007000004000000010000 .white)) (h6755 : Safe .white (position 0x5000000000c0000c0060600607000000000004000000010000 .white)) : Safe .white (position 0x5000000000c0000c0060600676000000000004000000010000 .black) :=
  node_sound (es := [⟨⟨(1,3),(0,2),none⟩,some (position 0x5000000000c0000c0060600606000000070004000000010000 .white)⟩, ⟨⟨(1,3),(1,2),none⟩,some (position 0x5000000000c0000c0060600606000000700004000000010000 .white)⟩, ⟨⟨(1,3),(2,2),none⟩,some (position 0x5000000000c0000c0060600606000007000004000000010000 .white)⟩, ⟨⟨(1,3),(0,3),none⟩,some (position 0x5000000000c0000c0060600607000000000004000000010000 .white)⟩]) (by decide) (.cons h6742 (.cons h6747 (.cons h6750 (.cons h6755 .nil))))

theorem step6757 (h6756 : Safe .white (position 0x5000000000c0000c0060600676000000000004000000010000 .black)) : Safe .white (position 0xc0000c0560600676000000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,6),none⟩,some (position 0x5000000000c0000c0060600676000000000004000000010000 .black)⟩]) (by decide) (.cons h6756 .nil)

theorem step6758  : Safe .white (position 0x40000c0060600606000070500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6759  : Safe .white (position 0x40000c0060700606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6760 (h6758 : Safe .white (position 0x40000c0060600606000070500000000000010000 .white)) (h6733 : Safe .white (position 0x40000c0060670606000000500000000000010000 .white)) (h6759 : Safe .white (position 0x40000c0060700606000000500000000000010000 .white)) : Safe .white (position 0x40000c0060600606000700500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0060600606000070500000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0060670606000000500000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x40000c0060700606000000500000000000010000 .white)⟩]) (by decide) (.cons h6758 (.cons h6733 (.cons h6759 .nil)))

theorem step6761 (h6760 : Safe .white (position 0x40000c0060600606000700500000000000010000 .black)) : Safe .white (position 0x40000c0560600606000700000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060600606000700500000000000010000 .black)⟩]) (by decide) (.cons h6760 .nil)

theorem step6762  : Safe .white (position 0x40700c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6763 (h6758 : Safe .white (position 0x40000c0060600606000070500000000000010000 .white)) (h6731 : Safe .white (position 0x40000c0060600606000700500000000000010000 .white)) (h6759 : Safe .white (position 0x40000c0060700606000000500000000000010000 .white)) (h6762 : Safe .white (position 0x40700c0060600606000000500000000000010000 .white)) : Safe .white (position 0x40000c0060670606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0060600606000070500000000000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0060600606000700500000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0060700606000000500000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0060600606000000500000000000010000 .white)⟩]) (by decide) (.cons h6758 (.cons h6731 (.cons h6759 (.cons h6762 .nil))))

theorem step6764 (h6763 : Safe .white (position 0x40000c0060670606000000500000000000010000 .black)) : Safe .white (position 0x40000c0560670606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060670606000000500000000000010000 .black)⟩]) (by decide) (.cons h6763 .nil)

theorem step6765 (h6725 : Safe .white (position 0x40000c0560600606000007000000000000010000 .white)) (h6735 : Safe .white (position 0x40000c0560600606000070000000000000010000 .white)) (h6761 : Safe .white (position 0x40000c0560600606000700000000000000010000 .white)) (h6764 : Safe .white (position 0x40000c0560670606000000000000000000010000 .white)) : Safe .white (position 0x40000c0560607606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(2,2),none⟩,some (position 0x40000c0560600606000007000000000000010000 .white)⟩, ⟨⟨(3,3),(3,2),none⟩,some (position 0x40000c0560600606000070000000000000010000 .white)⟩, ⟨⟨(3,3),(4,2),none⟩,some (position 0x40000c0560600606000700000000000000010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0x40000c0560670606000000000000000000010000 .white)⟩]) (by decide) (.cons h6725 (.cons h6735 (.cons h6761 (.cons h6764 .nil))))

theorem step6766 (h6765 : Safe .white (position 0x40000c0560607606000000000000000000010000 .black)) : Safe .white (position 0xc0000c0560607606000000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x40000c0560607606000000000000000000010000 .black)⟩]) (by decide) (.cons h6765 .nil)

theorem step6767 (h6727 : Safe .white (position 0xc0000c0560600606000000000004007000010000 .white)) (h6737 : Safe .white (position 0xc0000c0560600606000000000004070000010000 .white)) (h6757 : Safe .white (position 0xc0000c0560600676000000000004000000010000 .white)) (h6766 : Safe .white (position 0xc0000c0560607606000000000004000000010000 .white)) : Safe .white (position 0xc0000c0560600606000007000004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0xc0000c0560600606000000000004007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0xc0000c0560600606000000000004070000010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0xc0000c0560600676000000000004000000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0xc0000c0560607606000000000004000000010000 .white)⟩]) (by decide) (.cons h6727 (.cons h6737 (.cons h6757 (.cons h6766 .nil))))

theorem step6768 (h6767 : Safe .white (position 0xc0000c0560600606000007000004000000010000 .black)) : Safe .white (position 0xc0000c0c60600606000007500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0xc0000c0560600606000007000004000000010000 .black)⟩]) (by decide) (.cons h6767 .nil)

theorem step6769  : Safe .white (position 0x50000000004000000c60600606000000000000000000010070 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6770  : Safe .white (position 0x50000000004000000c60600606000000000000000000010700 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6771  : Safe .white (position 0x50000000004000000c60600606000000000000007000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6772  : Safe .white (position 0x50000000004000000c60600606000000700000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6773  : Safe .white (position 0x50000000004000000c60600606000007000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6774  : Safe .white (position 0x50000000004000000c60600606000070000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6775 (h6769 : Safe .white (position 0x50000000004000000c60600606000000000000000000010070 .white)) (h6770 : Safe .white (position 0x50000000004000000c60600606000000000000000000010700 .white)) (h6771 : Safe .white (position 0x50000000004000000c60600606000000000000007000010000 .white)) (h6772 : Safe .white (position 0x50000000004000000c60600606000000700000000000010000 .white)) (h6773 : Safe .white (position 0x50000000004000000c60600606000007000000000000010000 .white)) (h6774 : Safe .white (position 0x50000000004000000c60600606000070000000000000010000 .white)) : Safe .white (position 0x50000000004000000c60600606000000000000070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x50000000004000000c60600606000000000000000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x50000000004000000c60600606000000000000000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x50000000004000000c60600606000000000000007000010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x50000000004000000c60600606000000700000000000010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x50000000004000000c60600606000007000000000000010000 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x50000000004000000c60600606000070000000000000010000 .white)⟩]) (by decide) (.cons h6769 (.cons h6770 (.cons h6771 (.cons h6772 (.cons h6773 (.cons h6774 .nil))))))

theorem step6776 (h6775 : Safe .white (position 0x50000000004000000c60600606000000000000070000010000 .black)) : Safe .white (position 0x4000050c60600606000000000000070000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,6),none⟩,some (position 0x50000000004000000c60600606000000000000070000010000 .black)⟩]) (by decide) (.cons h6775 .nil)

theorem step6777  : Safe .white (position 0x50000000004000000c60600606000000000000070000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6778  : Safe .white (position 0x50000000004000000c60600676000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6779  : Safe .white (position 0x50000000004000000c60600706000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6780  : Safe .white (position 0x50000000004000000c60607606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6781 (h6771 : Safe .white (position 0x50000000004000000c60600606000000000000007000010000 .white)) (h6777 : Safe .white (position 0x50000000004000000c60600606000000000000070000010000 .white)) (h6772 : Safe .white (position 0x50000000004000000c60600606000000700000000000010000 .white)) (h6774 : Safe .white (position 0x50000000004000000c60600606000070000000000000010000 .white)) (h6778 : Safe .white (position 0x50000000004000000c60600676000000000000000000010000 .white)) (h6779 : Safe .white (position 0x50000000004000000c60600706000000000000000000010000 .white)) (h6780 : Safe .white (position 0x50000000004000000c60607606000000000000000000010000 .white)) : Safe .white (position 0x50000000004000000c60600606000007000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x50000000004000000c60600606000000000000007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x50000000004000000c60600606000000000000070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x50000000004000000c60600606000000700000000000010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x50000000004000000c60600606000070000000000000010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0x50000000004000000c60600676000000000000000000010000 .white)⟩, ⟨⟨(2,2),(2,3),none⟩,some (position 0x50000000004000000c60600706000000000000000000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x50000000004000000c60607606000000000000000000010000 .white)⟩]) (by decide) (.cons h6771 (.cons h6777 (.cons h6772 (.cons h6774 (.cons h6778 (.cons h6779 (.cons h6780 .nil)))))))

theorem step6782 (h6781 : Safe .white (position 0x50000000004000000c60600606000007000000000000010000 .black)) : Safe .white (position 0x4000050c60600606000007000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,6),none⟩,some (position 0x50000000004000000c60600606000007000000000000010000 .black)⟩]) (by decide) (.cons h6781 .nil)

theorem step6783  : Safe .white (position 0x4000000c60600606000070500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6784  : Safe .white (position 0x4000000c60670606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6785  : Safe .white (position 0x4000000c60700606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6786 (h6783 : Safe .white (position 0x4000000c60600606000070500000000000010000 .white)) (h6784 : Safe .white (position 0x4000000c60670606000000500000000000010000 .white)) (h6785 : Safe .white (position 0x4000000c60700606000000500000000000010000 .white)) : Safe .white (position 0x4000000c60600606000700500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4000000c60600606000070500000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x4000000c60670606000000500000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4000000c60700606000000500000000000010000 .white)⟩]) (by decide) (.cons h6783 (.cons h6784 (.cons h6785 .nil)))

theorem step6787 (h6786 : Safe .white (position 0x4000000c60600606000700500000000000010000 .black)) : Safe .white (position 0x4000050c60600606000700000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4000000c60600606000700500000000000010000 .black)⟩]) (by decide) (.cons h6786 .nil)

theorem step6788  : Safe .white (position 0x50000000004000000c60600006000000700000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6789  : Safe .white (position 0x50000000004000000c60600006000007000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6790  : Safe .white (position 0x50000000004000000c60600006000070000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6791  : Safe .white (position 0x50000000004000000c60600076000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6792  : Safe .white (position 0x50000000004000000c60607006000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6793  : Safe .white (position 0x50000000004000700c60600006000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6794 (h6788 : Safe .white (position 0x50000000004000000c60600006000000700000000000010000 .white)) (h6789 : Safe .white (position 0x50000000004000000c60600006000007000000000000010000 .white)) (h6790 : Safe .white (position 0x50000000004000000c60600006000070000000000000010000 .white)) (h6791 : Safe .white (position 0x50000000004000000c60600076000000000000000000010000 .white)) (h6792 : Safe .white (position 0x50000000004000000c60607006000000000000000000010000 .white)) (h6793 : Safe .white (position 0x50000000004000700c60600006000000000000000000010000 .white)) : Safe .white (position 0x50000000004000000c60600706000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(1,2),none⟩,some (position 0x50000000004000000c60600006000000700000000000010000 .white)⟩, ⟨⟨(2,3),(2,2),none⟩,some (position 0x50000000004000000c60600006000007000000000000010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0x50000000004000000c60600006000070000000000000010000 .white)⟩, ⟨⟨(2,3),(1,3),none⟩,some (position 0x50000000004000000c60600076000000000000000000010000 .white)⟩, ⟨⟨(2,3),(3,3),none⟩,some (position 0x50000000004000000c60607006000000000000000000010000 .white)⟩, ⟨⟨(2,3),(3,4),none⟩,some (position 0x50000000004000700c60600006000000000000000000010000 .white)⟩]) (by decide) (.cons h6788 (.cons h6789 (.cons h6790 (.cons h6791 (.cons h6792 (.cons h6793 .nil))))))

theorem step6795 (h6794 : Safe .white (position 0x50000000004000000c60600706000000000000000000010000 .black)) : Safe .white (position 0x4000050c60600706000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,6),none⟩,some (position 0x50000000004000000c60600706000000000000000000010000 .black)⟩]) (by decide) (.cons h6794 .nil)

theorem step6796  : Safe .white (position 0x4000000c60600606000007500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6797  : Safe .white (position 0x4000000c60600606000700500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6798 (h6796 : Safe .white (position 0x4000000c60600606000007500000000000010000 .white)) (h6783 : Safe .white (position 0x4000000c60600606000070500000000000010000 .white)) (h6797 : Safe .white (position 0x4000000c60600606000700500000000000010000 .white)) (h1093 : Safe .white (position 0x4000000c60600706000000500000000000010000 .white)) (h6784 : Safe .white (position 0x4000000c60670606000000500000000000010000 .white)) : Safe .white (position 0x4000000c60607606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(2,2),none⟩,some (position 0x4000000c60600606000007500000000000010000 .white)⟩, ⟨⟨(3,3),(3,2),none⟩,some (position 0x4000000c60600606000070500000000000010000 .white)⟩, ⟨⟨(3,3),(4,2),none⟩,some (position 0x4000000c60600606000700500000000000010000 .white)⟩, ⟨⟨(3,3),(2,3),none⟩,some (position 0x4000000c60600706000000500000000000010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0x4000000c60670606000000500000000000010000 .white)⟩]) (by decide) (.cons h6796 (.cons h6783 (.cons h6797 (.cons h1093 (.cons h6784 .nil)))))

theorem step6799 (h6798 : Safe .white (position 0x4000000c60607606000000500000000000010000 .black)) : Safe .white (position 0x4000050c60607606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4000000c60607606000000500000000000010000 .black)⟩]) (by decide) (.cons h6798 .nil)

theorem step6800 (h6776 : Safe .white (position 0x4000050c60600606000000000000070000010000 .white)) (h6782 : Safe .white (position 0x4000050c60600606000007000000000000010000 .white)) (h6787 : Safe .white (position 0x4000050c60600606000700000000000000010000 .white)) (h6795 : Safe .white (position 0x4000050c60600706000000000000000000010000 .white)) (h6799 : Safe .white (position 0x4000050c60607606000000000000000000010000 .white)) : Safe .white (position 0x4000050c60600606000070000000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x4000050c60600606000000000000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x4000050c60600606000007000000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x4000050c60600606000700000000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x4000050c60600706000000000000000000010000 .white)⟩, ⟨⟨(3,2),(3,3),none⟩,some (position 0x4000050c60607606000000000000000000010000 .white)⟩]) (by decide) (.cons h6776 (.cons h6782 (.cons h6787 (.cons h6795 (.cons h6799 .nil)))))

theorem step6801 (h6800 : Safe .white (position 0x4000050c60600606000070000000000000010000 .black)) : Safe .white (position 0x40000c0c60600606000070500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4000050c60600606000070000000000000010000 .black)⟩]) (by decide) (.cons h6800 .nil)

theorem step6802  : Safe .white (position 0x4000000c60000606000700500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6803  : Safe .white (position 0x4000000c60000606070000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6804  : Safe .white (position 0x4000000c60070606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6805  : Safe .white (position 0x4007000c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6806  : Safe .white (position 0x4070000c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6807 (h6802 : Safe .white (position 0x4000000c60000606000700500000000000010000 .white)) (h6803 : Safe .white (position 0x4000000c60000606070000500000000000010000 .white)) (h6804 : Safe .white (position 0x4000000c60070606000000500000000000010000 .white)) (h6805 : Safe .white (position 0x4007000c60000606000000500000000000010000 .white)) (h6806 : Safe .white (position 0x4070000c60000606000000500000000000010000 .white)) : Safe .white (position 0x4000000c60700606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x4000000c60000606000700500000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x4000000c60000606070000500000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x4000000c60070606000000500000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x4007000c60000606000000500000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x4070000c60000606000000500000000000010000 .white)⟩]) (by decide) (.cons h6802 (.cons h6803 (.cons h6804 (.cons h6805 (.cons h6806 .nil)))))

theorem step6808 (h6807 : Safe .white (position 0x4000000c60700606000000500000000000010000 .black)) : Safe .white (position 0x4000050c60700606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4000000c60700606000000500000000000010000 .black)⟩]) (by decide) (.cons h6807 .nil)

theorem step6809  : Safe .white (position 0x700004000000c60600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6810  : Safe .white (position 0x7000004000000c60600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6811 (h6784 : Safe .white (position 0x4000000c60670606000000500000000000010000 .white)) (h6785 : Safe .white (position 0x4000000c60700606000000500000000000010000 .white)) (h6809 : Safe .white (position 0x700004000000c60600606000000500000000000010000 .white)) (h6810 : Safe .white (position 0x7000004000000c60600606000000500000000000010000 .white)) : Safe .white (position 0x4070000c60600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4000000c60670606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4000000c60700606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700004000000c60600606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000004000000c60600606000000500000000000010000 .white)⟩]) (by decide) (.cons h6784 (.cons h6785 (.cons h6809 (.cons h6810 .nil))))

theorem step6812 (h6811 : Safe .white (position 0x4070000c60600606000000500000000000010000 .black)) : Safe .white (position 0x4070050c60600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4070000c60600606000000500000000000010000 .black)⟩]) (by decide) (.cons h6811 .nil)

theorem step6813 (h6787 : Safe .white (position 0x4000050c60600606000700000000000000010000 .white)) (h6799 : Safe .white (position 0x4000050c60607606000000000000000000010000 .white)) (h6808 : Safe .white (position 0x4000050c60700606000000000000000000010000 .white)) (h6812 : Safe .white (position 0x4070050c60600606000000000000000000010000 .white)) : Safe .white (position 0x4000050c60670606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x4000050c60600606000700000000000000010000 .white)⟩, ⟨⟨(4,3),(3,3),none⟩,some (position 0x4000050c60607606000000000000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x4000050c60700606000000000000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x4070050c60600606000000000000000000010000 .white)⟩]) (by decide) (.cons h6787 (.cons h6799 (.cons h6808 (.cons h6812 .nil))))

end ChessBareStrategy
