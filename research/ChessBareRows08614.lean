import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step8614  : Safe .white (position 0x4000000c60000006000006500000000070010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8615 (h8613 : Safe .white (position 0x4000000c60000006000006500000000007010000 .white)) (h8614 : Safe .white (position 0x4000000c60000006000006500000000070010000 .white)) (h8590 : Safe .white (position 0x4000000c60000006000006507000000000010000 .white)) (h8575 : Safe .white (position 0x4000000c60000006070006500000000000010000 .white)) (h8591 : Safe .white (position 0x4000000c60000006700006500000000000010000 .white)) : Safe .white (position 0x4000000c60000006000006500700000000010000 .black) :=
  node_sound (es := [⟨⟨(6,1),(6,0),none⟩,some (position 0x4000000c60000006000006500000000007010000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x4000000c60000006000006500000000070010000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x4000000c60000006000006507000000000010000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x4000000c60000006070006500000000000010000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x4000000c60000006700006500000000000010000 .white)⟩]) (by decide) (.cons h8613 (.cons h8614 (.cons h8590 (.cons h8575 (.cons h8591 .nil)))))

theorem step8616 (h8615 : Safe .white (position 0x4000000c60000006000006500700000000010000 .black)) : Safe .white (position 0x4000050c60000006000006000700000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4000000c60000006000006500700000000010000 .black)⟩]) (by decide) (.cons h8615 .nil)

theorem step8617 (h8613 : Safe .white (position 0x4000000c60000006000006500000000007010000 .white)) (h8614 : Safe .white (position 0x4000000c60000006000006500000000070010000 .white)) (h8589 : Safe .white (position 0x4000000c60000006000006500700000000010000 .white)) (h8575 : Safe .white (position 0x4000000c60000006070006500000000000010000 .white)) (h8591 : Safe .white (position 0x4000000c60000006700006500000000000010000 .white)) : Safe .white (position 0x4000000c60000006000006507000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x4000000c60000006000006500000000007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x4000000c60000006000006500000000070010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x4000000c60000006000006500700000000010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x4000000c60000006070006500000000000010000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x4000000c60000006700006500000000000010000 .white)⟩]) (by decide) (.cons h8613 (.cons h8614 (.cons h8589 (.cons h8575 (.cons h8591 .nil)))))

theorem step8618 (h8617 : Safe .white (position 0x4000000c60000006000006507000000000010000 .black)) : Safe .white (position 0x4000050c60000006000006007000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4000000c60000006000006507000000000010000 .black)⟩]) (by decide) (.cons h8617 .nil)

theorem step8619 (h8589 : Safe .white (position 0x4000000c60000006000006500700000000010000 .white)) (h8590 : Safe .white (position 0x4000000c60000006000006507000000000010000 .white)) (h8575 : Safe .white (position 0x4000000c60000006070006500000000000010000 .white)) (h4911 : Safe .white (position 0x4000000c70000006000006500000000000010000 .white)) : Safe .white (position 0x4000000c60000006700006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x4000000c60000006000006500700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x4000000c60000006000006507000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x4000000c60000006070006500000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x4000000c70000006000006500000000000010000 .white)⟩]) (by decide) (.cons h8589 (.cons h8590 (.cons h8575 (.cons h4911 .nil))))

theorem step8620 (h8619 : Safe .white (position 0x4000000c60000006700006500000000000010000 .black)) : Safe .white (position 0x4000050c60000006700006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4000000c60000006700006500000000000010000 .black)⟩]) (by decide) (.cons h8619 .nil)

theorem step8621  : Safe .white (position 0x4000000c00000006070006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8622  : Safe .white (position 0x4000000c00000006700006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8623 (h8621 : Safe .white (position 0x4000000c00000006070006500000000000010000 .white)) (h8622 : Safe .white (position 0x4000000c00000006700006500000000000010000 .white)) (h4769 : Safe .white (position 0x4700000c00000006000006500000000000010000 .white)) (h4913 : Safe .white (position 0x7000000c00000006000006500000000000010000 .white)) : Safe .white (position 0x4000000c70000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x4000000c00000006070006500000000000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0x4000000c00000006700006500000000000010000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x4700000c00000006000006500000000000010000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x7000000c00000006000006500000000000010000 .white)⟩]) (by decide) (.cons h8621 (.cons h8622 (.cons h4769 (.cons h4913 .nil))))

theorem step8624 (h8623 : Safe .white (position 0x4000000c70000006000006500000000000010000 .black)) : Safe .white (position 0x4000050c70000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4000000c70000006000006500000000000010000 .black)⟩]) (by decide) (.cons h8623 .nil)

theorem step8625 (h8616 : Safe .white (position 0x4000050c60000006000006000700000000010000 .white)) (h8618 : Safe .white (position 0x4000050c60000006000006007000000000010000 .white)) (h8620 : Safe .white (position 0x4000050c60000006700006000000000000010000 .white)) (h8580 : Safe .white (position 0x4000050c60700006000006000000000000010000 .white)) (h8624 : Safe .white (position 0x4000050c70000006000006000000000000010000 .white)) : Safe .white (position 0x4000050c60000006070006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x4000050c60000006000006000700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x4000050c60000006000006007000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x4000050c60000006700006000000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x4000050c60700006000006000000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x4000050c70000006000006000000000000010000 .white)⟩]) (by decide) (.cons h8616 (.cons h8618 (.cons h8620 (.cons h8580 (.cons h8624 .nil)))))

theorem step8626 (h8625 : Safe .white (position 0x4000050c60000006070006000000000000010000 .black)) : Safe .white (position 0x40000c0c60000006070006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4000050c60000006070006000000000000010000 .black)⟩]) (by decide) (.cons h8625 .nil)

theorem step8627  : Safe .white (position 0x4000000c60000706000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8628  : Safe .white (position 0x7004000000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8629 (h8627 : Safe .white (position 0x4000000c60000706000006500000000000010000 .white)) (h8576 : Safe .white (position 0x4000000c60070006000006500000000000010000 .white)) (h8577 : Safe .white (position 0x4007000c60000006000006500000000000010000 .white)) (h8628 : Safe .white (position 0x7004000000c60000006000006500000000000010000 .white)) (h8595 : Safe .white (position 0x70004000000c60000006000006500000000000010000 .white)) (h8596 : Safe .white (position 0x700004000000c60000006000006500000000000010000 .white)) : Safe .white (position 0x4000700c60000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x4000000c60000706000006500000000000010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0x4000000c60070006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x4007000c60000006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x7004000000c60000006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x70004000000c60000006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x700004000000c60000006000006500000000000010000 .white)⟩]) (by decide) (.cons h8627 (.cons h8576 (.cons h8577 (.cons h8628 (.cons h8595 (.cons h8596 .nil))))))

theorem step8630 (h8629 : Safe .white (position 0x4000700c60000006000006500000000000010000 .black)) : Safe .white (position 0x4000750c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4000700c60000006000006500000000000010000 .black)⟩]) (by decide) (.cons h8629 .nil)

theorem step8631 (h8588 : Safe .white (position 0x4000050c60000006000706000000000000010000 .white)) (h8580 : Safe .white (position 0x4000050c60700006000006000000000000010000 .white)) (h8630 : Safe .white (position 0x4000750c60000006000006000000000000010000 .white)) (h8599 : Safe .white (position 0x4007050c60000006000006000000000000010000 .white)) (h8601 : Safe .white (position 0x4070050c60000006000006000000000000010000 .white)) : Safe .white (position 0x4000050c60070006000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x4000050c60000006000706000000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x4000050c60700006000006000000000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x4000750c60000006000006000000000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x4007050c60000006000006000000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x4070050c60000006000006000000000000010000 .white)⟩]) (by decide) (.cons h8588 (.cons h8580 (.cons h8630 (.cons h8599 (.cons h8601 .nil)))))

theorem step8632 (h8631 : Safe .white (position 0x4000050c60070006000006000000000000010000 .black)) : Safe .white (position 0x40000c0c60070006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4000050c60070006000006000000000000010000 .black)⟩]) (by decide) (.cons h8631 .nil)

theorem step8633  : Safe .white (position 0x50000000004000700c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8634  : Safe .white (position 0x50000000004007000c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8635  : Safe .white (position 0x50000007004000000c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8636  : Safe .white (position 0x50000700004000000c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8637  : Safe .white (position 0x750000000004000000c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8638  : Safe .white (position 0x7050000000004000000c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8639  : Safe .white (position 0x70050000000004000000c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8640 (h8633 : Safe .white (position 0x50000000004000700c60000006000006000000000000010000 .white)) (h8634 : Safe .white (position 0x50000000004007000c60000006000006000000000000010000 .white)) (h8635 : Safe .white (position 0x50000007004000000c60000006000006000000000000010000 .white)) (h8636 : Safe .white (position 0x50000700004000000c60000006000006000000000000010000 .white)) (h8637 : Safe .white (position 0x750000000004000000c60000006000006000000000000010000 .white)) (h8638 : Safe .white (position 0x7050000000004000000c60000006000006000000000000010000 .white)) (h8639 : Safe .white (position 0x70050000000004000000c60000006000006000000000000010000 .white)) : Safe .white (position 0x50000070004000000c60000006000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x50000000004000700c60000006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(4,4),none⟩,some (position 0x50000000004007000c60000006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x50000007004000000c60000006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x50000700004000000c60000006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x750000000004000000c60000006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x7050000000004000000c60000006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x70050000000004000000c60000006000006000000000000010000 .white)⟩]) (by decide) (.cons h8633 (.cons h8634 (.cons h8635 (.cons h8636 (.cons h8637 (.cons h8638 (.cons h8639 .nil)))))))

theorem step8641 (h8640 : Safe .white (position 0x50000070004000000c60000006000006000000000000010000 .black)) : Safe .white (position 0x70004000050c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,6),none⟩,some (position 0x50000070004000000c60000006000006000000000000010000 .black)⟩]) (by decide) (.cons h8640 .nil)

theorem step8642  : Safe .white (position 0x70000000000004000000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8643  : Safe .white (position 0x7000000000000004000000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8644 (h8577 : Safe .white (position 0x4007000c60000006000006500000000000010000 .white)) (h8578 : Safe .white (position 0x4070000c60000006000006500000000000010000 .white)) (h8596 : Safe .white (position 0x700004000000c60000006000006500000000000010000 .white)) (h8642 : Safe .white (position 0x70000000000004000000c60000006000006500000000000010000 .white)) (h8643 : Safe .white (position 0x7000000000000004000000c60000006000006500000000000010000 .white)) : Safe .white (position 0x7000004000000c60000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(4,4),none⟩,some (position 0x4007000c60000006000006500000000000010000 .white)⟩, ⟨⟨(5,5),(5,4),none⟩,some (position 0x4070000c60000006000006500000000000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x700004000000c60000006000006500000000000010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x70000000000004000000c60000006000006500000000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x7000000000000004000000c60000006000006500000000000010000 .white)⟩]) (by decide) (.cons h8577 (.cons h8578 (.cons h8596 (.cons h8642 (.cons h8643 .nil)))))

theorem step8645 (h8644 : Safe .white (position 0x7000004000000c60000006000006500000000000010000 .black)) : Safe .white (position 0x7000004000050c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x7000004000000c60000006000006500000000000010000 .black)⟩]) (by decide) (.cons h8644 .nil)

theorem step8646 (h8580 : Safe .white (position 0x4000050c60700006000006000000000000010000 .white)) (h8630 : Safe .white (position 0x4000750c60000006000006000000000000010000 .white)) (h8601 : Safe .white (position 0x4070050c60000006000006000000000000010000 .white)) (h8641 : Safe .white (position 0x70004000050c60000006000006000000000000010000 .white)) (h8645 : Safe .white (position 0x7000004000050c60000006000006000000000000010000 .white)) : Safe .white (position 0x4007050c60000006000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(5,3),none⟩,some (position 0x4000050c60700006000006000000000000010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x4000750c60000006000006000000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x4070050c60000006000006000000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x70004000050c60000006000006000000000000010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x7000004000050c60000006000006000000000000010000 .white)⟩]) (by decide) (.cons h8580 (.cons h8630 (.cons h8601 (.cons h8641 (.cons h8645 .nil)))))

theorem step8647 (h8646 : Safe .white (position 0x4007050c60000006000006000000000000010000 .black)) : Safe .white (position 0x40070c0c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4007050c60000006000006000000000000010000 .black)⟩]) (by decide) (.cons h8646 .nil)

theorem step8648 (h8580 : Safe .white (position 0x4000050c60700006000006000000000000010000 .white)) (h8599 : Safe .white (position 0x4007050c60000006000006000000000000010000 .white)) (h8645 : Safe .white (position 0x7000004000050c60000006000006000000000000010000 .white)) : Safe .white (position 0x4070050c60000006000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(5,3),none⟩,some (position 0x4000050c60700006000006000000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x4007050c60000006000006000000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000004000050c60000006000006000000000000010000 .white)⟩]) (by decide) (.cons h8580 (.cons h8599 (.cons h8645 .nil)))

theorem step8649 (h8648 : Safe .white (position 0x4070050c60000006000006000000000000010000 .black)) : Safe .white (position 0x40700c0c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4070050c60000006000006000000000000010000 .black)⟩]) (by decide) (.cons h8648 .nil)

theorem step8650  : Safe .white (position 0x4000000560000c06000706000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8651  : Safe .white (position 0x4000000560000c06070006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8652  : Safe .white (position 0x4000000560070c06000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8653  : Safe .white (position 0x4007000560000c06000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8654  : Safe .white (position 0x4070000560000c06000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8655 (h8650 : Safe .white (position 0x4000000560000c06000706000000000000010000 .white)) (h8651 : Safe .white (position 0x4000000560000c06070006000000000000010000 .white)) (h8652 : Safe .white (position 0x4000000560070c06000006000000000000010000 .white)) (h8653 : Safe .white (position 0x4007000560000c06000006000000000000010000 .white)) (h8654 : Safe .white (position 0x4070000560000c06000006000000000000010000 .white)) : Safe .white (position 0x4000000560700c06000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x4000000560000c06000706000000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x4000000560000c06070006000000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x4000000560070c06000006000000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x4007000560000c06000006000000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x4070000560000c06000006000000000000010000 .white)⟩]) (by decide) (.cons h8650 (.cons h8651 (.cons h8652 (.cons h8653 (.cons h8654 .nil)))))

theorem step8656 (h8655 : Safe .white (position 0x4000000560700c06000006000000000000010000 .black)) : Safe .white (position 0x4000000c60700c06000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x4000000560700c06000006000000000000010000 .black)⟩]) (by decide) (.cons h8655 .nil)

theorem step8657 (h8612 : Safe .white (position 0x40000c0c60000006000706500000000000010000 .white)) (h8626 : Safe .white (position 0x40000c0c60000006070006500000000000010000 .white)) (h8632 : Safe .white (position 0x40000c0c60070006000006500000000000010000 .white)) (h8647 : Safe .white (position 0x40070c0c60000006000006500000000000010000 .white)) (h8649 : Safe .white (position 0x40700c0c60000006000006500000000000010000 .white)) (h8656 : Safe .white (position 0x4000000c60700c06000006500000000000010000 .white)) : Safe .white (position 0x40000c0c60700006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x40000c0c60000006000706500000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x40000c0c60000006070006500000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x40000c0c60070006000006500000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x40070c0c60000006000006500000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x40700c0c60000006000006500000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000c60700c06000006500000000000010000 .white)⟩]) (by decide) (.cons h8612 (.cons h8626 (.cons h8632 (.cons h8647 (.cons h8649 (.cons h8656 .nil))))))

theorem step8658 (h8657 : Safe .white (position 0x40000c0c60700006000006500000000000010000 .black)) : Safe .white (position 0x40000c0c60700006000006000000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x40000c0c60700006000006500000000000010000 .black)⟩]) (by decide) (.cons h8657 .nil)

theorem step8659  : Safe .white (position 0x500000000040000c0060600006000000000000007000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8660  : Safe .white (position 0x500000000040000c0060600006000000000000070000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8661  : Safe .white (position 0x500000000040000c0060600006000000700000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8662  : Safe .white (position 0x500000000040000c0060600006000070000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8663  : Safe .white (position 0x500000000040000c0060600076000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8664  : Safe .white (position 0x500000000040000c0060607006000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8665  : Safe .white (position 0x4000000560600c06000000000000007000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8666  : Safe .white (position 0x4000000560600c06000000000000070000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8667  : Safe .white (position 0x4000000560600c06000070000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8668  : Safe .white (position 0x4000000560600c76000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8669  : Safe .white (position 0x4000000560607c06000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8670 (h8665 : Safe .white (position 0x4000000560600c06000000000000007000010000 .white)) (h8666 : Safe .white (position 0x4000000560600c06000000000000070000010000 .white)) (h8667 : Safe .white (position 0x4000000560600c06000070000000000000010000 .white)) (h8668 : Safe .white (position 0x4000000560600c76000000000000000000010000 .white)) (h8669 : Safe .white (position 0x4000000560607c06000000000000000000010000 .white)) : Safe .white (position 0x4000000560600c06000007000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x4000000560600c06000000000000007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x4000000560600c06000000000000070000010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x4000000560600c06000070000000000000010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0x4000000560600c76000000000000000000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x4000000560607c06000000000000000000010000 .white)⟩]) (by decide) (.cons h8665 (.cons h8666 (.cons h8667 (.cons h8668 (.cons h8669 .nil)))))

theorem step8671 (h8670 : Safe .white (position 0x4000000560600c06000007000000000000010000 .black)) : Safe .white (position 0x50000000004000000060600c06000007000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,some (position 0x4000000560600c06000007000000000000010000 .black)⟩]) (by decide) (.cons h8670 .nil)

theorem step8672 (h8659 : Safe .white (position 0x500000000040000c0060600006000000000000007000010000 .white)) (h8660 : Safe .white (position 0x500000000040000c0060600006000000000000070000010000 .white)) (h8661 : Safe .white (position 0x500000000040000c0060600006000000700000000000010000 .white)) (h8662 : Safe .white (position 0x500000000040000c0060600006000070000000000000010000 .white)) (h8663 : Safe .white (position 0x500000000040000c0060600076000000000000000000010000 .white)) (h6722 : Safe .white (position 0x500000000040000c0060600706000000000000000000010000 .white)) (h8664 : Safe .white (position 0x500000000040000c0060607006000000000000000000010000 .white)) (h8671 : Safe .white (position 0x50000000004000000060600c06000007000000000000010000 .white)) : Safe .white (position 0x500000000040000c0060600006000007000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x500000000040000c0060600006000000000000007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x500000000040000c0060600006000000000000070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x500000000040000c0060600006000000700000000000010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x500000000040000c0060600006000070000000000000010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0x500000000040000c0060600076000000000000000000010000 .white)⟩, ⟨⟨(2,2),(2,3),none⟩,some (position 0x500000000040000c0060600706000000000000000000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x500000000040000c0060607006000000000000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x50000000004000000060600c06000007000000000000010000 .white)⟩]) (by decide) (.cons h8659 (.cons h8660 (.cons h8661 (.cons h8662 (.cons h8663 (.cons h6722 (.cons h8664 (.cons h8671 .nil))))))))

theorem step8673 (h8672 : Safe .white (position 0x500000000040000c0060600006000007000000000000010000 .black)) : Safe .white (position 0x40000c0560600006000007000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,6),none⟩,some (position 0x500000000040000c0060600006000007000000000000010000 .black)⟩]) (by decide) (.cons h8672 .nil)

theorem step8674  : Safe .white (position 0x40000c0060600006000006500000070000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8675  : Safe .white (position 0x40000c0060600006000007500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8676  : Safe .white (position 0x40000c0060600006000706500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8677  : Safe .white (position 0x40000c0060600706000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8678  : Safe .white (position 0x40000c0060670006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8679  : Safe .white (position 0x4000000060600c06000006000000570000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8680  : Safe .white (position 0x4000000060600c06000007000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8681  : Safe .white (position 0x4000000060600c06000706000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8682 (h8679 : Safe .white (position 0x4000000060600c06000006000000570000010000 .white)) (h8680 : Safe .white (position 0x4000000060600c06000007000000500000010000 .white)) (h8681 : Safe .white (position 0x4000000060600c06000706000000500000010000 .white)) : Safe .white (position 0x4000000060600c06000076000000500000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x4000000060600c06000006000000570000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x4000000060600c06000007000000500000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x4000000060600c06000706000000500000010000 .white)⟩]) (by decide) (.cons h8679 (.cons h8680 (.cons h8681 .nil)))

theorem step8683 (h8682 : Safe .white (position 0x4000000060600c06000076000000500000010000 .black)) : Safe .white (position 0x4000000060600c06000076500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4000000060600c06000076000000500000010000 .black)⟩]) (by decide) (.cons h8682 .nil)

theorem step8684 (h8674 : Safe .white (position 0x40000c0060600006000006500000070000010000 .white)) (h8675 : Safe .white (position 0x40000c0060600006000007500000000000010000 .white)) (h8676 : Safe .white (position 0x40000c0060600006000706500000000000010000 .white)) (h8677 : Safe .white (position 0x40000c0060600706000006500000000000010000 .white)) (h8678 : Safe .white (position 0x40000c0060670006000006500000000000010000 .white)) (h8683 : Safe .white (position 0x4000000060600c06000076500000000000010000 .white)) : Safe .white (position 0x40000c0060600006000076500000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x40000c0060600006000006500000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x40000c0060600006000007500000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x40000c0060600006000706500000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060600706000006500000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x40000c0060670006000006500000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060600c06000076500000000000010000 .white)⟩]) (by decide) (.cons h8674 (.cons h8675 (.cons h8676 (.cons h8677 (.cons h8678 (.cons h8683 .nil))))))

theorem step8685 (h8684 : Safe .white (position 0x40000c0060600006000076500000000000010000 .black)) : Safe .white (position 0x40000c0560600006000076000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060600006000076500000000000010000 .black)⟩]) (by decide) (.cons h8684 .nil)

theorem step8686  : Safe .white (position 0x70040000c0060600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8687  : Safe .white (position 0x700040000c0060600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8688  : Safe .white (position 0x7000040000c0060600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8689  : Safe .white (position 0x4000070060600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8690  : Safe .white (position 0x7004000000060600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8691  : Safe .white (position 0x70004000000060600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8692  : Safe .white (position 0x700004000000060600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8693 (h8689 : Safe .white (position 0x4000070060600c06000006000000500000010000 .white)) (h8690 : Safe .white (position 0x7004000000060600c06000006000000500000010000 .white)) (h8691 : Safe .white (position 0x70004000000060600c06000006000000500000010000 .white)) (h8692 : Safe .white (position 0x700004000000060600c06000006000000500000010000 .white)) : Safe .white (position 0x4000700060600c06000006000000500000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x4000070060600c06000006000000500000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x7004000000060600c06000006000000500000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x70004000000060600c06000006000000500000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x700004000000060600c06000006000000500000010000 .white)⟩]) (by decide) (.cons h8689 (.cons h8690 (.cons h8691 (.cons h8692 .nil))))

theorem step8694 (h8693 : Safe .white (position 0x4000700060600c06000006000000500000010000 .black)) : Safe .white (position 0x4000700060600c06000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4000700060600c06000006000000500000010000 .black)⟩]) (by decide) (.cons h8693 .nil)

theorem step8695 (h8677 : Safe .white (position 0x40000c0060600706000006500000000000010000 .white)) (h8678 : Safe .white (position 0x40000c0060670006000006500000000000010000 .white)) (h8686 : Safe .white (position 0x70040000c0060600006000006500000000000010000 .white)) (h8687 : Safe .white (position 0x700040000c0060600006000006500000000000010000 .white)) (h8688 : Safe .white (position 0x7000040000c0060600006000006500000000000010000 .white)) (h8694 : Safe .white (position 0x4000700060600c06000006500000000000010000 .white)) : Safe .white (position 0x40007c0060600006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x40000c0060600706000006500000000000010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0x40000c0060670006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000700060600c06000006500000000000010000 .white)⟩]) (by decide) (.cons h8677 (.cons h8678 (.cons h8686 (.cons h8687 (.cons h8688 (.cons h8694 .nil))))))

theorem step8696 (h8695 : Safe .white (position 0x40007c0060600006000006500000000000010000 .black)) : Safe .white (position 0x40007c0560600006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40007c0060600006000006500000000000010000 .black)⟩]) (by decide) (.cons h8695 .nil)

theorem step8697 (h8673 : Safe .white (position 0x40000c0560600006000007000000000000010000 .white)) (h8685 : Safe .white (position 0x40000c0560600006000076000000000000010000 .white)) (h8696 : Safe .white (position 0x40007c0560600006000006000000000000010000 .white)) : Safe .white (position 0x40000c0560600706000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(2,2),none⟩,some (position 0x40000c0560600006000007000000000000010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0x40000c0560600006000076000000000000010000 .white)⟩, ⟨⟨(2,3),(3,4),none⟩,some (position 0x40007c0560600006000006000000000000010000 .white)⟩]) (by decide) (.cons h8673 (.cons h8685 (.cons h8696 .nil)))

theorem step8698 (h8697 : Safe .white (position 0x40000c0560600706000006000000000000010000 .black)) : Safe .white (position 0x40000c0c60600706000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0560600706000006000000000000010000 .black)⟩]) (by decide) (.cons h8697 .nil)

theorem step8699  : Safe .white (position 0x740000c0060600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8700  : Safe .white (position 0x70000000040000c0060600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8701  : Safe .white (position 0x700000000040000c0060600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8702  : Safe .white (position 0x7000000000040000c0060600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8703  : Safe .white (position 0x4000000760600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8704  : Safe .white (position 0x74000000060600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8705  : Safe .white (position 0x7000000004000000060600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8706  : Safe .white (position 0x70000000004000000060600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8707  : Safe .white (position 0x700000000004000000060600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8708 (h8703 : Safe .white (position 0x4000000760600c06000006000000500000010000 .white)) (h8689 : Safe .white (position 0x4000070060600c06000006000000500000010000 .white)) (h8704 : Safe .white (position 0x74000000060600c06000006000000500000010000 .white)) (h8690 : Safe .white (position 0x7004000000060600c06000006000000500000010000 .white)) (h8705 : Safe .white (position 0x7000000004000000060600c06000006000000500000010000 .white)) (h8706 : Safe .white (position 0x70000000004000000060600c06000006000000500000010000 .white)) (h8707 : Safe .white (position 0x700000000004000000060600c06000006000000500000010000 .white)) : Safe .white (position 0x704000000060600c06000006000000500000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,some (position 0x4000000760600c06000006000000500000010000 .white)⟩, ⟨⟨(1,5),(2,4),none⟩,some (position 0x4000070060600c06000006000000500000010000 .white)⟩, ⟨⟨(1,5),(0,5),none⟩,some (position 0x74000000060600c06000006000000500000010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x7004000000060600c06000006000000500000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x7000000004000000060600c06000006000000500000010000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x70000000004000000060600c06000006000000500000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x700000000004000000060600c06000006000000500000010000 .white)⟩]) (by decide) (.cons h8703 (.cons h8689 (.cons h8704 (.cons h8690 (.cons h8705 (.cons h8706 (.cons h8707 .nil)))))))

theorem step8709 (h8708 : Safe .white (position 0x704000000060600c06000006000000500000010000 .black)) : Safe .white (position 0x704000000060600c06000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x704000000060600c06000006000000500000010000 .black)⟩]) (by decide) (.cons h8708 .nil)

theorem step8710 (h8699 : Safe .white (position 0x740000c0060600006000006500000000000010000 .white)) (h8686 : Safe .white (position 0x70040000c0060600006000006500000000000010000 .white)) (h8700 : Safe .white (position 0x70000000040000c0060600006000006500000000000010000 .white)) (h8701 : Safe .white (position 0x700000000040000c0060600006000006500000000000010000 .white)) (h8702 : Safe .white (position 0x7000000000040000c0060600006000006500000000000010000 .white)) (h8709 : Safe .white (position 0x704000000060600c06000006500000000000010000 .white)) : Safe .white (position 0x7040000c0060600006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(0,5),none⟩,some (position 0x740000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x70040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x70000000040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x700000000040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x7000000000040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x704000000060600c06000006500000000000010000 .white)⟩]) (by decide) (.cons h8699 (.cons h8686 (.cons h8700 (.cons h8701 (.cons h8702 (.cons h8709 .nil))))))

theorem step8711 (h8710 : Safe .white (position 0x7040000c0060600006000006500000000000010000 .black)) : Safe .white (position 0x7040000c0560600006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x7040000c0060600006000006500000000000010000 .black)⟩]) (by decide) (.cons h8710 .nil)

theorem step8712  : Safe .white (position 0x500000000040007c0060600006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8713  : Safe .white (position 0x500000070040000c0060600006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8714  : Safe .white (position 0x500007000040000c0060600006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8715  : Safe .white (position 0x7500000000040000c0060600006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8716  : Safe .white (position 0x70500000000040000c0060600006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8717  : Safe .white (position 0x700500000000040000c0060600006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8718 (h8712 : Safe .white (position 0x500000000040007c0060600006000006000000000000010000 .white)) (h8713 : Safe .white (position 0x500000070040000c0060600006000006000000000000010000 .white)) (h8714 : Safe .white (position 0x500007000040000c0060600006000006000000000000010000 .white)) (h8715 : Safe .white (position 0x7500000000040000c0060600006000006000000000000010000 .white)) (h8716 : Safe .white (position 0x70500000000040000c0060600006000006000000000000010000 .white)) (h8717 : Safe .white (position 0x700500000000040000c0060600006000006000000000000010000 .white)) : Safe .white (position 0x500000700040000c0060600006000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x500000000040007c0060600006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x500000070040000c0060600006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x500007000040000c0060600006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7500000000040000c0060600006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70500000000040000c0060600006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700500000000040000c0060600006000006000000000000010000 .white)⟩]) (by decide) (.cons h8712 (.cons h8713 (.cons h8714 (.cons h8715 (.cons h8716 (.cons h8717 .nil))))))

theorem step8719 (h8718 : Safe .white (position 0x500000700040000c0060600006000006000000000000010000 .black)) : Safe .white (position 0x700040000c0560600006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,6),none⟩,some (position 0x500000700040000c0060600006000006000000000000010000 .black)⟩]) (by decide) (.cons h8718 .nil)

theorem step8720  : Safe .white (position 0x7040000c0060600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8721  : Safe .white (position 0x70000000000040000c0060600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8722  : Safe .white (position 0x70000000000000000040000c0060600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8723  : Safe .white (position 0x700000000000000000040000c0060600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8724  : Safe .white (position 0x7000000000000000000040000c0060600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8725  : Safe .white (position 0x704000000060600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8726  : Safe .white (position 0x7000000000004000000060600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8727  : Safe .white (position 0x7000000000000000004000000060600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8728  : Safe .white (position 0x70000000000000000004000000060600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8729  : Safe .white (position 0x700000000000000000004000000060600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8730 (h8725 : Safe .white (position 0x704000000060600c06000006000000500000010000 .white)) (h8690 : Safe .white (position 0x7004000000060600c06000006000000500000010000 .white)) (h8691 : Safe .white (position 0x70004000000060600c06000006000000500000010000 .white)) (h8706 : Safe .white (position 0x70000000004000000060600c06000006000000500000010000 .white)) (h8726 : Safe .white (position 0x7000000000004000000060600c06000006000000500000010000 .white)) (h8727 : Safe .white (position 0x7000000000000000004000000060600c06000006000000500000010000 .white)) (h8728 : Safe .white (position 0x70000000000000000004000000060600c06000006000000500000010000 .white)) (h8729 : Safe .white (position 0x700000000000000000004000000060600c06000006000000500000010000 .white)) : Safe .white (position 0x700000000004000000060600c06000006000000500000010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(1,5),none⟩,some (position 0x704000000060600c06000006000000500000010000 .white)⟩, ⟨⟨(2,6),(2,5),none⟩,some (position 0x7004000000060600c06000006000000500000010000 .white)⟩, ⟨⟨(2,6),(3,5),none⟩,some (position 0x70004000000060600c06000006000000500000010000 .white)⟩, ⟨⟨(2,6),(1,6),none⟩,some (position 0x70000000004000000060600c06000006000000500000010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x7000000000004000000060600c06000006000000500000010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x7000000000000000004000000060600c06000006000000500000010000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x70000000000000000004000000060600c06000006000000500000010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x700000000000000000004000000060600c06000006000000500000010000 .white)⟩]) (by decide) (.cons h8725 (.cons h8690 (.cons h8691 (.cons h8706 (.cons h8726 (.cons h8727 (.cons h8728 (.cons h8729 .nil))))))))

theorem step8731 (h8730 : Safe .white (position 0x700000000004000000060600c06000006000000500000010000 .black)) : Safe .white (position 0x700000000004000000060600c06000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x700000000004000000060600c06000006000000500000010000 .black)⟩]) (by decide) (.cons h8730 .nil)

theorem step8732 (h8720 : Safe .white (position 0x7040000c0060600006000006500000000000010000 .white)) (h8686 : Safe .white (position 0x70040000c0060600006000006500000000000010000 .white)) (h8687 : Safe .white (position 0x700040000c0060600006000006500000000000010000 .white)) (h8701 : Safe .white (position 0x700000000040000c0060600006000006500000000000010000 .white)) (h8721 : Safe .white (position 0x70000000000040000c0060600006000006500000000000010000 .white)) (h8722 : Safe .white (position 0x70000000000000000040000c0060600006000006500000000000010000 .white)) (h8723 : Safe .white (position 0x700000000000000000040000c0060600006000006500000000000010000 .white)) (h8724 : Safe .white (position 0x7000000000000000000040000c0060600006000006500000000000010000 .white)) (h8731 : Safe .white (position 0x700000000004000000060600c06000006500000000000010000 .white)) : Safe .white (position 0x7000000000040000c0060600006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(1,5),none⟩,some (position 0x7040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(2,5),none⟩,some (position 0x70040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(3,5),none⟩,some (position 0x700040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(1,6),none⟩,some (position 0x700000000040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x70000000000040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x70000000000000000040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x700000000000000000040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x7000000000000000000040000c0060600006000006500000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700000000004000000060600c06000006500000000000010000 .white)⟩]) (by decide) (.cons h8720 (.cons h8686 (.cons h8687 (.cons h8701 (.cons h8721 (.cons h8722 (.cons h8723 (.cons h8724 (.cons h8731 .nil)))))))))

theorem step8733 (h8732 : Safe .white (position 0x7000000000040000c0060600006000006500000000000010000 .black)) : Safe .white (position 0x7000000000040000c0560600006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x7000000000040000c0060600006000006500000000000010000 .black)⟩]) (by decide) (.cons h8732 .nil)

end ChessBareStrategy
