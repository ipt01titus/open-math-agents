import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step4664 (h4659 : Safe .white (position 0x4600000c60000006000706500000000000010000 .white)) (h4660 : Safe .white (position 0x4600000c60000006070006500000000000010000 .white)) (h4661 : Safe .white (position 0x4600000c60070006000006500000000000010000 .white)) (h4662 : Safe .white (position 0x4607000c60000006000006500000000000010000 .white)) (h4663 : Safe .white (position 0x4670000c60000006000006500000000000010000 .white)) : Safe .white (position 0x4600000c60700006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x4600000c60000006000706500000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x4600000c60000006070006500000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x4600000c60070006000006500000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x4607000c60000006000006500000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x4670000c60000006000006500000000000010000 .white)⟩]) (by decide) (.cons h4659 (.cons h4660 (.cons h4661 (.cons h4662 (.cons h4663 .nil)))))

theorem step4665 (h4664 : Safe .white (position 0x4600000c60700006000006500000000000010000 .black)) : Safe .white (position 0x4600050c60700006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4600000c60700006000006500000000000010000 .black)⟩]) (by decide) (.cons h4664 .nil)

theorem step4666 (h4665 : Safe .white (position 0x4600050c60700006000006000000000000010000 .white)) : Safe .white (position 0x4600050c60000006000706000000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(5,3),none⟩,some (position 0x4600050c60700006000006000000000000010000 .white)⟩]) (by decide) (.cons h4665 .nil)

theorem step4667 (h4666 : Safe .white (position 0x4600050c60000006000706000000000000010000 .black)) : Safe .white (position 0x46000c0c60000006000706500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4600050c60000006000706000000000000010000 .black)⟩]) (by decide) (.cons h4666 .nil)

theorem step4668  : Safe .white (position 0x500000000046000c0060000006000000000000007000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4669  : Safe .white (position 0x500000000046000c0060000006000000000000070000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4670  : Safe .white (position 0x500000000046000c0060000006000000700000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4671  : Safe .white (position 0x500000000046000c0060000006000070000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4672  : Safe .white (position 0x500000000046000c0060000076000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4673  : Safe .white (position 0x500000000046000c0060000706000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4674  : Safe .white (position 0x500000000046000c0060007006000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4675  : Safe .white (position 0x4600000560000c06000000000000007000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4676  : Safe .white (position 0x4600000560000c06000000000000070000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4677  : Safe .white (position 0x4600000560000c06000070000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4678  : Safe .white (position 0x4600000560000c76000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4679  : Safe .white (position 0x4600000560007c06000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4680 (h4675 : Safe .white (position 0x4600000560000c06000000000000007000010000 .white)) (h4676 : Safe .white (position 0x4600000560000c06000000000000070000010000 .white)) (h4677 : Safe .white (position 0x4600000560000c06000070000000000000010000 .white)) (h4678 : Safe .white (position 0x4600000560000c76000000000000000000010000 .white)) (h4679 : Safe .white (position 0x4600000560007c06000000000000000000010000 .white)) : Safe .white (position 0x4600000560000c06000007000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x4600000560000c06000000000000007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x4600000560000c06000000000000070000010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x4600000560000c06000070000000000000010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0x4600000560000c76000000000000000000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x4600000560007c06000000000000000000010000 .white)⟩]) (by decide) (.cons h4675 (.cons h4676 (.cons h4677 (.cons h4678 (.cons h4679 .nil)))))

theorem step4681 (h4680 : Safe .white (position 0x4600000560000c06000007000000000000010000 .black)) : Safe .white (position 0x50000000004600000060000c06000007000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,some (position 0x4600000560000c06000007000000000000010000 .black)⟩]) (by decide) (.cons h4680 .nil)

theorem step4682 (h4668 : Safe .white (position 0x500000000046000c0060000006000000000000007000010000 .white)) (h4669 : Safe .white (position 0x500000000046000c0060000006000000000000070000010000 .white)) (h4670 : Safe .white (position 0x500000000046000c0060000006000000700000000000010000 .white)) (h4671 : Safe .white (position 0x500000000046000c0060000006000070000000000000010000 .white)) (h4672 : Safe .white (position 0x500000000046000c0060000076000000000000000000010000 .white)) (h4673 : Safe .white (position 0x500000000046000c0060000706000000000000000000010000 .white)) (h4674 : Safe .white (position 0x500000000046000c0060007006000000000000000000010000 .white)) (h4681 : Safe .white (position 0x50000000004600000060000c06000007000000000000010000 .white)) : Safe .white (position 0x500000000046000c0060000006000007000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x500000000046000c0060000006000000000000007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x500000000046000c0060000006000000000000070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x500000000046000c0060000006000000700000000000010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x500000000046000c0060000006000070000000000000010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0x500000000046000c0060000076000000000000000000010000 .white)⟩, ⟨⟨(2,2),(2,3),none⟩,some (position 0x500000000046000c0060000706000000000000000000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x500000000046000c0060007006000000000000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x50000000004600000060000c06000007000000000000010000 .white)⟩]) (by decide) (.cons h4668 (.cons h4669 (.cons h4670 (.cons h4671 (.cons h4672 (.cons h4673 (.cons h4674 (.cons h4681 .nil))))))))

theorem step4683 (h4682 : Safe .white (position 0x500000000046000c0060000006000007000000000000010000 .black)) : Safe .white (position 0x46000c0560000006000007000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,6),none⟩,some (position 0x500000000046000c0060000006000007000000000000010000 .black)⟩]) (by decide) (.cons h4682 .nil)

theorem step4684  : Safe .white (position 0x46000c0060000006000006500000070000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4685  : Safe .white (position 0x46000c0060000006000007500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4686  : Safe .white (position 0x46000c0060000006000706500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4687  : Safe .white (position 0x46000c0060000706000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4688  : Safe .white (position 0x46000c0060070006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4689  : Safe .white (position 0x4600000060000c06000006000000570000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4690  : Safe .white (position 0x4600000060000c06000007000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4691  : Safe .white (position 0x4600000060000c06000706000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4692 (h4689 : Safe .white (position 0x4600000060000c06000006000000570000010000 .white)) (h4690 : Safe .white (position 0x4600000060000c06000007000000500000010000 .white)) (h4691 : Safe .white (position 0x4600000060000c06000706000000500000010000 .white)) : Safe .white (position 0x4600000060000c06000076000000500000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x4600000060000c06000006000000570000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x4600000060000c06000007000000500000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x4600000060000c06000706000000500000010000 .white)⟩]) (by decide) (.cons h4689 (.cons h4690 (.cons h4691 .nil)))

theorem step4693 (h4692 : Safe .white (position 0x4600000060000c06000076000000500000010000 .black)) : Safe .white (position 0x4600000060000c06000076500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4600000060000c06000076000000500000010000 .black)⟩]) (by decide) (.cons h4692 .nil)

theorem step4694 (h4684 : Safe .white (position 0x46000c0060000006000006500000070000010000 .white)) (h4685 : Safe .white (position 0x46000c0060000006000007500000000000010000 .white)) (h4686 : Safe .white (position 0x46000c0060000006000706500000000000010000 .white)) (h4687 : Safe .white (position 0x46000c0060000706000006500000000000010000 .white)) (h4688 : Safe .white (position 0x46000c0060070006000006500000000000010000 .white)) (h4693 : Safe .white (position 0x4600000060000c06000076500000000000010000 .white)) : Safe .white (position 0x46000c0060000006000076500000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x46000c0060000006000006500000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x46000c0060000006000007500000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x46000c0060000006000706500000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x46000c0060000706000006500000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x46000c0060070006000006500000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4600000060000c06000076500000000000010000 .white)⟩]) (by decide) (.cons h4684 (.cons h4685 (.cons h4686 (.cons h4687 (.cons h4688 (.cons h4693 .nil))))))

theorem step4695 (h4694 : Safe .white (position 0x46000c0060000006000076500000000000010000 .black)) : Safe .white (position 0x46000c0560000006000076000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x46000c0060000006000076500000000000010000 .black)⟩]) (by decide) (.cons h4694 .nil)

theorem step4696  : Safe .white (position 0x46070c0060000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4697  : Safe .white (position 0x70046000c0060000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4698  : Safe .white (position 0x700046000c0060000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4699  : Safe .white (position 0x7000046000c0060000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4700  : Safe .white (position 0x4600070060000c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4701  : Safe .white (position 0x4607000060000c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4702  : Safe .white (position 0x7004600000060000c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4703  : Safe .white (position 0x70004600000060000c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4704  : Safe .white (position 0x700004600000060000c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4705 (h4700 : Safe .white (position 0x4600070060000c06000006000000500000010000 .white)) (h4701 : Safe .white (position 0x4607000060000c06000006000000500000010000 .white)) (h4702 : Safe .white (position 0x7004600000060000c06000006000000500000010000 .white)) (h4703 : Safe .white (position 0x70004600000060000c06000006000000500000010000 .white)) (h4704 : Safe .white (position 0x700004600000060000c06000006000000500000010000 .white)) : Safe .white (position 0x4600700060000c06000006000000500000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x4600070060000c06000006000000500000010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x4607000060000c06000006000000500000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x7004600000060000c06000006000000500000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x70004600000060000c06000006000000500000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x700004600000060000c06000006000000500000010000 .white)⟩]) (by decide) (.cons h4700 (.cons h4701 (.cons h4702 (.cons h4703 (.cons h4704 .nil)))))

theorem step4706 (h4705 : Safe .white (position 0x4600700060000c06000006000000500000010000 .black)) : Safe .white (position 0x4600700060000c06000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4600700060000c06000006000000500000010000 .black)⟩]) (by decide) (.cons h4705 .nil)

theorem step4707 (h4687 : Safe .white (position 0x46000c0060000706000006500000000000010000 .white)) (h4688 : Safe .white (position 0x46000c0060070006000006500000000000010000 .white)) (h4696 : Safe .white (position 0x46070c0060000006000006500000000000010000 .white)) (h4697 : Safe .white (position 0x70046000c0060000006000006500000000000010000 .white)) (h4698 : Safe .white (position 0x700046000c0060000006000006500000000000010000 .white)) (h4699 : Safe .white (position 0x7000046000c0060000006000006500000000000010000 .white)) (h4706 : Safe .white (position 0x4600700060000c06000006500000000000010000 .white)) : Safe .white (position 0x46007c0060000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x46000c0060000706000006500000000000010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0x46000c0060070006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x46070c0060000006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70046000c0060000006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700046000c0060000006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000046000c0060000006000006500000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4600700060000c06000006500000000000010000 .white)⟩]) (by decide) (.cons h4687 (.cons h4688 (.cons h4696 (.cons h4697 (.cons h4698 (.cons h4699 (.cons h4706 .nil)))))))

theorem step4708 (h4707 : Safe .white (position 0x46007c0060000006000006500000000000010000 .black)) : Safe .white (position 0x46007c0560000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x46007c0060000006000006500000000000010000 .black)⟩]) (by decide) (.cons h4707 .nil)

theorem step4709 (h4683 : Safe .white (position 0x46000c0560000006000007000000000000010000 .white)) (h4695 : Safe .white (position 0x46000c0560000006000076000000000000010000 .white)) (h4708 : Safe .white (position 0x46007c0560000006000006000000000000010000 .white)) : Safe .white (position 0x46000c0560000706000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(2,2),none⟩,some (position 0x46000c0560000006000007000000000000010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0x46000c0560000006000076000000000000010000 .white)⟩, ⟨⟨(2,3),(3,4),none⟩,some (position 0x46007c0560000006000006000000000000010000 .white)⟩]) (by decide) (.cons h4683 (.cons h4695 (.cons h4708 .nil)))

theorem step4710 (h4709 : Safe .white (position 0x46000c0560000706000006000000000000010000 .black)) : Safe .white (position 0x46000c0c60000706000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x46000c0560000706000006000000000000010000 .black)⟩]) (by decide) (.cons h4709 .nil)

theorem step4711  : Safe .white (position 0x4600000c60000006000076500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4712  : Safe .white (position 0x4600000c60700006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4713 (h4711 : Safe .white (position 0x4600000c60000006000076500000000000010000 .white)) (h4661 : Safe .white (position 0x4600000c60070006000006500000000000010000 .white)) (h4712 : Safe .white (position 0x4600000c60700006000006500000000000010000 .white)) : Safe .white (position 0x4600000c60000006000706500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4600000c60000006000076500000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x4600000c60070006000006500000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4600000c60700006000006500000000000010000 .white)⟩]) (by decide) (.cons h4711 (.cons h4661 (.cons h4712 .nil)))

theorem step4714 (h4713 : Safe .white (position 0x4600000c60000006000706500000000000010000 .black)) : Safe .white (position 0x4600050c60000006000706000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4600000c60000006000706500000000000010000 .black)⟩]) (by decide) (.cons h4713 .nil)

theorem step4715  : Safe .white (position 0x4600000c60000706000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4716  : Safe .white (position 0x7004600000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4717  : Safe .white (position 0x70004600000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4718  : Safe .white (position 0x700004600000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4719 (h4715 : Safe .white (position 0x4600000c60000706000006500000000000010000 .white)) (h4661 : Safe .white (position 0x4600000c60070006000006500000000000010000 .white)) (h4662 : Safe .white (position 0x4607000c60000006000006500000000000010000 .white)) (h4716 : Safe .white (position 0x7004600000c60000006000006500000000000010000 .white)) (h4717 : Safe .white (position 0x70004600000c60000006000006500000000000010000 .white)) (h4718 : Safe .white (position 0x700004600000c60000006000006500000000000010000 .white)) : Safe .white (position 0x4600700c60000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x4600000c60000706000006500000000000010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0x4600000c60070006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x4607000c60000006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x7004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x70004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x700004600000c60000006000006500000000000010000 .white)⟩]) (by decide) (.cons h4715 (.cons h4661 (.cons h4662 (.cons h4716 (.cons h4717 (.cons h4718 .nil))))))

theorem step4720 (h4719 : Safe .white (position 0x4600700c60000006000006500000000000010000 .black)) : Safe .white (position 0x4600750c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4600700c60000006000006500000000000010000 .black)⟩]) (by decide) (.cons h4719 .nil)

theorem step4721  : Safe .white (position 0x4600700c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4722 (h4661 : Safe .white (position 0x4600000c60070006000006500000000000010000 .white)) (h4712 : Safe .white (position 0x4600000c60700006000006500000000000010000 .white)) (h4721 : Safe .white (position 0x4600700c60000006000006500000000000010000 .white)) (h4663 : Safe .white (position 0x4670000c60000006000006500000000000010000 .white)) (h4717 : Safe .white (position 0x70004600000c60000006000006500000000000010000 .white)) (h4718 : Safe .white (position 0x700004600000c60000006000006500000000000010000 .white)) : Safe .white (position 0x4607000c60000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x4600000c60070006000006500000000000010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x4600000c60700006000006500000000000010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x4600700c60000006000006500000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x4670000c60000006000006500000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x70004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700004600000c60000006000006500000000000010000 .white)⟩]) (by decide) (.cons h4661 (.cons h4712 (.cons h4721 (.cons h4663 (.cons h4717 (.cons h4718 .nil))))))

theorem step4723 (h4722 : Safe .white (position 0x4607000c60000006000006500000000000010000 .black)) : Safe .white (position 0x4607050c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4607000c60000006000006500000000000010000 .black)⟩]) (by decide) (.cons h4722 .nil)

theorem step4724 (h4661 : Safe .white (position 0x4600000c60070006000006500000000000010000 .white)) (h4712 : Safe .white (position 0x4600000c60700006000006500000000000010000 .white)) (h4662 : Safe .white (position 0x4607000c60000006000006500000000000010000 .white)) (h4718 : Safe .white (position 0x700004600000c60000006000006500000000000010000 .white)) : Safe .white (position 0x4670000c60000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4600000c60070006000006500000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4600000c60700006000006500000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x4607000c60000006000006500000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700004600000c60000006000006500000000000010000 .white)⟩]) (by decide) (.cons h4661 (.cons h4712 (.cons h4662 (.cons h4718 .nil))))

theorem step4725 (h4724 : Safe .white (position 0x4670000c60000006000006500000000000010000 .black)) : Safe .white (position 0x4670050c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4670000c60000006000006500000000000010000 .black)⟩]) (by decide) (.cons h4724 .nil)

theorem step4726 (h4714 : Safe .white (position 0x4600050c60000006000706000000000000010000 .white)) (h4665 : Safe .white (position 0x4600050c60700006000006000000000000010000 .white)) (h4720 : Safe .white (position 0x4600750c60000006000006000000000000010000 .white)) (h4723 : Safe .white (position 0x4607050c60000006000006000000000000010000 .white)) (h4725 : Safe .white (position 0x4670050c60000006000006000000000000010000 .white)) : Safe .white (position 0x4600050c60070006000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x4600050c60000006000706000000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x4600050c60700006000006000000000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x4600750c60000006000006000000000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x4607050c60000006000006000000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x4670050c60000006000006000000000000010000 .white)⟩]) (by decide) (.cons h4714 (.cons h4665 (.cons h4720 (.cons h4723 (.cons h4725 .nil)))))

theorem step4727 (h4726 : Safe .white (position 0x4600050c60070006000006000000000000010000 .black)) : Safe .white (position 0x46000c0c60070006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4600050c60070006000006000000000000010000 .black)⟩]) (by decide) (.cons h4726 .nil)

theorem step4728  : Safe .white (position 0x4600000560000c06000006000000070000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4729  : Safe .white (position 0x4600000560000c06000007000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4730  : Safe .white (position 0x4600000560000c06000706000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4731  : Safe .white (position 0x4600000560070c06000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4732 (h4728 : Safe .white (position 0x4600000560000c06000006000000070000010000 .white)) (h4729 : Safe .white (position 0x4600000560000c06000007000000000000010000 .white)) (h4730 : Safe .white (position 0x4600000560000c06000706000000000000010000 .white)) (h4731 : Safe .white (position 0x4600000560070c06000006000000000000010000 .white)) : Safe .white (position 0x4600000560000c06000076000000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x4600000560000c06000006000000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x4600000560000c06000007000000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x4600000560000c06000706000000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x4600000560070c06000006000000000000010000 .white)⟩]) (by decide) (.cons h4728 (.cons h4729 (.cons h4730 (.cons h4731 .nil))))

theorem step4733 (h4732 : Safe .white (position 0x4600000560000c06000076000000000000010000 .black)) : Safe .white (position 0x4600000c60000c06000076500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x4600000560000c06000076000000000000010000 .black)⟩]) (by decide) (.cons h4732 .nil)

theorem step4734 (h4632 : Safe .white (position 0x46000c0c60000006000006500000070000010000 .white)) (h4658 : Safe .white (position 0x46000c0c60000006000007500000000000010000 .white)) (h4667 : Safe .white (position 0x46000c0c60000006000706500000000000010000 .white)) (h4710 : Safe .white (position 0x46000c0c60000706000006500000000000010000 .white)) (h4727 : Safe .white (position 0x46000c0c60070006000006500000000000010000 .white)) (h4733 : Safe .white (position 0x4600000c60000c06000076500000000000010000 .white)) : Safe .white (position 0x46000c0c60000006000076500000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x46000c0c60000006000006500000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x46000c0c60000006000007500000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x46000c0c60000006000706500000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x46000c0c60000706000006500000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x46000c0c60070006000006500000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4600000c60000c06000076500000000000010000 .white)⟩]) (by decide) (.cons h4632 (.cons h4658 (.cons h4667 (.cons h4710 (.cons h4727 (.cons h4733 .nil))))))

theorem step4735 (h4734 : Safe .white (position 0x46000c0c60000006000076500000000000010000 .black)) : Safe .white (position 0x46000c0c60000006000076000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x46000c0c60000006000076500000000000010000 .black)⟩]) (by decide) (.cons h4734 .nil)

theorem step4736  : Safe .white (position 0x50000000004600000c60000006000006000000007000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4737  : Safe .white (position 0x50000000004600000c60000006000076000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4738 (h4613 : Safe .white (position 0x50000000004600000c60000006000006000000000000010070 .white)) (h4614 : Safe .white (position 0x50000000004600000c60000006000006000000000000010700 .white)) (h4736 : Safe .white (position 0x50000000004600000c60000006000006000000007000010000 .white)) (h4618 : Safe .white (position 0x50000000004600000c60000006000006700000000000010000 .white)) (h4619 : Safe .white (position 0x50000000004600000c60000006000007000000000000010000 .white)) (h4737 : Safe .white (position 0x50000000004600000c60000006000076000000000000010000 .white)) : Safe .white (position 0x50000000004600000c60000006000006000000070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x50000000004600000c60000006000006000000000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x50000000004600000c60000006000006000000000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x50000000004600000c60000006000006000000007000010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x50000000004600000c60000006000006700000000000010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x50000000004600000c60000006000007000000000000010000 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x50000000004600000c60000006000076000000000000010000 .white)⟩]) (by decide) (.cons h4613 (.cons h4614 (.cons h4736 (.cons h4618 (.cons h4619 (.cons h4737 .nil))))))

theorem step4739 (h4738 : Safe .white (position 0x50000000004600000c60000006000006000000070000010000 .black)) : Safe .white (position 0x4600050c60000006000006000000070000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,6),none⟩,some (position 0x50000000004600000c60000006000006000000070000010000 .black)⟩]) (by decide) (.cons h4738 .nil)

theorem step4740  : Safe .white (position 0x50000000004600700c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4741 (h4618 : Safe .white (position 0x50000000004600000c60000006000006700000000000010000 .white)) (h4619 : Safe .white (position 0x50000000004600000c60000006000007000000000000010000 .white)) (h4737 : Safe .white (position 0x50000000004600000c60000006000076000000000000010000 .white)) (h4740 : Safe .white (position 0x50000000004600700c60000006000006000000000000010000 .white)) : Safe .white (position 0x50000000004600000c60000706000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(1,2),none⟩,some (position 0x50000000004600000c60000006000006700000000000010000 .white)⟩, ⟨⟨(2,3),(2,2),none⟩,some (position 0x50000000004600000c60000006000007000000000000010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0x50000000004600000c60000006000076000000000000010000 .white)⟩, ⟨⟨(2,3),(3,4),none⟩,some (position 0x50000000004600700c60000006000006000000000000010000 .white)⟩]) (by decide) (.cons h4618 (.cons h4619 (.cons h4737 (.cons h4740 .nil))))

theorem step4742 (h4741 : Safe .white (position 0x50000000004600000c60000706000006000000000000010000 .black)) : Safe .white (position 0x4600050c60000706000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,6),none⟩,some (position 0x50000000004600000c60000706000006000000000000010000 .black)⟩]) (by decide) (.cons h4741 .nil)

theorem step4743 (h4739 : Safe .white (position 0x4600050c60000006000006000000070000010000 .white)) (h4630 : Safe .white (position 0x4600050c60000006000007000000000000010000 .white)) (h4714 : Safe .white (position 0x4600050c60000006000706000000000000010000 .white)) (h4742 : Safe .white (position 0x4600050c60000706000006000000000000010000 .white)) : Safe .white (position 0x4600050c60000006000076000000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x4600050c60000006000006000000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x4600050c60000006000007000000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x4600050c60000006000706000000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x4600050c60000706000006000000000000010000 .white)⟩]) (by decide) (.cons h4739 (.cons h4630 (.cons h4714 (.cons h4742 .nil))))

theorem step4744 (h4743 : Safe .white (position 0x4600050c60000006000076000000000000010000 .black)) : Safe .white (position 0x46000c0c60000006000076500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4600050c60000006000076000000000000010000 .black)⟩]) (by decide) (.cons h4743 .nil)

theorem step4745  : Safe .white (position 0x4600000c60000006000006500700000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4746  : Safe .white (position 0x4600000c60000006000006507000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4747  : Safe .white (position 0x4600000c60000006700006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4748  : Safe .white (position 0x4600000c70000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4749 (h4745 : Safe .white (position 0x4600000c60000006000006500700000000010000 .white)) (h4746 : Safe .white (position 0x4600000c60000006000006507000000000010000 .white)) (h4747 : Safe .white (position 0x4600000c60000006700006500000000000010000 .white)) (h4712 : Safe .white (position 0x4600000c60700006000006500000000000010000 .white)) (h4748 : Safe .white (position 0x4600000c70000006000006500000000000010000 .white)) : Safe .white (position 0x4600000c60000006070006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x4600000c60000006000006500700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x4600000c60000006000006507000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x4600000c60000006700006500000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x4600000c60700006000006500000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x4600000c70000006000006500000000000010000 .white)⟩]) (by decide) (.cons h4745 (.cons h4746 (.cons h4747 (.cons h4712 (.cons h4748 .nil)))))

theorem step4750 (h4749 : Safe .white (position 0x4600000c60000006070006500000000000010000 .black)) : Safe .white (position 0x4600050c60000006070006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4600000c60000006070006500000000000010000 .black)⟩]) (by decide) (.cons h4749 .nil)

theorem step4751 (h4714 : Safe .white (position 0x4600050c60000006000706000000000000010000 .white)) (h4750 : Safe .white (position 0x4600050c60000006070006000000000000010000 .white)) (h4723 : Safe .white (position 0x4607050c60000006000006000000000000010000 .white)) (h4725 : Safe .white (position 0x4670050c60000006000006000000000000010000 .white)) : Safe .white (position 0x4600050c60700006000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x4600050c60000006000706000000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x4600050c60000006070006000000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x4607050c60000006000006000000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x4670050c60000006000006000000000000010000 .white)⟩]) (by decide) (.cons h4714 (.cons h4750 (.cons h4723 (.cons h4725 .nil))))

theorem step4752 (h4751 : Safe .white (position 0x4600050c60700006000006000000000000010000 .black)) : Safe .white (position 0x46000c0c60700006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4600050c60700006000006000000000000010000 .black)⟩]) (by decide) (.cons h4751 .nil)

theorem step4753  : Safe .white (position 0x4600000560000c06000076000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4754  : Safe .white (position 0x4600000560700c06000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4755 (h4753 : Safe .white (position 0x4600000560000c06000076000000000000010000 .white)) (h4731 : Safe .white (position 0x4600000560070c06000006000000000000010000 .white)) (h4754 : Safe .white (position 0x4600000560700c06000006000000000000010000 .white)) : Safe .white (position 0x4600000560000c06000706000000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4600000560000c06000076000000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x4600000560070c06000006000000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4600000560700c06000006000000000000010000 .white)⟩]) (by decide) (.cons h4753 (.cons h4731 (.cons h4754 .nil)))

theorem step4756 (h4755 : Safe .white (position 0x4600000560000c06000706000000000000010000 .black)) : Safe .white (position 0x4600000c60000c06000706500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x4600000560000c06000706000000000000010000 .black)⟩]) (by decide) (.cons h4755 .nil)

theorem step4757 (h4744 : Safe .white (position 0x46000c0c60000006000076500000000000010000 .white)) (h4727 : Safe .white (position 0x46000c0c60070006000006500000000000010000 .white)) (h4752 : Safe .white (position 0x46000c0c60700006000006500000000000010000 .white)) (h4756 : Safe .white (position 0x4600000c60000c06000706500000000000010000 .white)) : Safe .white (position 0x46000c0c60000006000706500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x46000c0c60000006000076500000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x46000c0c60070006000006500000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x46000c0c60700006000006500000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4600000c60000c06000706500000000000010000 .white)⟩]) (by decide) (.cons h4744 (.cons h4727 (.cons h4752 (.cons h4756 .nil))))

theorem step4758 (h4757 : Safe .white (position 0x46000c0c60000006000706500000000000010000 .black)) : Safe .white (position 0x46000c0c60000006000706000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x46000c0c60000006000706500000000000010000 .black)⟩]) (by decide) (.cons h4757 .nil)

theorem step4759  : Safe .white (position 0x4600000c60000006000006500000000007010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4760  : Safe .white (position 0x4600000c60000006000006500000000070010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4761 (h4759 : Safe .white (position 0x4600000c60000006000006500000000007010000 .white)) (h4760 : Safe .white (position 0x4600000c60000006000006500000000070010000 .white)) (h4746 : Safe .white (position 0x4600000c60000006000006507000000000010000 .white)) (h4660 : Safe .white (position 0x4600000c60000006070006500000000000010000 .white)) (h4747 : Safe .white (position 0x4600000c60000006700006500000000000010000 .white)) : Safe .white (position 0x4600000c60000006000006500700000000010000 .black) :=
  node_sound (es := [⟨⟨(6,1),(6,0),none⟩,some (position 0x4600000c60000006000006500000000007010000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x4600000c60000006000006500000000070010000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x4600000c60000006000006507000000000010000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x4600000c60000006070006500000000000010000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x4600000c60000006700006500000000000010000 .white)⟩]) (by decide) (.cons h4759 (.cons h4760 (.cons h4746 (.cons h4660 (.cons h4747 .nil)))))

theorem step4762 (h4761 : Safe .white (position 0x4600000c60000006000006500700000000010000 .black)) : Safe .white (position 0x4600050c60000006000006000700000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4600000c60000006000006500700000000010000 .black)⟩]) (by decide) (.cons h4761 .nil)

theorem step4763 (h4759 : Safe .white (position 0x4600000c60000006000006500000000007010000 .white)) (h4760 : Safe .white (position 0x4600000c60000006000006500000000070010000 .white)) (h4745 : Safe .white (position 0x4600000c60000006000006500700000000010000 .white)) (h4660 : Safe .white (position 0x4600000c60000006070006500000000000010000 .white)) (h4747 : Safe .white (position 0x4600000c60000006700006500000000000010000 .white)) : Safe .white (position 0x4600000c60000006000006507000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x4600000c60000006000006500000000007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x4600000c60000006000006500000000070010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x4600000c60000006000006500700000000010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x4600000c60000006070006500000000000010000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x4600000c60000006700006500000000000010000 .white)⟩]) (by decide) (.cons h4759 (.cons h4760 (.cons h4745 (.cons h4660 (.cons h4747 .nil)))))

theorem step4764 (h4763 : Safe .white (position 0x4600000c60000006000006507000000000010000 .black)) : Safe .white (position 0x4600050c60000006000006007000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4600000c60000006000006507000000000010000 .black)⟩]) (by decide) (.cons h4763 .nil)

theorem step4765 (h4745 : Safe .white (position 0x4600000c60000006000006500700000000010000 .white)) (h4746 : Safe .white (position 0x4600000c60000006000006507000000000010000 .white)) (h4660 : Safe .white (position 0x4600000c60000006070006500000000000010000 .white)) (h4748 : Safe .white (position 0x4600000c70000006000006500000000000010000 .white)) : Safe .white (position 0x4600000c60000006700006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x4600000c60000006000006500700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x4600000c60000006000006507000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x4600000c60000006070006500000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x4600000c70000006000006500000000000010000 .white)⟩]) (by decide) (.cons h4745 (.cons h4746 (.cons h4660 (.cons h4748 .nil))))

theorem step4766 (h4765 : Safe .white (position 0x4600000c60000006700006500000000000010000 .black)) : Safe .white (position 0x4600050c60000006700006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4600000c60000006700006500000000000010000 .black)⟩]) (by decide) (.cons h4765 .nil)

theorem step4767  : Safe .white (position 0x4600000c00000006070006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4768  : Safe .white (position 0x4600000c00000006700006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4769  : Safe .white (position 0x4700000c00000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4770  : Safe .white (position 0x7600000c00000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4771 (h4767 : Safe .white (position 0x4600000c00000006070006500000000000010000 .white)) (h4768 : Safe .white (position 0x4600000c00000006700006500000000000010000 .white)) (h4769 : Safe .white (position 0x4700000c00000006000006500000000000010000 .white)) (h4770 : Safe .white (position 0x7600000c00000006000006500000000000010000 .white)) : Safe .white (position 0x4600000c70000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x4600000c00000006070006500000000000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0x4600000c00000006700006500000000000010000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x4700000c00000006000006500000000000010000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x7600000c00000006000006500000000000010000 .white)⟩]) (by decide) (.cons h4767 (.cons h4768 (.cons h4769 (.cons h4770 .nil))))

theorem step4772 (h4771 : Safe .white (position 0x4600000c70000006000006500000000000010000 .black)) : Safe .white (position 0x4600050c70000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4600000c70000006000006500000000000010000 .black)⟩]) (by decide) (.cons h4771 .nil)

theorem step4773 (h4762 : Safe .white (position 0x4600050c60000006000006000700000000010000 .white)) (h4764 : Safe .white (position 0x4600050c60000006000006007000000000010000 .white)) (h4766 : Safe .white (position 0x4600050c60000006700006000000000000010000 .white)) (h4665 : Safe .white (position 0x4600050c60700006000006000000000000010000 .white)) (h4772 : Safe .white (position 0x4600050c70000006000006000000000000010000 .white)) : Safe .white (position 0x4600050c60000006070006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x4600050c60000006000006000700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x4600050c60000006000006007000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x4600050c60000006700006000000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x4600050c60700006000006000000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x4600050c70000006000006000000000000010000 .white)⟩]) (by decide) (.cons h4762 (.cons h4764 (.cons h4766 (.cons h4665 (.cons h4772 .nil)))))

theorem step4774 (h4773 : Safe .white (position 0x4600050c60000006070006000000000000010000 .black)) : Safe .white (position 0x46000c0c60000006070006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4600050c60000006070006000000000000010000 .black)⟩]) (by decide) (.cons h4773 .nil)

theorem step4775  : Safe .white (position 0x50000000004607000c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4776  : Safe .white (position 0x50000007004600000c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4777  : Safe .white (position 0x50000700004600000c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4778  : Safe .white (position 0x750000000004600000c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4779  : Safe .white (position 0x7050000000004600000c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4780  : Safe .white (position 0x70050000000004600000c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4781 (h4740 : Safe .white (position 0x50000000004600700c60000006000006000000000000010000 .white)) (h4775 : Safe .white (position 0x50000000004607000c60000006000006000000000000010000 .white)) (h4776 : Safe .white (position 0x50000007004600000c60000006000006000000000000010000 .white)) (h4777 : Safe .white (position 0x50000700004600000c60000006000006000000000000010000 .white)) (h4778 : Safe .white (position 0x750000000004600000c60000006000006000000000000010000 .white)) (h4779 : Safe .white (position 0x7050000000004600000c60000006000006000000000000010000 .white)) (h4780 : Safe .white (position 0x70050000000004600000c60000006000006000000000000010000 .white)) : Safe .white (position 0x50000070004600000c60000006000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x50000000004600700c60000006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(4,4),none⟩,some (position 0x50000000004607000c60000006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x50000007004600000c60000006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x50000700004600000c60000006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x750000000004600000c60000006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x7050000000004600000c60000006000006000000000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x70050000000004600000c60000006000006000000000000010000 .white)⟩]) (by decide) (.cons h4740 (.cons h4775 (.cons h4776 (.cons h4777 (.cons h4778 (.cons h4779 (.cons h4780 .nil)))))))

theorem step4782 (h4781 : Safe .white (position 0x50000070004600000c60000006000006000000000000010000 .black)) : Safe .white (position 0x70004600050c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,6),none⟩,some (position 0x50000070004600000c60000006000006000000000000010000 .black)⟩]) (by decide) (.cons h4781 .nil)

theorem step4783 (h4665 : Safe .white (position 0x4600050c60700006000006000000000000010000 .white)) (h4720 : Safe .white (position 0x4600750c60000006000006000000000000010000 .white)) (h4725 : Safe .white (position 0x4670050c60000006000006000000000000010000 .white)) (h4782 : Safe .white (position 0x70004600050c60000006000006000000000000010000 .white)) : Safe .white (position 0x4607050c60000006000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(5,3),none⟩,some (position 0x4600050c60700006000006000000000000010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x4600750c60000006000006000000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x4670050c60000006000006000000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x70004600050c60000006000006000000000000010000 .white)⟩]) (by decide) (.cons h4665 (.cons h4720 (.cons h4725 (.cons h4782 .nil))))

end ChessBareStrategy
