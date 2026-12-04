import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step11614 (h11608 : Safe .white (position 0x4000000c60000746000006000000000005010000 .white)) (h2064 : Safe .white (position 0x4000000c60070046000006000000000005010000 .white)) (h2065 : Safe .white (position 0x4007000c60000046000006000000000005010000 .white)) (h11612 : Safe .white (position 0x7004000000c60000046000006000000000005010000 .white)) (h2910 : Safe .white (position 0x700004000000c60000046000006000000000005010000 .white)) (h11613 : Safe .white (position 0x40007000600000c6000006000000000005010000 .white)) : Safe .white (position 0x4000700c60000046000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x4000000c60000746000006000000000005010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0x4000000c60070046000006000000000005010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x4007000c60000046000006000000000005010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x7004000000c60000046000006000000000005010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x700004000000c60000046000006000000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40007000600000c6000006000000000005010000 .white)⟩]) (by decide) (.cons h11608 (.cons h2064 (.cons h2065 (.cons h11612 (.cons h2910 (.cons h11613 .nil))))))

theorem step11615 (h11614 : Safe .white (position 0x4000700c60000046000006000000000005010000 .black)) : Safe .white (position 0x4000740c60000006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0x4000700c60000046000006000000000005010000 .black)⟩]) (by decide) (.cons h11614 .nil)

theorem step11616 (h11611 : Safe .white (position 0x4000040c60000006000076000000000005010000 .white)) (h2068 : Safe .white (position 0x4000040c60700006000006000000000005010000 .white)) (h11615 : Safe .white (position 0x4000740c60000006000006000000000005010000 .white)) (h2913 : Safe .white (position 0x4007040c60000006000006000000000005010000 .white)) (h2915 : Safe .white (position 0x4070040c60000006000006000000000005010000 .white)) : Safe .white (position 0x4000040c60070006000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x4000040c60000006000076000000000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x4000040c60700006000006000000000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x4000740c60000006000006000000000005010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x4007040c60000006000006000000000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x4070040c60000006000006000000000005010000 .white)⟩]) (by decide) (.cons h11611 (.cons h2068 (.cons h11615 (.cons h2913 (.cons h2915 .nil)))))

theorem step11617 (h11616 : Safe .white (position 0x4000040c60070006000006000000000005010000 .black)) : Safe .white (position 0xc000040c60070006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x4000040c60070006000006000000000005010000 .black)⟩]) (by decide) (.cons h11616 .nil)

theorem step11618  : Safe .white (position 0x7000000000004000000c60000046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11619  : Safe .white (position 0x7000040000000600000c6000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11620 (h2907 : Safe .white (position 0x4000700c60000046000006000000000005010000 .white)) (h2065 : Safe .white (position 0x4007000c60000046000006000000000005010000 .white)) (h2066 : Safe .white (position 0x4070000c60000046000006000000000005010000 .white)) (h2911 : Safe .white (position 0x7000004000000c60000046000006000000000005010000 .white)) (h11618 : Safe .white (position 0x7000000000004000000c60000046000006000000000005010000 .white)) (h11619 : Safe .white (position 0x7000040000000600000c6000006000000000005010000 .white)) : Safe .white (position 0x700004000000c60000046000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x4000700c60000046000006000000000005010000 .white)⟩, ⟨⟨(4,5),(4,4),none⟩,some (position 0x4007000c60000046000006000000000005010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x4070000c60000046000006000000000005010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x7000004000000c60000046000006000000000005010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x7000000000004000000c60000046000006000000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x7000040000000600000c6000006000000000005010000 .white)⟩]) (by decide) (.cons h2907 (.cons h2065 (.cons h2066 (.cons h2911 (.cons h11618 (.cons h11619 .nil))))))

theorem step11621 (h11620 : Safe .white (position 0x700004000000c60000046000006000000000005010000 .black)) : Safe .white (position 0x700004000040c60000006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0x700004000000c60000046000006000000000005010000 .black)⟩]) (by decide) (.cons h11620 .nil)

theorem step11622  : Safe .white (position 0x7000000000000004000000c60000046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11623  : Safe .white (position 0x70000040000000600000c6000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11624 (h2065 : Safe .white (position 0x4007000c60000046000006000000000005010000 .white)) (h2066 : Safe .white (position 0x4070000c60000046000006000000000005010000 .white)) (h2910 : Safe .white (position 0x700004000000c60000046000006000000000005010000 .white)) (h11622 : Safe .white (position 0x7000000000000004000000c60000046000006000000000005010000 .white)) (h11623 : Safe .white (position 0x70000040000000600000c6000006000000000005010000 .white)) : Safe .white (position 0x7000004000000c60000046000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(4,4),none⟩,some (position 0x4007000c60000046000006000000000005010000 .white)⟩, ⟨⟨(5,5),(5,4),none⟩,some (position 0x4070000c60000046000006000000000005010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x700004000000c60000046000006000000000005010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x7000000000000004000000c60000046000006000000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x70000040000000600000c6000006000000000005010000 .white)⟩]) (by decide) (.cons h2065 (.cons h2066 (.cons h2910 (.cons h11622 (.cons h11623 .nil)))))

theorem step11625 (h11624 : Safe .white (position 0x7000004000000c60000046000006000000000005010000 .black)) : Safe .white (position 0x7000004000040c60000006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0x7000004000000c60000046000006000000000005010000 .black)⟩]) (by decide) (.cons h11624 .nil)

theorem step11626 (h2909 : Safe .white (position 0x4000040c60070006000006000000000005010000 .white)) (h2068 : Safe .white (position 0x4000040c60700006000006000000000005010000 .white)) (h11615 : Safe .white (position 0x4000740c60000006000006000000000005010000 .white)) (h2915 : Safe .white (position 0x4070040c60000006000006000000000005010000 .white)) (h11621 : Safe .white (position 0x700004000040c60000006000006000000000005010000 .white)) (h11625 : Safe .white (position 0x7000004000040c60000006000006000000000005010000 .white)) : Safe .white (position 0x4007040c60000006000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x4000040c60070006000006000000000005010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x4000040c60700006000006000000000005010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x4000740c60000006000006000000000005010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x4070040c60000006000006000000000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700004000040c60000006000006000000000005010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x7000004000040c60000006000006000000000005010000 .white)⟩]) (by decide) (.cons h2909 (.cons h2068 (.cons h11615 (.cons h2915 (.cons h11621 (.cons h11625 .nil))))))

theorem step11627 (h11626 : Safe .white (position 0x4007040c60000006000006000000000005010000 .black)) : Safe .white (position 0xc007040c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x4007040c60000006000006000000000005010000 .black)⟩]) (by decide) (.cons h11626 .nil)

theorem step11628 (h2909 : Safe .white (position 0x4000040c60070006000006000000000005010000 .white)) (h2068 : Safe .white (position 0x4000040c60700006000006000000000005010000 .white)) (h2913 : Safe .white (position 0x4007040c60000006000006000000000005010000 .white)) (h11621 : Safe .white (position 0x700004000040c60000006000006000000000005010000 .white)) (h11625 : Safe .white (position 0x7000004000040c60000006000006000000000005010000 .white)) : Safe .white (position 0x4070040c60000006000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4000040c60070006000006000000000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4000040c60700006000006000000000005010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x4007040c60000006000006000000000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700004000040c60000006000006000000000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000004000040c60000006000006000000000005010000 .white)⟩]) (by decide) (.cons h2909 (.cons h2068 (.cons h2913 (.cons h11621 (.cons h11625 .nil)))))

theorem step11629 (h11628 : Safe .white (position 0x4070040c60000006000006000000000005010000 .black)) : Safe .white (position 0xc070040c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x4070040c60000006000006000000000005010000 .black)⟩]) (by decide) (.cons h11628 .nil)

theorem step11630 (h11606 : Safe .white (position 0xc000040c60000006070006000004000005010000 .white)) (h11617 : Safe .white (position 0xc000040c60070006000006000004000005010000 .white)) (h11627 : Safe .white (position 0xc007040c60000006000006000004000005010000 .white)) (h11629 : Safe .white (position 0xc070040c60000006000006000004000005010000 .white)) : Safe .white (position 0xc000040c60700006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(6,2),none⟩,some (position 0xc000040c60000006070006000004000005010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc000040c60070006000006000004000005010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0xc007040c60000006000006000004000005010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0xc070040c60000006000006000004000005010000 .white)⟩]) (by decide) (.cons h11606 (.cons h11617 (.cons h11627 (.cons h11629 .nil))))

theorem step11631 (h11630 : Safe .white (position 0xc000040c60700006000006000004000005010000 .black)) : Safe .white (position 0xc000040c60700006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000040c60700006000006000004000005010000 .black)⟩]) (by decide) (.cons h11630 .nil)

theorem step11632  : Safe .white (position 0xc000000460600006000006000004000007010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11633  : Safe .white (position 0xc000000460600006000006000004000075010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11634  : Safe .white (position 0xc000000460600006000006000704000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11635  : Safe .white (position 0xc000000460600006070006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11636 (h11632 : Safe .white (position 0xc000000460600006000006000004000007010000 .white)) (h11633 : Safe .white (position 0xc000000460600006000006000004000075010000 .white)) (h11634 : Safe .white (position 0xc000000460600006000006000704000005010000 .white)) (h11635 : Safe .white (position 0xc000000460600006070006000004000005010000 .white)) : Safe .white (position 0xc000000460600006000006007004000005010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0xc000000460600006000006000004000007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0xc000000460600006000006000004000075010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0xc000000460600006000006000704000005010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0xc000000460600006070006000004000005010000 .white)⟩]) (by decide) (.cons h11632 (.cons h11633 (.cons h11634 (.cons h11635 .nil))))

theorem step11637 (h11636 : Safe .white (position 0xc000000460600006000006007004000005010000 .black)) : Safe .white (position 0xc000000460600006000006007000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000460600006000006007004000005010000 .black)⟩]) (by decide) (.cons h11636 .nil)

theorem step11638 (h189 : Safe .white (position 0xc000000460700006000006000004000005010000 .black)) : Safe .white (position 0xc000000460700006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000460700006000006000004000005010000 .black)⟩]) (by decide) (.cons h189 .nil)

theorem step11639  : Safe .white (position 0xc000000470600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11640 (h11635 : Safe .white (position 0xc000000460600006070006000004000005010000 .white)) (h180 : Safe .white (position 0xc000000460700006000006000004000005010000 .white)) (h11639 : Safe .white (position 0xc000000470600006000006000004000005010000 .white)) (h181 : Safe .white (position 0xc070000460600006000006000004000005010000 .white)) : Safe .white (position 0xc000000467600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc000000460600006070006000004000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc000000460700006000006000004000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc000000470600006000006000004000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0xc070000460600006000006000004000005010000 .white)⟩]) (by decide) (.cons h11635 (.cons h180 (.cons h11639 (.cons h181 .nil))))

theorem step11641 (h11640 : Safe .white (position 0xc000000467600006000006000004000005010000 .black)) : Safe .white (position 0xc000000467600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000467600006000006000004000005010000 .black)⟩]) (by decide) (.cons h11640 .nil)

theorem step11642  : Safe .white (position 0xc000000400600006070006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11643 (h11642 : Safe .white (position 0xc000000400600006070006000004000005010000 .white)) : Safe .white (position 0xc000000470600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0xc000000400600006070006000004000005010000 .white)⟩]) (by decide) (.cons h11642 .nil)

theorem step11644 (h11643 : Safe .white (position 0xc000000470600006000006000004000005010000 .black)) : Safe .white (position 0xc000000470600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000470600006000006000004000005010000 .black)⟩]) (by decide) (.cons h11643 .nil)

theorem step11645 (h11637 : Safe .white (position 0xc000000460600006000006007000000005410000 .white)) (h11638 : Safe .white (position 0xc000000460700006000006000000000005410000 .white)) (h11641 : Safe .white (position 0xc000000467600006000006000000000005410000 .white)) (h11644 : Safe .white (position 0xc000000470600006000006000000000005410000 .white)) : Safe .white (position 0xc000000460600006070006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(6,2),(7,1),none⟩,some (position 0xc000000460600006000006007000000005410000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc000000460700006000006000000000005410000 .white)⟩, ⟨⟨(6,2),(6,3),none⟩,some (position 0xc000000467600006000006000000000005410000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc000000470600006000006000000000005410000 .white)⟩]) (by decide) (.cons h11637 (.cons h11638 (.cons h11641 (.cons h11644 .nil))))

theorem step11646 (h11645 : Safe .white (position 0xc000000460600006070006000000000005410000 .black)) : Safe .white (position 0xc000000c60600046070006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,some (position 0xc000000460600006070006000000000005410000 .black)⟩]) (by decide) (.cons h11645 .nil)

theorem step11647 (h186 : Safe .white (position 0xc000000460070006000006000004000005010000 .white)) (h180 : Safe .white (position 0xc000000460700006000006000004000005010000 .white)) : Safe .white (position 0xc000000460000006000706000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0xc000000460070006000006000004000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0xc000000460700006000006000004000005010000 .white)⟩]) (by decide) (.cons h186 (.cons h180 .nil))

theorem step11648 (h11647 : Safe .white (position 0xc000000460000006000706000004000005010000 .black)) : Safe .white (position 0xc000000460000006000706000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000460000006000706000004000005010000 .black)⟩]) (by decide) (.cons h11647 .nil)

theorem step11649  : Safe .white (position 0xc000000460000006000006000704000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11650  : Safe .white (position 0xc000000460000006000006007004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11651  : Safe .white (position 0xc000000470000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11652 (h11649 : Safe .white (position 0xc000000460000006000006000704000005010000 .white)) (h11650 : Safe .white (position 0xc000000460000006000006007004000005010000 .white)) (h180 : Safe .white (position 0xc000000460700006000006000004000005010000 .white)) (h11651 : Safe .white (position 0xc000000470000006000006000004000005010000 .white)) : Safe .white (position 0xc000000460000006070006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0xc000000460000006000006000704000005010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc000000460000006000006007004000005010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc000000460700006000006000004000005010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc000000470000006000006000004000005010000 .white)⟩]) (by decide) (.cons h11649 (.cons h11650 (.cons h180 (.cons h11651 .nil))))

theorem step11653 (h11652 : Safe .white (position 0xc000000460000006070006000004000005010000 .black)) : Safe .white (position 0xc000000460000006070006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000460000006070006000004000005010000 .black)⟩]) (by decide) (.cons h11652 .nil)

theorem step11654  : Safe .white (position 0xc000700460000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11655 (h184 : Safe .white (position 0xc000000460000006000706000004000005010000 .white)) (h180 : Safe .white (position 0xc000000460700006000006000004000005010000 .white)) (h11654 : Safe .white (position 0xc000700460000006000006000004000005010000 .white)) (h187 : Safe .white (position 0xc007000460000006000006000004000005010000 .white)) (h188 : Safe .white (position 0xc070000460000006000006000004000005010000 .white)) : Safe .white (position 0xc000000460070006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc000000460000006000706000004000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0xc000000460700006000006000004000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0xc000700460000006000006000004000005010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0xc007000460000006000006000004000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0xc070000460000006000006000004000005010000 .white)⟩]) (by decide) (.cons h184 (.cons h180 (.cons h11654 (.cons h187 (.cons h188 .nil)))))

theorem step11656 (h11655 : Safe .white (position 0xc000000460070006000006000004000005010000 .black)) : Safe .white (position 0xc000000460070006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000460070006000006000004000005010000 .black)⟩]) (by decide) (.cons h11655 .nil)

theorem step11657 (h185 : Safe .white (position 0xc000000460000006070006000004000005010000 .white)) (h180 : Safe .white (position 0xc000000460700006000006000004000005010000 .white)) (h11651 : Safe .white (position 0xc000000470000006000006000004000005010000 .white)) (h188 : Safe .white (position 0xc070000460000006000006000004000005010000 .white)) : Safe .white (position 0xc000000467000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc000000460000006070006000004000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc000000460700006000006000004000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc000000470000006000006000004000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0xc070000460000006000006000004000005010000 .white)⟩]) (by decide) (.cons h185 (.cons h180 (.cons h11651 (.cons h188 .nil))))

theorem step11658 (h11657 : Safe .white (position 0xc000000467000006000006000004000005010000 .black)) : Safe .white (position 0xc000000467000006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000467000006000006000004000005010000 .black)⟩]) (by decide) (.cons h11657 .nil)

theorem step11659  : Safe .white (position 0x7000c000000460000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11660  : Safe .white (position 0x70000c000000460000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11661  : Safe .white (position 0x700000c000000460000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11662 (h186 : Safe .white (position 0xc000000460070006000006000004000005010000 .white)) (h180 : Safe .white (position 0xc000000460700006000006000004000005010000 .white)) (h11654 : Safe .white (position 0xc000700460000006000006000004000005010000 .white)) (h188 : Safe .white (position 0xc070000460000006000006000004000005010000 .white)) (h11659 : Safe .white (position 0x7000c000000460000006000006000004000005010000 .white)) (h11660 : Safe .white (position 0x70000c000000460000006000006000004000005010000 .white)) (h11661 : Safe .white (position 0x700000c000000460000006000006000004000005010000 .white)) : Safe .white (position 0xc007000460000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0xc000000460070006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0xc000000460700006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0xc000700460000006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0xc070000460000006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x7000c000000460000006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x70000c000000460000006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x700000c000000460000006000006000004000005010000 .white)⟩]) (by decide) (.cons h186 (.cons h180 (.cons h11654 (.cons h188 (.cons h11659 (.cons h11660 (.cons h11661 .nil)))))))

theorem step11663 (h11662 : Safe .white (position 0xc007000460000006000006000004000005010000 .black)) : Safe .white (position 0xc007000460000006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc007000460000006000006000004000005010000 .black)⟩]) (by decide) (.cons h11662 .nil)

theorem step11664  : Safe .white (position 0x7000000c000000460000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11665 (h186 : Safe .white (position 0xc000000460070006000006000004000005010000 .white)) (h180 : Safe .white (position 0xc000000460700006000006000004000005010000 .white)) (h187 : Safe .white (position 0xc007000460000006000006000004000005010000 .white)) (h11660 : Safe .white (position 0x70000c000000460000006000006000004000005010000 .white)) (h11661 : Safe .white (position 0x700000c000000460000006000006000004000005010000 .white)) (h11664 : Safe .white (position 0x7000000c000000460000006000006000004000005010000 .white)) : Safe .white (position 0xc070000460000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc000000460070006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc000000460700006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0xc007000460000006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c000000460000006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c000000460000006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000000460000006000006000004000005010000 .white)⟩]) (by decide) (.cons h186 (.cons h180 (.cons h187 (.cons h11660 (.cons h11661 (.cons h11664 .nil))))))

theorem step11666 (h11665 : Safe .white (position 0xc070000460000006000006000004000005010000 .black)) : Safe .white (position 0xc070000460000006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc070000460000006000006000004000005010000 .black)⟩]) (by decide) (.cons h11665 .nil)

theorem step11667 (h11648 : Safe .white (position 0xc000000460000006000706000000000005410000 .white)) (h11653 : Safe .white (position 0xc000000460000006070006000000000005410000 .white)) (h11656 : Safe .white (position 0xc000000460070006000006000000000005410000 .white)) (h11658 : Safe .white (position 0xc000000467000006000006000000000005410000 .white)) (h11663 : Safe .white (position 0xc007000460000006000006000000000005410000 .white)) (h11666 : Safe .white (position 0xc070000460000006000006000000000005410000 .white)) : Safe .white (position 0xc000000460700006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc000000460000006000706000000000005410000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc000000460000006070006000000000005410000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc000000460070006000006000000000005410000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0xc000000467000006000006000000000005410000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0xc007000460000006000006000000000005410000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0xc070000460000006000006000000000005410000 .white)⟩]) (by decide) (.cons h11648 (.cons h11653 (.cons h11656 (.cons h11658 (.cons h11663 (.cons h11666 .nil))))))

theorem step11668 (h11667 : Safe .white (position 0xc000000460700006000006000000000005410000 .black)) : Safe .white (position 0xc000000c60700046000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,some (position 0xc000000460700006000006000000000005410000 .black)⟩]) (by decide) (.cons h11667 .nil)

theorem step11669  : Safe .white (position 0x4000000c00600046000006000700000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11670  : Safe .white (position 0x4000000c00600046000006007000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11671  : Safe .white (position 0x4000000c00700046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11672  : Safe .white (position 0x4000000c70600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11673  : Safe .white (position 0x40000000006000c6070006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11674 (h11669 : Safe .white (position 0x4000000c00600046000006000700000005010000 .white)) (h11670 : Safe .white (position 0x4000000c00600046000006007000000005010000 .white)) (h11671 : Safe .white (position 0x4000000c00700046000006000000000005010000 .white)) (h11672 : Safe .white (position 0x4000000c70600046000006000000000005010000 .white)) (h11673 : Safe .white (position 0x40000000006000c6070006000000000005010000 .white)) : Safe .white (position 0x4000000c00600046070006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x4000000c00600046000006000700000005010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x4000000c00600046000006007000000005010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x4000000c00700046000006000000000005010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x4000000c70600046000006000000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000006000c6070006000000000005010000 .white)⟩]) (by decide) (.cons h11669 (.cons h11670 (.cons h11671 (.cons h11672 (.cons h11673 .nil)))))

theorem step11675 (h11674 : Safe .white (position 0x4000000c00600046070006000000000005010000 .black)) : Safe .white (position 0xc000000c00600046070006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x4000000c00600046070006000000000005010000 .black)⟩]) (by decide) (.cons h11674 .nil)

theorem step11676 (h3196 : Safe .white (position 0xc000000070600066000000000004000005010000 .black)) : Safe .white (position 0xc0000000706000c6000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,some (position 0xc000000070600066000000000004000005010000 .black)⟩]) (by decide) (.cons h3196 .nil)

theorem step11677 (h11675 : Safe .white (position 0xc000000c00600046070006000004000005010000 .white)) (h11676 : Safe .white (position 0xc0000000706000c6000006000004000005010000 .white)) : Safe .white (position 0xc000000c70600046000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0xc000000c00600046070006000004000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0xc0000000706000c6000006000004000005010000 .white)⟩]) (by decide) (.cons h11675 (.cons h11676 .nil))

theorem step11678 (h11677 : Safe .white (position 0xc000000c70600046000006000004000005010000 .black)) : Safe .white (position 0xc000000c70600046000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000c70600046000006000004000005010000 .black)⟩]) (by decide) (.cons h11677 .nil)

theorem step11679 (h203 : Safe .white (position 0x7000000c000000460600006000006000004000005010000 .black)) : Safe .white (position 0x7000000c000000460600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x7000000c000000460600006000006000004000005010000 .black)⟩]) (by decide) (.cons h203 .nil)

theorem step11680 (h2685 : Safe .white (position 0xc000000460670006000006000000000005410000 .white)) (h11638 : Safe .white (position 0xc000000460700006000006000000000005410000 .white)) (h11641 : Safe .white (position 0xc000000467600006000006000000000005410000 .white)) (h2690 : Safe .white (position 0x70000c000000460600006000006000000000005410000 .white)) (h2729 : Safe .white (position 0x700000c000000460600006000006000000000005410000 .white)) (h11679 : Safe .white (position 0x7000000c000000460600006000006000000000005410000 .white)) : Safe .white (position 0xc070000460600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc000000460670006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc000000460700006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc000000467600006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c000000460600006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c000000460600006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000000460600006000006000000000005410000 .white)⟩]) (by decide) (.cons h2685 (.cons h11638 (.cons h11641 (.cons h2690 (.cons h2729 (.cons h11679 .nil))))))

theorem step11681 (h11680 : Safe .white (position 0xc070000460600006000006000000000005410000 .black)) : Safe .white (position 0xc070000c60600046000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,some (position 0xc070000460600006000006000000000005410000 .black)⟩]) (by decide) (.cons h11680 .nil)

theorem step11682 (h11646 : Safe .white (position 0xc000000c60600046070006000000000005410000 .white)) (h11668 : Safe .white (position 0xc000000c60700046000006000000000005410000 .white)) (h11678 : Safe .white (position 0xc000000c70600046000006000000000005410000 .white)) (h11681 : Safe .white (position 0xc070000c60600046000006000000000005410000 .white)) (h3199 : Safe .white (position 0xc0000000676000c6000006000000000005410000 .white)) : Safe .white (position 0xc000000c67600046000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc000000c60600046070006000000000005410000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc000000c60700046000006000000000005410000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc000000c70600046000006000000000005410000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0xc070000c60600046000006000000000005410000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0xc0000000676000c6000006000000000005410000 .white)⟩]) (by decide) (.cons h11646 (.cons h11668 (.cons h11678 (.cons h11681 (.cons h3199 .nil)))))

theorem step11683 (h11682 : Safe .white (position 0xc000000c67600046000006000000000005410000 .black)) : Safe .white (position 0xc000040c67600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0xc000000c67600046000006000000000005410000 .black)⟩]) (by decide) (.cons h11682 .nil)

theorem step11684 (h11590 : Safe .white (position 0xc000040c60670006000006000000000005410000 .white)) (h11631 : Safe .white (position 0xc000040c60700006000006000000000005410000 .white)) (h11683 : Safe .white (position 0xc000040c67600006000006000000000005410000 .white)) (h2079 : Safe .white (position 0x70000c000040c60600006000006000000000005410000 .white)) (h2093 : Safe .white (position 0x700000c000040c60600006000006000000000005410000 .white)) (h2098 : Safe .white (position 0x7000000c000040c60600006000006000000000005410000 .white)) : Safe .white (position 0xc070040c60600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc000040c60670006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc000040c60700006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc000040c67600006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c000040c60600006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c000040c60600006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000040c60600006000006000000000005410000 .white)⟩]) (by decide) (.cons h11590 (.cons h11631 (.cons h11683 (.cons h2079 (.cons h2093 (.cons h2098 .nil))))))

theorem step11685 (h11684 : Safe .white (position 0xc070040c60600006000006000000000005410000 .black)) : Safe .white (position 0x4000000000000c0700c0c60600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,some (position 0xc070040c60600006000006000000000005410000 .black)⟩]) (by decide) (.cons h11684 .nil)

theorem step11686 (h2098 : Safe .white (position 0x7000000c000040c60600006000006000000000005410000 .white)) (h2103 : Safe .white (position 0x700000000000000c000040c60600006000006000000000005410000 .white)) (h2118 : Safe .white (position 0x7000000000000000c000040c60600006000006000000000005410000 .white)) : Safe .white (position 0x70000000c000040c60600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(7,5),(6,5),none⟩,some (position 0x7000000c000040c60600006000006000000000005410000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x700000000000000c000040c60600006000006000000000005410000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x7000000000000000c000040c60600006000006000000000005410000 .white)⟩]) (by decide) (.cons h2098 (.cons h2103 (.cons h2118 .nil)))

theorem step11687 (h11686 : Safe .white (position 0x70000000c000040c60600006000006000000000005410000 .black)) : Safe .white (position 0x4000070000000c0000c0c60600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,some (position 0x70000000c000040c60600006000006000000000005410000 .black)⟩]) (by decide) (.cons h11686 .nil)

theorem step11688 (h2792 : Safe .white (position 0x4000000c60600046000076000000000005010000 .black)) : Safe .white (position 0x40000000000004000000c60600006000076000000000005010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(1,3),none⟩,some (position 0x4000000c60600046000076000000000005010000 .black)⟩]) (by decide) (.cons h2792 .nil)

theorem step11689  : Safe .white (position 0x40000000606000c6000706000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11690 (h2051 : Safe .white (position 0x4000000c60600046000076000000000005010000 .white)) (h1001 : Safe .white (position 0x4000000c60670046000006000000000005010000 .white)) (h2053 : Safe .white (position 0x4000000c60700046000006000000000005010000 .white)) (h11689 : Safe .white (position 0x40000000606000c6000706000000000005010000 .white)) : Safe .white (position 0x4000000c60600046000706000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4000000c60600046000076000000000005010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x4000000c60670046000006000000000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4000000c60700046000006000000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000606000c6000706000000000005010000 .white)⟩]) (by decide) (.cons h2051 (.cons h1001 (.cons h2053 (.cons h11689 .nil))))

theorem step11691 (h11690 : Safe .white (position 0x4000000c60600046000706000000000005010000 .black)) : Safe .white (position 0x40000000000004000000c60600006000706000000000005010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(1,3),none⟩,some (position 0x4000000c60600046000706000000000005010000 .black)⟩]) (by decide) (.cons h11690 .nil)

theorem step11692 (h2067 : Safe .white (position 0x4000000c60700046000006000000000005010000 .black)) : Safe .white (position 0x40000000000004000000c60700006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(1,3),none⟩,some (position 0x4000000c60700046000006000000000005010000 .black)⟩]) (by decide) (.cons h2067 .nil)

theorem step11693 (h11688 : Safe .white (position 0x40000000000004000000c60600006000076000000000005010000 .white)) (h11691 : Safe .white (position 0x40000000000004000000c60600006000706000000000005010000 .white)) (h11692 : Safe .white (position 0x40000000000004000000c60700006000006000000000005010000 .white)) (h2353 : Safe .white (position 0x40000000000004000700c60600006000006000000000005010000 .white)) (h2127 : Safe .white (position 0x40000000000004070000c60600006000006000000000005010000 .white)) : Safe .white (position 0x40000000000004000000c60670006000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000000000004000000c60600006000076000000000005010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000000000004000000c60600006000706000000000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000000000004000000c60700006000006000000000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x40000000000004000700c60600006000006000000000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40000000000004070000c60600006000006000000000005010000 .white)⟩]) (by decide) (.cons h11688 (.cons h11691 (.cons h11692 (.cons h2353 (.cons h2127 .nil)))))

theorem step11694 (h11693 : Safe .white (position 0x40000000000004000000c60670006000006000000000005010000 .black)) : Safe .white (position 0x4000000000000c000000c60670006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x40000000000004000000c60670006000006000000000005010000 .black)⟩]) (by decide) (.cons h11693 .nil)

theorem step11695  : Safe .white (position 0x40000000600000c6000706000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step11696 (h2906 : Safe .white (position 0x4000000c60000046000076000000000005010000 .white)) (h2064 : Safe .white (position 0x4000000c60070046000006000000000005010000 .white)) (h2053 : Safe .white (position 0x4000000c60700046000006000000000005010000 .white)) (h11695 : Safe .white (position 0x40000000600000c6000706000000000005010000 .white)) : Safe .white (position 0x4000000c60000046000706000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4000000c60000046000076000000000005010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x4000000c60070046000006000000000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4000000c60700046000006000000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000600000c6000706000000000005010000 .white)⟩]) (by decide) (.cons h2906 (.cons h2064 (.cons h2053 (.cons h11695 .nil))))

theorem step11697 (h11696 : Safe .white (position 0x4000000c60000046000706000000000005010000 .black)) : Safe .white (position 0x40000000000004000000c60000006000706000000000005010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(1,3),none⟩,some (position 0x4000000c60000046000706000000000005010000 .black)⟩]) (by decide) (.cons h11696 .nil)

theorem step11698 (h2904 : Safe .white (position 0x4000000c60000046070006000000000005010000 .black)) : Safe .white (position 0x40000000000004000000c60000006070006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(1,3),none⟩,some (position 0x4000000c60000046070006000000000005010000 .black)⟩]) (by decide) (.cons h2904 .nil)

theorem step11699 (h2908 : Safe .white (position 0x4000000c60070046000006000000000005010000 .black)) : Safe .white (position 0x40000000000004000000c60070006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(1,3),none⟩,some (position 0x4000000c60070046000006000000000005010000 .black)⟩]) (by decide) (.cons h2908 .nil)

theorem step11700 (h2912 : Safe .white (position 0x4007000c60000046000006000000000005010000 .black)) : Safe .white (position 0x40000000000004007000c60000006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(1,3),none⟩,some (position 0x4007000c60000046000006000000000005010000 .black)⟩]) (by decide) (.cons h2912 .nil)

theorem step11701 (h2914 : Safe .white (position 0x4070000c60000046000006000000000005010000 .black)) : Safe .white (position 0x40000000000004070000c60000006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(1,3),none⟩,some (position 0x4070000c60000046000006000000000005010000 .black)⟩]) (by decide) (.cons h2914 .nil)

theorem step11702 (h11697 : Safe .white (position 0x40000000000004000000c60000006000706000000000005010000 .white)) (h11698 : Safe .white (position 0x40000000000004000000c60000006070006000000000005010000 .white)) (h11699 : Safe .white (position 0x40000000000004000000c60070006000006000000000005010000 .white)) (h11700 : Safe .white (position 0x40000000000004007000c60000006000006000000000005010000 .white)) (h11701 : Safe .white (position 0x40000000000004070000c60000006000006000000000005010000 .white)) : Safe .white (position 0x40000000000004000000c60700006000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x40000000000004000000c60000006000706000000000005010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x40000000000004000000c60000006070006000000000005010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x40000000000004000000c60070006000006000000000005010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x40000000000004007000c60000006000006000000000005010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x40000000000004070000c60000006000006000000000005010000 .white)⟩]) (by decide) (.cons h11697 (.cons h11698 (.cons h11699 (.cons h11700 (.cons h11701 .nil)))))

theorem step11703 (h11702 : Safe .white (position 0x40000000000004000000c60700006000006000000000005010000 .black)) : Safe .white (position 0x4000000000000c000000c60700006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x40000000000004000000c60700006000006000000000005010000 .black)⟩]) (by decide) (.cons h11702 .nil)

theorem step11704 (h2071 : Safe .white (position 0x4070000c60600046000006000000000005010000 .black)) : Safe .white (position 0xc070000c60600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x4070000c60600046000006000000000005010000 .black)⟩]) (by decide) (.cons h2071 .nil)

theorem step11705 (h1002 : Safe .white (position 0x700004000000c60600046000006000000000005010000 .white)) (h1010 : Safe .white (position 0x7000004000000c60600046000006000000000005010000 .white)) (h1842 : Safe .white (position 0x7000000000000004000000c60600046000006000000000005010000 .white)) (h1850 : Safe .white (position 0x700000000000000000000004000000c60600046000006000000000005010000 .white)) : Safe .white (position 0x700000000000004000000c60600046000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,6),(4,5),none⟩,some (position 0x700004000000c60600046000006000000000005010000 .white)⟩, ⟨⟨(5,6),(5,5),none⟩,some (position 0x7000004000000c60600046000006000000000005010000 .white)⟩, ⟨⟨(5,6),(6,6),none⟩,some (position 0x7000000000000004000000c60600046000006000000000005010000 .white)⟩, ⟨⟨(5,6),(6,7),none⟩,some (position 0x700000000000000000000004000000c60600046000006000000000005010000 .white)⟩]) (by decide) (.cons h1002 (.cons h1010 (.cons h1842 (.cons h1850 .nil))))

theorem step11706 (h11705 : Safe .white (position 0x700000000000004000000c60600046000006000000000005010000 .black)) : Safe .white (position 0x70000000000000c000000c60600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x700000000000004000000c60600046000006000000000005010000 .black)⟩]) (by decide) (.cons h11705 .nil)

theorem step11707 (h519 : Safe .white (position 0x70000c000000060600066000000000004000005010000 .black)) : Safe .white (position 0x70000c0000000606000c6000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,some (position 0x70000c000000060600066000000000004000005010000 .black)⟩]) (by decide) (.cons h519 .nil)

theorem step11708 (h2310 : Safe .white (position 0xc000700c60600046000006000004000005010000 .white)) (h11704 : Safe .white (position 0xc070000c60600046000006000004000005010000 .white)) (h2136 : Safe .white (position 0x700000c000000c60600046000006000004000005010000 .white)) (h2317 : Safe .white (position 0x700000000000c000000c60600046000006000004000005010000 .white)) (h11706 : Safe .white (position 0x70000000000000c000000c60600046000006000004000005010000 .white)) (h11707 : Safe .white (position 0x70000c0000000606000c6000006000004000005010000 .white)) : Safe .white (position 0x70000c000000c60600046000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0xc000700c60600046000006000004000005010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0xc070000c60600046000006000004000005010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x700000c000000c60600046000006000004000005010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x700000000000c000000c60600046000006000004000005010000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x70000000000000c000000c60600046000006000004000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x70000c0000000606000c6000006000004000005010000 .white)⟩]) (by decide) (.cons h2310 (.cons h11704 (.cons h2136 (.cons h2317 (.cons h11706 (.cons h11707 .nil))))))

theorem step11709 (h11708 : Safe .white (position 0x70000c000000c60600046000006000004000005010000 .black)) : Safe .white (position 0x4000000070000c000000c60600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(1,3),none⟩,some (position 0x70000c000000c60600046000006000004000005010000 .black)⟩]) (by decide) (.cons h11708 .nil)

theorem step11710 (h11694 : Safe .white (position 0x4000000000000c000000c60670006000006000004000005010000 .white)) (h11703 : Safe .white (position 0x4000000000000c000000c60700006000006000004000005010000 .white)) (h11709 : Safe .white (position 0x4000000070000c000000c60600006000006000004000005010000 .white)) (h2133 : Safe .white (position 0x4000007000000c000000c60600006000006000004000005010000 .white)) : Safe .white (position 0x4000000000000c070000c60600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4000000000000c000000c60670006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4000000000000c000000c60700006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x4000000070000c000000c60600006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x4000007000000c000000c60600006000006000004000005010000 .white)⟩]) (by decide) (.cons h11694 (.cons h11703 (.cons h11709 (.cons h2133 .nil))))

theorem step11711 (h11710 : Safe .white (position 0x4000000000000c070000c60600006000006000004000005010000 .black)) : Safe .white (position 0x4000000000000c070000c60600406000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0x4000000000000c070000c60600006000006000004000005010000 .black)⟩]) (by decide) (.cons h11710 .nil)

theorem step11712 (h2133 : Safe .white (position 0x4000007000000c000000c60600006000006000004000005010000 .white)) (h2158 : Safe .white (position 0x704000000000000c000000c60600006000006000004000005010000 .white)) (h2150 : Safe .white (position 0x7004000000000000c000000c60600006000006000004000005010000 .white)) : Safe .white (position 0x4000070000000c000000c60600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(7,5),(6,5),none⟩,some (position 0x4000007000000c000000c60600006000006000004000005010000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x704000000000000c000000c60600006000006000004000005010000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x7004000000000000c000000c60600006000006000004000005010000 .white)⟩]) (by decide) (.cons h2133 (.cons h2158 (.cons h2150 .nil)))

theorem step11713 (h11712 : Safe .white (position 0x4000070000000c000000c60600006000006000004000005010000 .black)) : Safe .white (position 0x4000070000000c000000c60600406000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0x4000070000000c000000c60600006000006000004000005010000 .black)⟩]) (by decide) (.cons h11712 .nil)

theorem step11714 (h11711 : Safe .white (position 0x4000000000000c070000c60600406000006000000000005010000 .white)) (h11713 : Safe .white (position 0x4000070000000c000000c60600406000006000000000005010000 .white)) (h2156 : Safe .white (position 0x704000000000000c000000c60600406000006000000000005010000 .white)) (h2160 : Safe .white (position 0x7004000000000000c000000c60600406000006000000000005010000 .white)) : Safe .white (position 0x4000007000000c000000c60600406000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x4000000000000c070000c60600406000006000000000005010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x4000070000000c000000c60600406000006000000000005010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x704000000000000c000000c60600406000006000000000005010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x7004000000000000c000000c60600406000006000000000005010000 .white)⟩]) (by decide) (.cons h11711 (.cons h11713 (.cons h2156 (.cons h2160 .nil))))

theorem step11715 (h11714 : Safe .white (position 0x4000007000000c000000c60600406000006000000000005010000 .black)) : Safe .white (position 0x4000007000000c000000c60600c06000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(2,3),none⟩,some (position 0x4000007000000c000000c60600406000006000000000005010000 .black)⟩]) (by decide) (.cons h11714 .nil)

theorem step11716 (h11685 : Safe .white (position 0x4000000000000c0700c0c60600006000006000000000005410000 .white)) (h11687 : Safe .white (position 0x4000070000000c0000c0c60600006000006000000000005410000 .white)) (h2110 : Safe .white (position 0x74000000000000c0000c0c60600006000006000000000005410000 .white)) (h2122 : Safe .white (position 0x704000000000000c0000c0c60600006000006000000000005410000 .white)) (h2124 : Safe .white (position 0x7004000000000000c0000c0c60600006000006000000000005410000 .white)) (h11715 : Safe .white (position 0x4000007000000c000000c60600c06000006000000000005410000 .white)) : Safe .white (position 0x4000007000000c0000c0c60600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x4000000000000c0700c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x4000070000000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x74000000000000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x704000000000000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x7004000000000000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000007000000c000000c60600c06000006000000000005410000 .white)⟩]) (by decide) (.cons h11685 (.cons h11687 (.cons h2110 (.cons h2122 (.cons h2124 (.cons h11715 .nil))))))

theorem step11717 (h11716 : Safe .white (position 0x4000007000000c0000c0c60600006000006000000000005410000 .black)) : Safe .white (position 0x7400000c0000c0c60600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,5),(4,6),none⟩,some (position 0x4000007000000c0000c0c60600006000006000000000005410000 .black)⟩]) (by decide) (.cons h11716 .nil)

theorem step11718 (h3219 : Safe .white (position 0x40000070000000000000c0000c0c60600006000006000000000005410000 .white)) (h777 : Safe .white (position 0x40000700000000000000c0000c0c60600006000006000000000005410000 .white)) (h780 : Safe .white (position 0x740000000000000000000c0000c0c60600006000006000000000005410000 .white)) (h794 : Safe .white (position 0x70040000000000000000000c0000c0c60600006000006000000000005410000 .white)) (h251 : Safe .white (position 0x7040000000000000000000c000000c60600c06000006000000000005410000 .white)) : Safe .white (position 0x7040000000000000000000c0000c0c60600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(5,7),(5,6),none⟩,some (position 0x40000070000000000000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(5,7),(6,6),none⟩,some (position 0x40000700000000000000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(5,7),(4,7),none⟩,some (position 0x740000000000000000000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(5,7),(6,7),none⟩,some (position 0x70040000000000000000000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7040000000000000000000c000000c60600c06000006000000000005410000 .white)⟩]) (by decide) (.cons h3219 (.cons h777 (.cons h780 (.cons h794 (.cons h251 .nil)))))

theorem step11719 (h11718 : Safe .white (position 0x7040000000000000000000c0000c0c60600006000006000000000005410000 .black)) : Safe .white (position 0x7000000000000000400000c0000c0c60600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,7),none⟩,some (position 0x7040000000000000000000c0000c0c60600006000006000000000005410000 .black)⟩]) (by decide) (.cons h11718 .nil)

theorem step11720 (h3221 : Safe .white (position 0x470000c0000c0c60600006000006000000000005410000 .white)) (h11587 : Safe .white (position 0x700000c0000c0c60600006000006000000000005410000 .white)) (h11717 : Safe .white (position 0x7400000c0000c0c60600006000006000000000005410000 .white)) (h2050 : Safe .white (position 0x700000000000000400000c0000c0c60600006000006000000000005410000 .white)) (h11719 : Safe .white (position 0x7000000000000000400000c0000c0c60600006000006000000000005410000 .white)) (h2166 : Safe .white (position 0x70000000000000000400000c0000c0c60600006000006000000000005410000 .white)) (h255 : Safe .white (position 0x70000000400000c000000c60600c06000006000000000005410000 .white)) : Safe .white (position 0x70000000400000c0000c0c60600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(5,6),(4,5),none⟩,some (position 0x470000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(5,6),(5,5),none⟩,some (position 0x700000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(5,6),(6,5),none⟩,some (position 0x7400000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(5,6),(4,7),none⟩,some (position 0x700000000000000400000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(5,6),(5,7),none⟩,some (position 0x7000000000000000400000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(5,6),(6,7),none⟩,some (position 0x70000000000000000400000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000000400000c000000c60600c06000006000000000005410000 .white)⟩]) (by decide) (.cons h3221 (.cons h11587 (.cons h11717 (.cons h2050 (.cons h11719 (.cons h2166 (.cons h255 .nil)))))))

theorem step11721 (h11720 : Safe .white (position 0x70000000400000c0000c0c60600006000006000000000005410000 .black)) : Safe .white (position 0x70000000c00000c4000c0c60600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(6,4),(5,5),none⟩,some (position 0x70000000400000c0000c0c60600006000006000000000005410000 .black)⟩]) (by decide) (.cons h11720 .nil)

end ChessBareStrategy
