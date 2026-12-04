import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step1622  : Safe .white (position 0xc000000060604000050006060000070000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1623  : Safe .white (position 0xc000000060604000050006070000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1624  : Safe .white (position 0xc000000060604007050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1625  : Safe .white (position 0xc000000060604700050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1626 (h1620 : Safe .white (position 0xc000000060604000050006060000000700010000 .white)) (h1621 : Safe .white (position 0xc000000060604000050006060000007000010000 .white)) (h1622 : Safe .white (position 0xc000000060604000050006060000070000010000 .white)) (h1623 : Safe .white (position 0xc000000060604000050006070000000000010000 .white)) (h1624 : Safe .white (position 0xc000000060604007050006060000000000010000 .white)) (h1625 : Safe .white (position 0xc000000060604700050006060000000000010000 .white)) : Safe .white (position 0xc000000060604000050006760000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0xc000000060604000050006060000000700010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0xc000000060604000050006060000007000010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0xc000000060604000050006060000070000010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0xc000000060604000050006070000000000010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0xc000000060604007050006060000000000010000 .white)⟩, ⟨⟨(1,2),(2,3),none⟩,some (position 0xc000000060604700050006060000000000010000 .white)⟩]) (by decide) (.cons h1620 (.cons h1621 (.cons h1622 (.cons h1623 (.cons h1624 (.cons h1625 .nil))))))

theorem step1627 (h1626 : Safe .white (position 0xc000000060604000050006760000000000010000 .black)) : Safe .white (position 0xc000000060604000000006760005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(6,2),none⟩,some (position 0xc000000060604000050006760000000000010000 .black)⟩]) (by decide) (.cons h1626 .nil)

theorem step1628 (h1622 : Safe .white (position 0xc000000060604000050006060000070000010000 .white)) (h1625 : Safe .white (position 0xc000000060604700050006060000000000010000 .white)) : Safe .white (position 0xc000000060604000050076060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0xc000000060604000050006060000070000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0xc000000060604700050006060000000000010000 .white)⟩]) (by decide) (.cons h1622 (.cons h1625 .nil))

theorem step1629 (h1628 : Safe .white (position 0xc000000060604000050076060000000000010000 .black)) : Safe .white (position 0xc000000060604000000076060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(6,2),none⟩,some (position 0xc000000060604000050076060000000000010000 .black)⟩]) (by decide) (.cons h1628 .nil)

theorem step1630  : Safe .white (position 0xc000000760604000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1631  : Safe .white (position 0x7c000000060604000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1632  : Safe .white (position 0x700c000000060604000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1633 (h1624 : Safe .white (position 0xc000000060604007050006060000000000010000 .white)) (h1625 : Safe .white (position 0xc000000060604700050006060000000000010000 .white)) (h1630 : Safe .white (position 0xc000000760604000050006060000000000010000 .white)) (h1631 : Safe .white (position 0x7c000000060604000050006060000000000010000 .white)) (h1632 : Safe .white (position 0x700c000000060604000050006060000000000010000 .white)) : Safe .white (position 0xc000007060604000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,4),(0,3),none⟩,some (position 0xc000000060604007050006060000000000010000 .white)⟩, ⟨⟨(1,4),(2,3),none⟩,some (position 0xc000000060604700050006060000000000010000 .white)⟩, ⟨⟨(1,4),(0,4),none⟩,some (position 0xc000000760604000050006060000000000010000 .white)⟩, ⟨⟨(1,4),(0,5),none⟩,some (position 0x7c000000060604000050006060000000000010000 .white)⟩, ⟨⟨(1,4),(2,5),none⟩,some (position 0x700c000000060604000050006060000000000010000 .white)⟩]) (by decide) (.cons h1624 (.cons h1625 (.cons h1630 (.cons h1631 (.cons h1632 .nil)))))

theorem step1634 (h1633 : Safe .white (position 0xc000007060604000050006060000000000010000 .black)) : Safe .white (position 0xc000007060604000000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(6,2),none⟩,some (position 0xc000007060604000050006060000000000010000 .black)⟩]) (by decide) (.cons h1633 .nil)

theorem step1635  : Safe .white (position 0x7000c000000060604000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1636  : Safe .white (position 0x70000c000000060604000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1637 (h1625 : Safe .white (position 0xc000000060604700050006060000000000010000 .white)) (h1632 : Safe .white (position 0x700c000000060604000050006060000000000010000 .white)) (h1635 : Safe .white (position 0x7000c000000060604000050006060000000000010000 .white)) (h1636 : Safe .white (position 0x70000c000000060604000050006060000000000010000 .white)) : Safe .white (position 0xc000700060604000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0xc000000060604700050006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x700c000000060604000050006060000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x7000c000000060604000050006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70000c000000060604000050006060000000000010000 .white)⟩]) (by decide) (.cons h1625 (.cons h1632 (.cons h1635 (.cons h1636 .nil))))

theorem step1638 (h1637 : Safe .white (position 0xc000700060604000050006060000000000010000 .black)) : Safe .white (position 0xc000700060604000000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(6,2),none⟩,some (position 0xc000700060604000050006060000000000010000 .black)⟩]) (by decide) (.cons h1637 .nil)

theorem step1639 (h1627 : Safe .white (position 0xc000000060604000000006760005000000010000 .white)) (h1629 : Safe .white (position 0xc000000060604000000076060005000000010000 .white)) (h1634 : Safe .white (position 0xc000007060604000000006060005000000010000 .white)) (h1638 : Safe .white (position 0xc000700060604000000006060005000000010000 .white)) : Safe .white (position 0xc000000060604700000006060005000000010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(1,2),none⟩,some (position 0xc000000060604000000006760005000000010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0xc000000060604000000076060005000000010000 .white)⟩, ⟨⟨(2,3),(1,4),none⟩,some (position 0xc000007060604000000006060005000000010000 .white)⟩, ⟨⟨(2,3),(3,4),none⟩,some (position 0xc000700060604000000006060005000000010000 .white)⟩]) (by decide) (.cons h1627 (.cons h1629 (.cons h1634 (.cons h1638 .nil))))

theorem step1640 (h1639 : Safe .white (position 0xc000000060604700000006060005000000010000 .black)) : Safe .white (position 0xc000000060604700000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(4,1),none⟩,some (position 0xc000000060604700000006060005000000010000 .black)⟩]) (by decide) (.cons h1639 .nil)

theorem step1641 (h511 : Safe .white (position 0xc000000060704000000006060004000005010000 .white)) (h369 : Safe .white (position 0xc000700060604000000006060004000005010000 .white)) (h573 : Safe .white (position 0xc070000060604000000006060004000005010000 .white)) : Safe .white (position 0xc000000060674000000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(5,3),none⟩,some (position 0xc000000060704000000006060004000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0xc000700060604000000006060004000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0xc070000060604000000006060004000005010000 .white)⟩]) (by decide) (.cons h511 (.cons h369 (.cons h573 .nil)))

theorem step1642 (h1641 : Safe .white (position 0xc000000060674000000006060004000005010000 .black)) : Safe .white (position 0xc000000060674400000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0xc000000060674000000006060004000005010000 .black)⟩]) (by decide) (.cons h1641 .nil)

theorem step1643 (h1640 : Safe .white (position 0xc000000060604700000006060000000005010000 .white)) (h1642 : Safe .white (position 0xc000000060674400000006060000000005010000 .white)) (h422 : Safe .white (position 0x700c000000060604400000006060000000005010000 .white)) (h376 : Safe .white (position 0x7000c000000060604400000006060000000005010000 .white)) : Safe .white (position 0xc000700060604400000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0xc000000060604700000006060000000005010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0xc000000060674400000006060000000005010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x700c000000060604400000006060000000005010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x7000c000000060604400000006060000000005010000 .white)⟩]) (by decide) (.cons h1640 (.cons h1642 (.cons h422 (.cons h376 .nil))))

theorem step1644 (h1643 : Safe .white (position 0xc000700060604400000006060000000005010000 .black)) : Safe .white (position 0x4c000700060604c00000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,some (position 0xc000700060604400000006060000000005010000 .black)⟩]) (by decide) (.cons h1643 .nil)

theorem step1645 (h1607 : Safe .white (position 0x4c0000c0060674000000006060000000005010000 .white)) (h395 : Safe .white (position 0x704c0000c0060604000000006060000000005010000 .white)) (h338 : Safe .white (position 0x7004c0000c0060604000000006060000000005010000 .white)) (h406 : Safe .white (position 0x70004c0000c0060604000000006060000000005010000 .white)) (h1619 : Safe .white (position 0x4c00070006060c000000006060000000005010000 .white)) (h1644 : Safe .white (position 0x4c000700060604c00000006060000000005010000 .white)) : Safe .white (position 0x4c0007c0060604000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0x4c0000c0060674000000006060000000005010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x704c0000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x7004c0000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70004c0000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x4c00070006060c000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4c000700060604c00000006060000000005010000 .white)⟩]) (by decide) (.cons h1607 (.cons h395 (.cons h338 (.cons h406 (.cons h1619 (.cons h1644 .nil))))))

theorem step1646 (h1645 : Safe .white (position 0x4c0007c0060604000000006060000000005010000 .black)) : Safe .white (position 0xcc0007c0060604000000006060000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(0,5),none⟩,some (position 0x4c0007c0060604000000006060000000005010000 .black)⟩]) (by decide) (.cons h1645 .nil)

theorem step1647  : Safe .white (position 0xc000040060000000000006060704000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1648  : Safe .white (position 0xc000040060000000000006067004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1649  : Safe .white (position 0xc000040070000000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1650 (h1647 : Safe .white (position 0xc000040060000000000006060704000005010000 .white)) (h1648 : Safe .white (position 0xc000040060000000000006067004000005010000 .white)) (h294 : Safe .white (position 0xc000040060700000000006060004000005010000 .white)) (h1649 : Safe .white (position 0xc000040070000000000006060004000005010000 .white)) : Safe .white (position 0xc000040060000000070006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0xc000040060000000000006060704000005010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc000040060000000000006067004000005010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc000040060700000000006060004000005010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc000040070000000000006060004000005010000 .white)⟩]) (by decide) (.cons h1647 (.cons h1648 (.cons h294 (.cons h1649 .nil))))

theorem step1651 (h1650 : Safe .white (position 0xc000040060000000070006060004000005010000 .black)) : Safe .white (position 0x4c000040060000000070006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000040060000000070006060004000005010000 .black)⟩]) (by decide) (.cons h1650 .nil)

theorem step1652  : Safe .white (position 0xc000740060000000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1653 (h294 : Safe .white (position 0xc000040060700000000006060004000005010000 .white)) (h1652 : Safe .white (position 0xc000740060000000000006060004000005010000 .white)) (h477 : Safe .white (position 0xc007040060000000000006060004000005010000 .white)) (h478 : Safe .white (position 0xc070040060000000000006060004000005010000 .white)) : Safe .white (position 0xc000040060070000000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(5,3),none⟩,some (position 0xc000040060700000000006060004000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0xc000740060000000000006060004000005010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0xc007040060000000000006060004000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0xc070040060000000000006060004000005010000 .white)⟩]) (by decide) (.cons h294 (.cons h1652 (.cons h477 (.cons h478 .nil))))

theorem step1654 (h1653 : Safe .white (position 0xc000040060070000000006060004000005010000 .black)) : Safe .white (position 0x4c000040060070000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000040060070000000006060004000005010000 .black)⟩]) (by decide) (.cons h1653 .nil)

theorem step1655 (h475 : Safe .white (position 0xc000040060000000070006060004000005010000 .white)) (h294 : Safe .white (position 0xc000040060700000000006060004000005010000 .white)) (h1649 : Safe .white (position 0xc000040070000000000006060004000005010000 .white)) (h478 : Safe .white (position 0xc070040060000000000006060004000005010000 .white)) : Safe .white (position 0xc000040067000000000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc000040060000000070006060004000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc000040060700000000006060004000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc000040070000000000006060004000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0xc070040060000000000006060004000005010000 .white)⟩]) (by decide) (.cons h475 (.cons h294 (.cons h1649 (.cons h478 .nil))))

theorem step1656 (h1655 : Safe .white (position 0xc000040067000000000006060004000005010000 .black)) : Safe .white (position 0x4c000040067000000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000040067000000000006060004000005010000 .black)⟩]) (by decide) (.cons h1655 .nil)

theorem step1657  : Safe .white (position 0x70000c000040060000000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1658  : Safe .white (position 0x700000c000040060000000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1659 (h476 : Safe .white (position 0xc000040060070000000006060004000005010000 .white)) (h294 : Safe .white (position 0xc000040060700000000006060004000005010000 .white)) (h1652 : Safe .white (position 0xc000740060000000000006060004000005010000 .white)) (h478 : Safe .white (position 0xc070040060000000000006060004000005010000 .white)) (h1657 : Safe .white (position 0x70000c000040060000000000006060004000005010000 .white)) (h1658 : Safe .white (position 0x700000c000040060000000000006060004000005010000 .white)) : Safe .white (position 0xc007040060000000000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0xc000040060070000000006060004000005010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0xc000040060700000000006060004000005010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0xc000740060000000000006060004000005010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0xc070040060000000000006060004000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x70000c000040060000000000006060004000005010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x700000c000040060000000000006060004000005010000 .white)⟩]) (by decide) (.cons h476 (.cons h294 (.cons h1652 (.cons h478 (.cons h1657 (.cons h1658 .nil))))))

theorem step1660 (h1659 : Safe .white (position 0xc007040060000000000006060004000005010000 .black)) : Safe .white (position 0x4c007040060000000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc007040060000000000006060004000005010000 .black)⟩]) (by decide) (.cons h1659 .nil)

theorem step1661  : Safe .white (position 0x7000000c000040060000000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1662 (h476 : Safe .white (position 0xc000040060070000000006060004000005010000 .white)) (h294 : Safe .white (position 0xc000040060700000000006060004000005010000 .white)) (h477 : Safe .white (position 0xc007040060000000000006060004000005010000 .white)) (h1657 : Safe .white (position 0x70000c000040060000000000006060004000005010000 .white)) (h1658 : Safe .white (position 0x700000c000040060000000000006060004000005010000 .white)) (h1661 : Safe .white (position 0x7000000c000040060000000000006060004000005010000 .white)) : Safe .white (position 0xc070040060000000000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc000040060070000000006060004000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc000040060700000000006060004000005010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0xc007040060000000000006060004000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c000040060000000000006060004000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c000040060000000000006060004000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000040060000000000006060004000005010000 .white)⟩]) (by decide) (.cons h476 (.cons h294 (.cons h477 (.cons h1657 (.cons h1658 (.cons h1661 .nil))))))

theorem step1663 (h1662 : Safe .white (position 0xc070040060000000000006060004000005010000 .black)) : Safe .white (position 0x4c070040060000000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc070040060000000000006060004000005010000 .black)⟩]) (by decide) (.cons h1662 .nil)

theorem step1664 (h1651 : Safe .white (position 0x4c000040060000000070006060000000005010000 .white)) (h1654 : Safe .white (position 0x4c000040060070000000006060000000005010000 .white)) (h1656 : Safe .white (position 0x4c000040067000000000006060000000005010000 .white)) (h1660 : Safe .white (position 0x4c007040060000000000006060000000005010000 .white)) (h1663 : Safe .white (position 0x4c070040060000000000006060000000005010000 .white)) : Safe .white (position 0x4c000040060700000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(6,2),none⟩,some (position 0x4c000040060000000070006060000000005010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x4c000040060070000000006060000000005010000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0x4c000040067000000000006060000000005010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x4c007040060000000000006060000000005010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x4c070040060000000000006060000000005010000 .white)⟩]) (by decide) (.cons h1651 (.cons h1654 (.cons h1656 (.cons h1660 (.cons h1663 .nil)))))

theorem step1665 (h1664 : Safe .white (position 0x4c000040060700000000006060000000005010000 .black)) : Safe .white (position 0x4c0000c0060704000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,some (position 0x4c000040060700000000006060000000005010000 .black)⟩]) (by decide) (.cons h1664 .nil)

theorem step1666  : Safe .white (position 0xc000040060600000000006060704000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1667  : Safe .white (position 0xc000040060600000000006067004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1668 (h1666 : Safe .white (position 0xc000040060600000000006060704000005010000 .white)) (h1667 : Safe .white (position 0xc000040060600000000006067004000005010000 .white)) (h294 : Safe .white (position 0xc000040060700000000006060004000005010000 .white)) (h482 : Safe .white (position 0xc000040070600000000006060004000005010000 .white)) : Safe .white (position 0xc000040060600000070006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0xc000040060600000000006060704000005010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc000040060600000000006067004000005010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc000040060700000000006060004000005010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc000040070600000000006060004000005010000 .white)⟩]) (by decide) (.cons h1666 (.cons h1667 (.cons h294 (.cons h482 .nil))))

theorem step1669 (h1668 : Safe .white (position 0xc000040060600000070006060004000005010000 .black)) : Safe .white (position 0x4c000040060600000070006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000040060600000070006060004000005010000 .black)⟩]) (by decide) (.cons h1668 .nil)

theorem step1670  : Safe .white (position 0xc000040000600000070006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1671 (h1670 : Safe .white (position 0xc000040000600000070006060004000005010000 .white)) : Safe .white (position 0xc000040070600000000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0xc000040000600000070006060004000005010000 .white)⟩]) (by decide) (.cons h1670 .nil)

theorem step1672 (h1671 : Safe .white (position 0xc000040070600000000006060004000005010000 .black)) : Safe .white (position 0x4c000040070600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000040070600000000006060004000005010000 .black)⟩]) (by decide) (.cons h1671 .nil)

theorem step1673 (h1669 : Safe .white (position 0x4c000040060600000070006060000000005010000 .white)) (h480 : Safe .white (position 0x4c000040060700000000006060000000005010000 .white)) (h1672 : Safe .white (position 0x4c000040070600000000006060000000005010000 .white)) (h398 : Safe .white (position 0x4c070040060600000000006060000000005010000 .white)) : Safe .white (position 0x4c000040067600000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x4c000040060600000070006060000000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x4c000040060700000000006060000000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x4c000040070600000000006060000000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x4c070040060600000000006060000000005010000 .white)⟩]) (by decide) (.cons h1669 (.cons h480 (.cons h1672 (.cons h398 .nil))))

theorem step1674 (h1673 : Safe .white (position 0x4c000040067600000000006060000000005010000 .black)) : Safe .white (position 0x4c0000c0067604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,some (position 0x4c000040067600000000006060000000005010000 .black)⟩]) (by decide) (.cons h1673 .nil)

theorem step1675  : Safe .white (position 0xc000000060006000000700060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1676  : Safe .white (position 0xc000000060006000070000060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1677  : Safe .white (position 0xc000000060076000000000060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1678  : Safe .white (position 0xc070000060006000000000060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1679 (h1675 : Safe .white (position 0xc000000060006000000700060004000005010000 .white)) (h1676 : Safe .white (position 0xc000000060006000070000060004000005010000 .white)) (h1677 : Safe .white (position 0xc000000060076000000000060004000005010000 .white)) (h1678 : Safe .white (position 0xc070000060006000000000060004000005010000 .white)) : Safe .white (position 0xc000000060706000000000060004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc000000060006000000700060004000005010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc000000060006000070000060004000005010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc000000060076000000000060004000005010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0xc070000060006000000000060004000005010000 .white)⟩]) (by decide) (.cons h1675 (.cons h1676 (.cons h1677 (.cons h1678 .nil))))

theorem step1680 (h1679 : Safe .white (position 0xc000000060706000000000060004000005010000 .black)) : Safe .white (position 0x4c000000060706000000000060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000000060706000000000060004000005010000 .black)⟩]) (by decide) (.cons h1679 .nil)

theorem step1681  : Safe .white (position 0xc000000060606000070000060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1682  : Safe .white (position 0xc000000070606000000000060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1683 (h1681 : Safe .white (position 0xc000000060606000070000060004000005010000 .white)) (h498 : Safe .white (position 0xc000000060706000000000060004000005010000 .white)) (h1682 : Safe .white (position 0xc000000070606000000000060004000005010000 .white)) (h411 : Safe .white (position 0xc070000060606000000000060004000005010000 .white)) : Safe .white (position 0xc000000067606000000000060004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc000000060606000070000060004000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc000000060706000000000060004000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc000000070606000000000060004000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0xc070000060606000000000060004000005010000 .white)⟩]) (by decide) (.cons h1681 (.cons h498 (.cons h1682 (.cons h411 .nil))))

theorem step1684 (h1683 : Safe .white (position 0xc000000067606000000000060004000005010000 .black)) : Safe .white (position 0x4c000000067606000000000060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000000067606000000000060004000005010000 .black)⟩]) (by decide) (.cons h1683 .nil)

theorem step1685 (h1617 : Safe .white (position 0x4c000000060676000000000060000000005010000 .white)) (h1680 : Safe .white (position 0x4c000000060706000000000060000000005010000 .white)) (h1684 : Safe .white (position 0x4c000000067606000000000060000000005010000 .white)) (h415 : Safe .white (position 0x70004c000000060606000000000060000000005010000 .white)) (h504 : Safe .white (position 0x700004c000000060606000000000060000000005010000 .white)) (h565 : Safe .white (position 0x7000004c000000060606000000000060000000005010000 .white)) : Safe .white (position 0x4c070000060606000000000060000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4c000000060676000000000060000000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4c000000060706000000000060000000005010000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x4c000000067606000000000060000000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70004c000000060606000000000060000000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700004c000000060606000000000060000000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000004c000000060606000000000060000000005010000 .white)⟩]) (by decide) (.cons h1617 (.cons h1680 (.cons h1684 (.cons h415 (.cons h504 (.cons h565 .nil))))))

theorem step1686 (h1685 : Safe .white (position 0x4c070000060606000000000060000000005010000 .black)) : Safe .white (position 0x4c07000006060c000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,some (position 0x4c070000060606000000000060000000005010000 .black)⟩]) (by decide) (.cons h1685 .nil)

theorem step1687  : Safe .white (position 0xc000000060004000070006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1688  : Safe .white (position 0xc000000060074000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1689  : Safe .white (position 0xc070000060004000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1690 (h1687 : Safe .white (position 0xc000000060004000070006060004000005010000 .white)) (h1688 : Safe .white (position 0xc000000060074000000006060004000005010000 .white)) (h1689 : Safe .white (position 0xc070000060004000000006060004000005010000 .white)) : Safe .white (position 0xc000000060704000000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(6,2),none⟩,some (position 0xc000000060004000070006060004000005010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc000000060074000000006060004000005010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0xc070000060004000000006060004000005010000 .white)⟩]) (by decide) (.cons h1687 (.cons h1688 (.cons h1689 .nil)))

theorem step1691 (h1690 : Safe .white (position 0xc000000060704000000006060004000005010000 .black)) : Safe .white (position 0xc000000060704400000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0xc000000060704000000006060004000005010000 .black)⟩]) (by decide) (.cons h1690 .nil)

theorem step1692  : Safe .white (position 0x40000000000000c000000060604000070006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1693  : Safe .white (position 0x40000000000000c000000060704000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1694  : Safe .white (position 0x40000000000000c000000070604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1695  : Safe .white (position 0x40000000000000c070000060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1696 (h1692 : Safe .white (position 0x40000000000000c000000060604000070006060000000005010000 .white)) (h1693 : Safe .white (position 0x40000000000000c000000060704000000006060000000005010000 .white)) (h1694 : Safe .white (position 0x40000000000000c000000070604000000006060000000005010000 .white)) (h1695 : Safe .white (position 0x40000000000000c070000060604000000006060000000005010000 .white)) : Safe .white (position 0x40000000000000c000000067604000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x40000000000000c000000060604000070006060000000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x40000000000000c000000060704000000006060000000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x40000000000000c000000070604000000006060000000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x40000000000000c070000060604000000006060000000005010000 .white)⟩]) (by decide) (.cons h1692 (.cons h1693 (.cons h1694 (.cons h1695 .nil))))

theorem step1697 (h1696 : Safe .white (position 0x40000000000000c000000067604000000006060000000005010000 .black)) : Safe .white (position 0xc000000067604400000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(5,6),none⟩,some (position 0x40000000000000c000000067604000000006060000000005010000 .black)⟩]) (by decide) (.cons h1696 .nil)

theorem step1698 (h1642 : Safe .white (position 0xc000000060674400000006060000000005010000 .white)) (h1691 : Safe .white (position 0xc000000060704400000006060000000005010000 .white)) (h1697 : Safe .white (position 0xc000000067604400000006060000000005010000 .white)) (h577 : Safe .white (position 0x7000000c000000060604400000006060000000005010000 .white)) : Safe .white (position 0xc070000060604400000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc000000060674400000006060000000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc000000060704400000006060000000005010000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc000000067604400000006060000000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000000060604400000006060000000005010000 .white)⟩]) (by decide) (.cons h1642 (.cons h1691 (.cons h1697 (.cons h577 .nil))))

theorem step1699 (h1698 : Safe .white (position 0xc070000060604400000006060000000005010000 .black)) : Safe .white (position 0x4c070000060604c00000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,some (position 0xc070000060604400000006060000000005010000 .black)⟩]) (by decide) (.cons h1698 .nil)

theorem step1700 (h1607 : Safe .white (position 0x4c0000c0060674000000006060000000005010000 .white)) (h1665 : Safe .white (position 0x4c0000c0060704000000006060000000005010000 .white)) (h1674 : Safe .white (position 0x4c0000c0067604000000006060000000005010000 .white)) (h406 : Safe .white (position 0x70004c0000c0060604000000006060000000005010000 .white)) (h557 : Safe .white (position 0x7000004c0000c0060604000000006060000000005010000 .white)) (h1686 : Safe .white (position 0x4c07000006060c000000006060000000005010000 .white)) (h1699 : Safe .white (position 0x4c070000060604c00000006060000000005010000 .white)) : Safe .white (position 0x4c0700c0060604000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4c0000c0060674000000006060000000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4c0000c0060704000000006060000000005010000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x4c0000c0067604000000006060000000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70004c0000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000004c0000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x4c07000006060c000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4c070000060604c00000006060000000005010000 .white)⟩]) (by decide) (.cons h1607 (.cons h1665 (.cons h1674 (.cons h406 (.cons h557 (.cons h1686 (.cons h1699 .nil)))))))

theorem step1701 (h1700 : Safe .white (position 0x4c0700c0060604000000006060000000005010000 .black)) : Safe .white (position 0xcc0700c0060604000000006060000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(0,5),none⟩,some (position 0x4c0700c0060604000000006060000000005010000 .black)⟩]) (by decide) (.cons h1700 .nil)

theorem step1702 (h57 : Safe .white (position 0xc000000060670000000006060004000005010000 .white)) (h221 : Safe .white (position 0xc000070060600000000006060004000005010000 .white)) (h300 : Safe .white (position 0x700c000000060600000000006060004000005010000 .white)) (h65 : Safe .white (position 0x7000c000000060600000000006060004000005010000 .white)) (h59 : Safe .white (position 0x70000c000000060600000000006060004000005010000 .white)) : Safe .white (position 0xc000700060600000000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0xc000000060670000000006060004000005010000 .white)⟩, ⟨⟨(3,4),(2,4),none⟩,some (position 0xc000070060600000000006060004000005010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x700c000000060600000000006060004000005010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x7000c000000060600000000006060004000005010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70000c000000060600000000006060004000005010000 .white)⟩]) (by decide) (.cons h57 (.cons h221 (.cons h300 (.cons h65 (.cons h59 .nil)))))

theorem step1703 (h1702 : Safe .white (position 0xc000700060600000000006060004000005010000 .black)) : Safe .white (position 0x4c000700060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc000700060600000000006060004000005010000 .black)⟩]) (by decide) (.cons h1702 .nil)

theorem step1704  : Safe .white (position 0xc000000760600000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1705  : Safe .white (position 0x700000000c000000060600000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1706  : Safe .white (position 0x7000000000c000000060600000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1707  : Safe .white (position 0x70000000000c000000060600000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step1708 (h1704 : Safe .white (position 0xc000000760600000000006060004000005010000 .white)) (h221 : Safe .white (position 0xc000070060600000000006060004000005010000 .white)) (h300 : Safe .white (position 0x700c000000060600000000006060004000005010000 .white)) (h1705 : Safe .white (position 0x700000000c000000060600000000006060004000005010000 .white)) (h1706 : Safe .white (position 0x7000000000c000000060600000000006060004000005010000 .white)) (h1707 : Safe .white (position 0x70000000000c000000060600000000006060004000005010000 .white)) : Safe .white (position 0x70c000000060600000000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,some (position 0xc000000760600000000006060004000005010000 .white)⟩, ⟨⟨(1,5),(2,4),none⟩,some (position 0xc000070060600000000006060004000005010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x700c000000060600000000006060004000005010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x700000000c000000060600000000006060004000005010000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x7000000000c000000060600000000006060004000005010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x70000000000c000000060600000000006060004000005010000 .white)⟩]) (by decide) (.cons h1704 (.cons h221 (.cons h300 (.cons h1705 (.cons h1706 (.cons h1707 .nil))))))

theorem step1709 (h1708 : Safe .white (position 0x70c000000060600000000006060004000005010000 .black)) : Safe .white (position 0x74c000000060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0x70c000000060600000000006060004000005010000 .black)⟩]) (by decide) (.cons h1708 .nil)

theorem step1710 (h221 : Safe .white (position 0xc000070060600000000006060004000005010000 .white)) (h63 : Safe .white (position 0xc000700060600000000006060004000005010000 .white)) (h299 : Safe .white (position 0x70c000000060600000000006060004000005010000 .white)) (h65 : Safe .white (position 0x7000c000000060600000000006060004000005010000 .white)) (h1706 : Safe .white (position 0x7000000000c000000060600000000006060004000005010000 .white)) (h1707 : Safe .white (position 0x70000000000c000000060600000000006060004000005010000 .white)) (h66 : Safe .white (position 0x700000000000c000000060600000000006060004000005010000 .white)) : Safe .white (position 0x700c000000060600000000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(2,4),none⟩,some (position 0xc000070060600000000006060004000005010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0xc000700060600000000006060004000005010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x70c000000060600000000006060004000005010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x7000c000000060600000000006060004000005010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x7000000000c000000060600000000006060004000005010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x70000000000c000000060600000000006060004000005010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x700000000000c000000060600000000006060004000005010000 .white)⟩]) (by decide) (.cons h221 (.cons h63 (.cons h299 (.cons h65 (.cons h1706 (.cons h1707 (.cons h66 .nil)))))))

theorem step1711 (h1710 : Safe .white (position 0x700c000000060600000000006060004000005010000 .black)) : Safe .white (position 0x704c000000060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0x700c000000060600000000006060004000005010000 .black)⟩]) (by decide) (.cons h1710 .nil)

theorem step1712 (h221 : Safe .white (position 0xc000070060600000000006060004000005010000 .white)) (h63 : Safe .white (position 0xc000700060600000000006060004000005010000 .white)) (h300 : Safe .white (position 0x700c000000060600000000006060004000005010000 .white)) (h59 : Safe .white (position 0x70000c000000060600000000006060004000005010000 .white)) (h1707 : Safe .white (position 0x70000000000c000000060600000000006060004000005010000 .white)) (h66 : Safe .white (position 0x700000000000c000000060600000000006060004000005010000 .white)) (h67 : Safe .white (position 0x7000000000000c000000060600000000006060004000005010000 .white)) : Safe .white (position 0x7000c000000060600000000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(2,4),none⟩,some (position 0xc000070060600000000006060004000005010000 .white)⟩, ⟨⟨(3,5),(3,4),none⟩,some (position 0xc000700060600000000006060004000005010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x700c000000060600000000006060004000005010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x70000c000000060600000000006060004000005010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x70000000000c000000060600000000006060004000005010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x700000000000c000000060600000000006060004000005010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x7000000000000c000000060600000000006060004000005010000 .white)⟩]) (by decide) (.cons h221 (.cons h63 (.cons h300 (.cons h59 (.cons h1707 (.cons h66 (.cons h67 .nil)))))))

theorem step1713 (h1712 : Safe .white (position 0x7000c000000060600000000006060004000005010000 .black)) : Safe .white (position 0x7004c000000060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0x7000c000000060600000000006060004000005010000 .black)⟩]) (by decide) (.cons h1712 .nil)

theorem step1714 (h1703 : Safe .white (position 0x4c000700060600000000006060000000005010000 .white)) (h1709 : Safe .white (position 0x74c000000060600000000006060000000005010000 .white)) (h1711 : Safe .white (position 0x704c000000060600000000006060000000005010000 .white)) (h1713 : Safe .white (position 0x7004c000000060600000000006060000000005010000 .white)) : Safe .white (position 0x4c000070060600000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,4),(3,4),none⟩,some (position 0x4c000700060600000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(1,5),none⟩,some (position 0x74c000000060600000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,5),none⟩,some (position 0x704c000000060600000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(3,5),none⟩,some (position 0x7004c000000060600000000006060000000005010000 .white)⟩]) (by decide) (.cons h1703 (.cons h1709 (.cons h1711 (.cons h1713 .nil))))

theorem step1715 (h1714 : Safe .white (position 0x4c000070060600000000006060000000005010000 .black)) : Safe .white (position 0xcc000070060600000000006060000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(0,5),none⟩,some (position 0x4c000070060600000000006060000000005010000 .black)⟩]) (by decide) (.cons h1714 .nil)

theorem step1716 (h310 : Safe .white (position 0x4c000740060600000000006060000000005010000 .black)) : Safe .white (position 0xcc000740060600000000006060000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(0,5),none⟩,some (position 0x4c000740060600000000006060000000005010000 .black)⟩]) (by decide) (.cons h310 .nil)

theorem step1717 (h394 : Safe .white (position 0x704c000040060600000000006060000000005010000 .black)) : Safe .white (position 0x70cc000040060600000000006060000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(0,5),none⟩,some (position 0x704c000040060600000000006060000000005010000 .black)⟩]) (by decide) (.cons h394 .nil)

theorem step1718 (h405 : Safe .white (position 0x70004c000040060600000000006060000000005010000 .black)) : Safe .white (position 0x7000cc000040060600000000006060000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(0,5),none⟩,some (position 0x70004c000040060600000000006060000000005010000 .black)⟩]) (by decide) (.cons h405 .nil)

theorem step1719 (h342 : Safe .white (position 0x70000000004c000040060600000000006060000000005010000 .black)) : Safe .white (position 0x7000000000cc000040060600000000006060000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(0,5),none⟩,some (position 0x70000000004c000040060600000000006060000000005010000 .black)⟩]) (by decide) (.cons h342 .nil)

theorem step1720 (h346 : Safe .white (position 0x700000000004c000040060600000000006060000000005010000 .black)) : Safe .white (position 0x70000000000cc000040060600000000006060000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(0,5),none⟩,some (position 0x700000000004c000040060600000000006060000000005010000 .black)⟩]) (by decide) (.cons h346 .nil)

theorem step1721 (h1715 : Safe .white (position 0xcc000070060600000000006060000000005410000 .white)) (h1716 : Safe .white (position 0xcc000740060600000000006060000000005410000 .white)) (h1717 : Safe .white (position 0x70cc000040060600000000006060000000005410000 .white)) (h1718 : Safe .white (position 0x7000cc000040060600000000006060000000005410000 .white)) (h1719 : Safe .white (position 0x7000000000cc000040060600000000006060000000005410000 .white)) (h1720 : Safe .white (position 0x70000000000cc000040060600000000006060000000005410000 .white)) : Safe .white (position 0x700cc000040060600000000006060000000005410000 .black) :=
  node_sound (es := [⟨⟨(3,5),(2,4),none⟩,some (position 0xcc000070060600000000006060000000005410000 .white)⟩, ⟨⟨(3,5),(3,4),none⟩,some (position 0xcc000740060600000000006060000000005410000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x70cc000040060600000000006060000000005410000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000cc000040060600000000006060000000005410000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000cc000040060600000000006060000000005410000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000cc000040060600000000006060000000005410000 .white)⟩]) (by decide) (.cons h1715 (.cons h1716 (.cons h1717 (.cons h1718 (.cons h1719 (.cons h1720 .nil))))))

end ChessEarlierStrategy
