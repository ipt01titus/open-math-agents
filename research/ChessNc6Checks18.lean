import ChessNc6Positions

namespace ChessNc6Mate
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMateDag
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def es1620 : List Edge := [⟨⟨(5,4),(6,5),none⟩,p1185,1⟩]
theorem c1620 (h_0 : Good 1 p1185) : Good 2 p1620 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 1 es1620 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1621 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p985,1⟩]
theorem c1621 (h_0 : Good 1 p985) : Good 2 p1621 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1621 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1622 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p986,1⟩]
theorem c1622 (h_0 : Good 1 p986) : Good 2 p1622 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1622 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1623 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1043,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1188,1⟩]
theorem c1623 (h_0 : Good 1 p1043) (h_1 : Good 1 p1188) : Good 2 p1623 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1623 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1624 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1046,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1189,1⟩]
theorem c1624 (h_0 : Good 1 p1046) (h_1 : Good 1 p1189) : Good 2 p1624 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1624 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1625 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1048,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1190,1⟩]
theorem c1625 (h_0 : Good 1 p1048) (h_1 : Good 1 p1190) : Good 2 p1625 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1625 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1626 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p987,1⟩]
theorem c1626 (h_0 : Good 1 p987) : Good 2 p1626 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1626 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1627 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p988,1⟩]
theorem c1627 (h_0 : Good 1 p988) : Good 2 p1627 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1627 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1628 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1052,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1192,1⟩]
theorem c1628 (h_0 : Good 1 p1052) (h_1 : Good 1 p1192) : Good 2 p1628 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1628 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1629 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1054,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1193,1⟩]
theorem c1629 (h_0 : Good 1 p1054) (h_1 : Good 1 p1193) : Good 2 p1629 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1629 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1630 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1055,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1194,1⟩]
theorem c1630 (h_0 : Good 1 p1055) (h_1 : Good 1 p1194) : Good 2 p1630 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1630 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1631 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p989,1⟩]
theorem c1631 (h_0 : Good 1 p989) : Good 2 p1631 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1631 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1632 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p990,1⟩]
theorem c1632 (h_0 : Good 1 p990) : Good 2 p1632 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1632 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1633 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p991,1⟩]
theorem c1633 (h_0 : Good 1 p991) : Good 2 p1633 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1633 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1634 : List Edge := [⟨⟨(6,3),(6,4),none⟩,p1200,1⟩, ⟨⟨(6,3),(7,3),none⟩,p1201,1⟩]
theorem c1634 (h_0 : Good 1 p1200) (h_1 : Good 1 p1201) : Good 2 p1634 :=
  reply (sample := ⟨(6,3),(6,4),none⟩) 1 es1634 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1635 : List Edge := [⟨⟨(6,4),(6,3),none⟩,p1202,1⟩]
theorem c1635 (h_0 : Good 1 p1202) : Good 2 p1635 :=
  reply (sample := ⟨(6,4),(6,3),none⟩) 1 es1635 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1636 : List Edge := [⟨⟨(5,6),(4,7),none⟩,p992,1⟩, ⟨⟨(5,6),(4,6),none⟩,p1195,1⟩]
theorem c1636 (h_0 : Good 1 p992) (h_1 : Good 1 p1195) : Good 2 p1636 :=
  reply (sample := ⟨(5,6),(4,7),none⟩) 1 es1636 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1637 : List Edge := [⟨⟨(3,4),(3,3),none⟩,p1203,1⟩]
theorem c1637 (h_0 : Good 1 p1203) : Good 2 p1637 :=
  reply (sample := ⟨(3,4),(3,3),none⟩) 1 es1637 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1638 : List Edge := [⟨⟨(1,3),(0,4),none⟩,p1206,1⟩]
theorem c1638 (h_0 : Good 1 p1206) : Good 2 p1638 :=
  reply (sample := ⟨(1,3),(0,4),none⟩) 1 es1638 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1639 : List Edge := [⟨⟨(2,3),(3,3),none⟩,p1205,1⟩, ⟨⟨(2,3),(1,3),none⟩,p1204,1⟩, ⟨⟨(5,7),(2,4),none⟩,p1306,1⟩]
theorem c1639 (h_0 : Good 1 p1205) (h_1 : Good 1 p1204) (h_2 : Good 1 p1306) : Good 2 p1639 :=
  reply (sample := ⟨(2,3),(3,3),none⟩) 1 es1639 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1640 : List Edge := [⟨⟨(0,3),(1,3),none⟩,p1207,1⟩]
theorem c1640 (h_0 : Good 1 p1207) : Good 2 p1640 :=
  reply (sample := ⟨(0,3),(1,3),none⟩) 1 es1640 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1641 : List Edge := [⟨⟨(6,3),(7,3),none⟩,p1208,1⟩]
theorem c1641 (h_0 : Good 1 p1208) : Good 2 p1641 :=
  reply (sample := ⟨(6,3),(7,3),none⟩) 1 es1641 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1642 : List Edge := [⟨⟨(4,3),(3,3),none⟩,p1209,1⟩]
theorem c1642 (h_0 : Good 1 p1209) : Good 2 p1642 :=
  reply (sample := ⟨(4,3),(3,3),none⟩) 1 es1642 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1643 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p997,1⟩, ⟨⟨(4,6),(3,7),none⟩,p831,1⟩]
theorem c1643 (h_0 : Good 1 p997) (h_1 : Good 1 p831) : Good 2 p1643 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1643 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1644 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p998,1⟩, ⟨⟨(4,6),(3,7),none⟩,p832,1⟩]
theorem c1644 (h_0 : Good 1 p998) (h_1 : Good 1 p832) : Good 2 p1644 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1644 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1645 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p999,1⟩, ⟨⟨(4,6),(3,7),none⟩,p836,1⟩]
theorem c1645 (h_0 : Good 1 p999) (h_1 : Good 1 p836) : Good 2 p1645 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1645 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1646 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1000,1⟩, ⟨⟨(4,6),(3,7),none⟩,p837,1⟩]
theorem c1646 (h_0 : Good 1 p1000) (h_1 : Good 1 p837) : Good 2 p1646 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1646 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1647 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1001,1⟩, ⟨⟨(4,6),(3,7),none⟩,p838,1⟩]
theorem c1647 (h_0 : Good 1 p1001) (h_1 : Good 1 p838) : Good 2 p1647 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1647 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1648 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p993,1⟩, ⟨⟨(4,6),(3,7),none⟩,p821,1⟩]
theorem c1648 (h_0 : Good 1 p993) (h_1 : Good 1 p821) : Good 2 p1648 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1648 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1649 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p994,1⟩, ⟨⟨(4,6),(3,7),none⟩,p823,1⟩]
theorem c1649 (h_0 : Good 1 p994) (h_1 : Good 1 p823) : Good 2 p1649 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1649 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1650 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p995,1⟩, ⟨⟨(4,6),(3,7),none⟩,p824,1⟩]
theorem c1650 (h_0 : Good 1 p995) (h_1 : Good 1 p824) : Good 2 p1650 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1650 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1651 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p996,1⟩, ⟨⟨(4,6),(3,7),none⟩,p829,1⟩]
theorem c1651 (h_0 : Good 1 p996) (h_1 : Good 1 p829) : Good 2 p1651 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1651 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1652 : List Edge := [⟨⟨(3,3),(3,6),none⟩,p1215,1⟩]
theorem c1652 (h_0 : Good 1 p1215) : Good 2 p1652 :=
  reply (sample := ⟨(3,3),(3,6),none⟩) 1 es1652 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1653 : List Edge := [⟨⟨(3,2),(3,6),none⟩,p1215,1⟩]
theorem c1653 (h_0 : Good 1 p1215) : Good 2 p1653 :=
  reply (sample := ⟨(3,2),(3,6),none⟩) 1 es1653 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1654 : List Edge := [⟨⟨(3,1),(3,6),none⟩,p1215,1⟩]
theorem c1654 (h_0 : Good 1 p1215) : Good 2 p1654 :=
  reply (sample := ⟨(3,1),(3,6),none⟩) 1 es1654 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1655 : List Edge := [⟨⟨(3,4),(3,6),none⟩,p1215,1⟩]
theorem c1655 (h_0 : Good 1 p1215) : Good 2 p1655 :=
  reply (sample := ⟨(3,4),(3,6),none⟩) 1 es1655 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1656 : List Edge := [⟨⟨(3,3),(3,6),none⟩,p1216,1⟩]
theorem c1656 (h_0 : Good 1 p1216) : Good 2 p1656 :=
  reply (sample := ⟨(3,3),(3,6),none⟩) 1 es1656 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1657 : List Edge := [⟨⟨(3,4),(3,6),none⟩,p1216,1⟩]
theorem c1657 (h_0 : Good 1 p1216) : Good 2 p1657 :=
  reply (sample := ⟨(3,4),(3,6),none⟩) 1 es1657 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1658 : List Edge := [⟨⟨(4,6),(5,5),none⟩,p1214,1⟩, ⟨⟨(4,6),(4,5),none⟩,p1213,1⟩]
theorem c1658 (h_0 : Good 1 p1214) (h_1 : Good 1 p1213) : Good 2 p1658 :=
  reply (sample := ⟨(4,6),(5,5),none⟩) 1 es1658 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1659 : List Edge := [⟨⟨(5,4),(6,5),none⟩,p1221,1⟩, ⟨⟨(5,4),(4,3),none⟩,p1222,1⟩]
theorem c1659 (h_0 : Good 1 p1221) (h_1 : Good 1 p1222) : Good 2 p1659 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 1 es1659 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1660 : List Edge := [⟨⟨(5,4),(6,5),none⟩,p1224,1⟩]
theorem c1660 (h_0 : Good 1 p1224) : Good 2 p1660 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 1 es1660 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1661 : List Edge := [⟨⟨(4,6),(5,5),none⟩,p1223,1⟩]
theorem c1661 (h_0 : Good 1 p1223) : Good 2 p1661 :=
  reply (sample := ⟨(4,6),(5,5),none⟩) 1 es1661 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1662 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1003,1⟩, ⟨⟨(6,7),(5,5),none⟩,p1073,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1226,1⟩]
theorem c1662 (h_0 : Good 1 p1003) (h_1 : Good 1 p1073) (h_2 : Good 1 p1226) : Good 2 p1662 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1662 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1663 : List Edge := [⟨⟨(4,6),(5,6),none⟩,p1276,1⟩, ⟨⟨(6,7),(5,5),none⟩,p1075,1⟩]
theorem c1663 (h_0 : Good 1 p1276) (h_1 : Good 1 p1075) : Good 2 p1663 :=
  reply (sample := ⟨(4,6),(5,6),none⟩) 1 es1663 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1664 : List Edge := [⟨⟨(4,6),(5,6),none⟩,p1277,1⟩, ⟨⟨(6,7),(5,5),none⟩,p1076,1⟩]
theorem c1664 (h_0 : Good 1 p1277) (h_1 : Good 1 p1076) : Good 2 p1664 :=
  reply (sample := ⟨(4,6),(5,6),none⟩) 1 es1664 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1665 : List Edge := [⟨⟨(4,6),(5,6),none⟩,p1278,1⟩, ⟨⟨(6,7),(5,5),none⟩,p1077,1⟩]
theorem c1665 (h_0 : Good 1 p1278) (h_1 : Good 1 p1077) : Good 2 p1665 :=
  reply (sample := ⟨(4,6),(5,6),none⟩) 1 es1665 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1666 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1004,1⟩]
theorem c1666 (h_0 : Good 1 p1004) : Good 2 p1666 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1666 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1667 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1106,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1253,1⟩]
theorem c1667 (h_0 : Good 1 p1106) (h_1 : Good 1 p1253) : Good 2 p1667 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1667 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1668 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1107,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1254,1⟩]
theorem c1668 (h_0 : Good 1 p1107) (h_1 : Good 1 p1254) : Good 2 p1668 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1668 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1669 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1101,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1250,1⟩]
theorem c1669 (h_0 : Good 1 p1101) (h_1 : Good 1 p1250) : Good 2 p1669 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1669 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1670 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1102,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1251,1⟩]
theorem c1670 (h_0 : Good 1 p1102) (h_1 : Good 1 p1251) : Good 2 p1670 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1670 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1671 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1103,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1252,1⟩]
theorem c1671 (h_0 : Good 1 p1103) (h_1 : Good 1 p1252) : Good 2 p1671 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1671 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1672 : List Edge := [⟨⟨(7,7),(7,6),none⟩,p1158,1⟩, ⟨⟨(6,7),(5,5),none⟩,p1109,1⟩, ⟨⟨(4,6),(3,7),none⟩,p839,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1258,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1229,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1197,1⟩, ⟨⟨(7,5),(7,4),none⟩,p1266,1⟩, ⟨⟨(6,6),(6,4),none⟩,p1259,1⟩, ⟨⟨(5,6),(5,4),none⟩,p1241,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1196,1⟩]
theorem c1672 (h_0 : Good 1 p1158) (h_1 : Good 1 p1109) (h_2 : Good 1 p839) (h_3 : Good 1 p1258) (h_4 : Good 1 p1229) (h_5 : Good 1 p1197) (h_6 : Good 1 p1266) (h_7 : Good 1 p1259) (h_8 : Good 1 p1241) (h_9 : Good 1 p1196) : Good 2 p1672 :=
  reply (sample := ⟨(7,7),(7,6),none⟩) 1 es1672 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.nil)))))))))))
private def es1673 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1110,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1231,1⟩]
theorem c1673 (h_0 : Good 1 p1110) (h_1 : Good 1 p1231) : Good 2 p1673 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1673 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1674 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1112,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1233,1⟩]
theorem c1674 (h_0 : Good 1 p1112) (h_1 : Good 1 p1233) : Good 2 p1674 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1674 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1675 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1114,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1234,1⟩]
theorem c1675 (h_0 : Good 1 p1114) (h_1 : Good 1 p1234) : Good 2 p1675 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1675 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1676 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1115,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1235,1⟩]
theorem c1676 (h_0 : Good 1 p1115) (h_1 : Good 1 p1235) : Good 2 p1676 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1676 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1677 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1117,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1239,1⟩]
theorem c1677 (h_0 : Good 1 p1117) (h_1 : Good 1 p1239) : Good 2 p1677 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1677 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1678 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1118,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1240,1⟩]
theorem c1678 (h_0 : Good 1 p1118) (h_1 : Good 1 p1240) : Good 2 p1678 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1678 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1679 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1119,1⟩, ⟨⟨(3,5),(5,5),none⟩,p1260,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1243,1⟩]
theorem c1679 (h_0 : Good 1 p1119) (h_1 : Good 1 p1260) (h_2 : Good 1 p1243) : Good 2 p1679 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1679 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1680 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1125,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1244,1⟩]
theorem c1680 (h_0 : Good 1 p1125) (h_1 : Good 1 p1244) : Good 2 p1680 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1680 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1681 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p1130,1⟩, ⟨⟨(6,7),(5,5),none⟩,p1126,1⟩, ⟨⟨(4,6),(3,7),none⟩,p843,1⟩, ⟨⟨(7,6),(7,5),none⟩,p1265,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1256,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1245,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1199,1⟩, ⟨⟨(7,6),(7,4),none⟩,p1267,1⟩, ⟨⟨(6,6),(6,4),none⟩,p1257,1⟩, ⟨⟨(5,6),(5,4),none⟩,p1248,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1198,1⟩]
theorem c1681 (h_0 : Good 1 p1130) (h_1 : Good 1 p1126) (h_2 : Good 1 p843) (h_3 : Good 1 p1265) (h_4 : Good 1 p1256) (h_5 : Good 1 p1245) (h_6 : Good 1 p1199) (h_7 : Good 1 p1267) (h_8 : Good 1 p1257) (h_9 : Good 1 p1248) (h_10 : Good 1 p1198) : Good 2 p1681 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 1 es1681 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.nil))))))))))))
private def es1682 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1127,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1246,1⟩]
theorem c1682 (h_0 : Good 1 p1127) (h_1 : Good 1 p1246) : Good 2 p1682 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1682 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1683 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1128,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1247,1⟩]
theorem c1683 (h_0 : Good 1 p1128) (h_1 : Good 1 p1247) : Good 2 p1683 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1683 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1684 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1006,1⟩]
theorem c1684 (h_0 : Good 1 p1006) : Good 2 p1684 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1684 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1685 : List Edge := [⟨⟨(6,5),(7,5),none⟩,p1274,1⟩]
theorem c1685 (h_0 : Good 1 p1274) : Good 2 p1685 :=
  reply (sample := ⟨(6,5),(7,5),none⟩) 1 es1685 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1686 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p1135,1⟩, ⟨⟨(0,6),(0,7),none⟩,p1419,1⟩, ⟨⟨(0,6),(3,6),none⟩,p1186,1⟩, ⟨⟨(0,6),(2,6),none⟩,p1177,1⟩, ⟨⟨(0,6),(1,6),none⟩,p1173,1⟩, ⟨⟨(5,5),(6,4),none⟩,p1288,1⟩, ⟨⟨(7,6),(7,5),none⟩,p1285,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1289,1⟩, ⟨⟨(0,5),(0,4),none⟩,p1287,1⟩, ⟨⟨(7,6),(7,4),none⟩,p1286,1⟩]
theorem c1686 (h_0 : Good 1 p1135) (h_1 : Good 1 p1419) (h_2 : Good 1 p1186) (h_3 : Good 1 p1177) (h_4 : Good 1 p1173) (h_5 : Good 1 p1288) (h_6 : Good 1 p1285) (h_7 : Good 1 p1289) (h_8 : Good 1 p1287) (h_9 : Good 1 p1286) : Good 2 p1686 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 1 es1686 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.nil)))))))))))
private def es1687 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1009,1⟩]
theorem c1687 (h_0 : Good 1 p1009) : Good 2 p1687 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1687 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1688 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1292,1⟩]
theorem c1688 (h_0 : Good 1 p1292) : Good 2 p1688 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1688 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1689 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1293,1⟩]
theorem c1689 (h_0 : Good 1 p1293) : Good 2 p1689 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1689 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1690 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1294,1⟩]
theorem c1690 (h_0 : Good 1 p1294) : Good 2 p1690 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1690 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1691 : List Edge := [⟨⟨(3,4),(4,3),none⟩,p1307,1⟩]
theorem c1691 (h_0 : Good 1 p1307) : Good 2 p1691 :=
  reply (sample := ⟨(3,4),(4,3),none⟩) 1 es1691 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1692 : List Edge := [⟨⟨(2,4),(3,3),none⟩,p1308,1⟩]
theorem c1692 (h_0 : Good 1 p1308) : Good 2 p1692 :=
  reply (sample := ⟨(2,4),(3,3),none⟩) 1 es1692 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1693 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1368,1⟩, ⟨⟨(7,7),(7,6),none⟩,p1345,1⟩, ⟨⟨(7,5),(6,4),none⟩,p1323,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1313,1⟩, ⟨⟨(7,5),(7,4),none⟩,p1322,1⟩, ⟨⟨(0,5),(0,4),none⟩,p1314,1⟩]
theorem c1693 (h_0 : Good 1 p1368) (h_1 : Good 1 p1345) (h_2 : Good 1 p1323) (h_3 : Good 1 p1313) (h_4 : Good 1 p1322) (h_5 : Good 1 p1314) : Good 2 p1693 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1693 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.nil)))))))
private def es1694 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1369,1⟩, ⟨⟨(7,7),(7,6),none⟩,p1346,1⟩, ⟨⟨(7,7),(7,5),none⟩,p1344,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1312,1⟩, ⟨⟨(0,5),(0,4),none⟩,p1316,1⟩, ⟨⟨(7,4),(7,3),none⟩,p1321,1⟩]
theorem c1694 (h_0 : Good 1 p1369) (h_1 : Good 1 p1346) (h_2 : Good 1 p1344) (h_3 : Good 1 p1312) (h_4 : Good 1 p1316) (h_5 : Good 1 p1321) : Good 2 p1694 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1694 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.nil)))))))
private def es1695 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1371,1⟩, ⟨⟨(7,6),(7,5),none⟩,p1314,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1309,1⟩, ⟨⟨(0,4),(0,3),none⟩,p1325,1⟩, ⟨⟨(7,6),(7,4),none⟩,p1317,1⟩]
theorem c1695 (h_0 : Good 1 p1371) (h_1 : Good 1 p1314) (h_2 : Good 1 p1309) (h_3 : Good 1 p1325) (h_4 : Good 1 p1317) : Good 2 p1695 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1695 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.nil))))))
private def es1696 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1379,1⟩, ⟨⟨(7,6),(7,5),none⟩,p1336,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1332,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1328,1⟩, ⟨⟨(7,6),(7,4),none⟩,p1338,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1326,1⟩]
theorem c1696 (h_0 : Good 1 p1379) (h_1 : Good 1 p1336) (h_2 : Good 1 p1332) (h_3 : Good 1 p1328) (h_4 : Good 1 p1338) (h_5 : Good 1 p1326) : Good 2 p1696 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1696 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.nil)))))))
private def es1697 : List Edge := [⟨⟨(6,7),(7,7),none⟩,p1328,1⟩, ⟨⟨(7,6),(7,5),none⟩,p1368,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1367,1⟩, ⟨⟨(0,5),(0,4),none⟩,p1371,1⟩, ⟨⟨(7,6),(7,4),none⟩,p1370,1⟩]
theorem c1697 (h_0 : Good 1 p1328) (h_1 : Good 1 p1368) (h_2 : Good 1 p1367) (h_3 : Good 1 p1371) (h_4 : Good 1 p1370) : Good 2 p1697 :=
  reply (sample := ⟨(6,7),(7,7),none⟩) 1 es1697 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.nil))))))
private def es1698 : List Edge := [⟨⟨(5,5),(3,6),none⟩,p1388,1⟩]
theorem c1698 (h_0 : Good 1 p1388) : Good 2 p1698 :=
  reply (sample := ⟨(5,5),(3,6),none⟩) 1 es1698 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1699 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1385,1⟩]
theorem c1699 (h_0 : Good 1 p1385) : Good 2 p1699 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1699 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1700 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1386,1⟩]
theorem c1700 (h_0 : Good 1 p1386) : Good 2 p1700 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1700 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1701 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1387,1⟩]
theorem c1701 (h_0 : Good 1 p1387) : Good 2 p1701 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1701 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1702 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1437,1⟩, ⟨⟨(0,7),(4,7),none⟩,p1010,1⟩, ⟨⟨(0,7),(3,7),none⟩,p888,1⟩, ⟨⟨(0,7),(2,7),none⟩,p798,1⟩, ⟨⟨(0,7),(1,7),none⟩,p725,1⟩, ⟨⟨(0,7),(0,6),none⟩,p1135,1⟩, ⟨⟨(7,5),(6,7),none⟩,p1419,1⟩, ⟨⟨(7,5),(5,6),none⟩,p1410,1⟩, ⟨⟨(7,5),(5,4),none⟩,p1407,1⟩, ⟨⟨(7,5),(6,3),none⟩,p1406,1⟩, ⟨⟨(5,5),(6,4),none⟩,p1408,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1409,1⟩, ⟨⟨(0,5),(0,4),none⟩,p1405,1⟩]
theorem c1702 (h_0 : Good 1 p1437) (h_1 : Good 1 p1010) (h_2 : Good 1 p888) (h_3 : Good 1 p798) (h_4 : Good 1 p725) (h_5 : Good 1 p1135) (h_6 : Good 1 p1419) (h_7 : Good 1 p1410) (h_8 : Good 1 p1407) (h_9 : Good 1 p1406) (h_10 : Good 1 p1408) (h_11 : Good 1 p1409) (h_12 : Good 1 p1405) : Good 2 p1702 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1702 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.nil))))))))))))))
private def es1703 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1414,1⟩]
theorem c1703 (h_0 : Good 1 p1414) : Good 2 p1703 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1703 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1704 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1389,1⟩]
theorem c1704 (h_0 : Good 1 p1389) : Good 2 p1704 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1704 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1705 : List Edge := [⟨⟨(5,4),(6,4),none⟩,p1417,1⟩, ⟨⟨(5,4),(5,3),none⟩,p1418,1⟩]
theorem c1705 (h_0 : Good 1 p1417) (h_1 : Good 1 p1418) : Good 2 p1705 :=
  reply (sample := ⟨(5,4),(6,4),none⟩) 1 es1705 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1706 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1395,1⟩]
theorem c1706 (h_0 : Good 1 p1395) : Good 2 p1706 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1706 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1707 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1396,1⟩]
theorem c1707 (h_0 : Good 1 p1396) : Good 2 p1707 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1707 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1708 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1390,1⟩]
theorem c1708 (h_0 : Good 1 p1390) : Good 2 p1708 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1708 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1709 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1391,1⟩]
theorem c1709 (h_0 : Good 1 p1391) : Good 2 p1709 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1709 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
end ChessNc6Mate
