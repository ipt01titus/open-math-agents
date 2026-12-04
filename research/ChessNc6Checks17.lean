import ChessNc6Positions

namespace ChessNc6Mate
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMateDag
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def es1530 : List Edge := [⟨⟨(4,7),(3,7),none⟩,p817,1⟩, ⟨⟨(5,5),(3,6),none⟩,p972,1⟩]
theorem c1530 (h_0 : Good 1 p817) (h_1 : Good 1 p972) : Good 2 p1530 :=
  reply (sample := ⟨(4,7),(3,7),none⟩) 1 es1530 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1531 : List Edge := [⟨⟨(4,7),(3,7),none⟩,p820,1⟩]
theorem c1531 (h_0 : Good 1 p820) : Good 2 p1531 :=
  reply (sample := ⟨(4,7),(3,7),none⟩) 1 es1531 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1532 : List Edge := [⟨⟨(4,7),(3,7),none⟩,p822,1⟩]
theorem c1532 (h_0 : Good 1 p822) : Good 2 p1532 :=
  reply (sample := ⟨(4,7),(3,7),none⟩) 1 es1532 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1533 : List Edge := [⟨⟨(4,7),(3,7),none⟩,p825,1⟩]
theorem c1533 (h_0 : Good 1 p825) : Good 2 p1533 :=
  reply (sample := ⟨(4,7),(3,7),none⟩) 1 es1533 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1534 : List Edge := [⟨⟨(4,7),(3,7),none⟩,p826,1⟩]
theorem c1534 (h_0 : Good 1 p826) : Good 2 p1534 :=
  reply (sample := ⟨(4,7),(3,7),none⟩) 1 es1534 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1535 : List Edge := [⟨⟨(4,7),(3,7),none⟩,p830,1⟩]
theorem c1535 (h_0 : Good 1 p830) : Good 2 p1535 :=
  reply (sample := ⟨(4,7),(3,7),none⟩) 1 es1535 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1536 : List Edge := [⟨⟨(4,7),(3,7),none⟩,p833,1⟩]
theorem c1536 (h_0 : Good 1 p833) : Good 2 p1536 :=
  reply (sample := ⟨(4,7),(3,7),none⟩) 1 es1536 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1537 : List Edge := [⟨⟨(4,7),(3,7),none⟩,p845,1⟩]
theorem c1537 (h_0 : Good 1 p845) : Good 2 p1537 :=
  reply (sample := ⟨(4,7),(3,7),none⟩) 1 es1537 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1538 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1013,1⟩]
theorem c1538 (h_0 : Good 1 p1013) : Good 2 p1538 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1538 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1539 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1014,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1018,1⟩]
theorem c1539 (h_0 : Good 1 p1014) (h_1 : Good 1 p1018) : Good 2 p1539 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1539 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1540 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p956,1⟩, ⟨⟨(4,6),(3,7),none⟩,p807,1⟩]
theorem c1540 (h_0 : Good 1 p956) (h_1 : Good 1 p807) : Good 2 p1540 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1540 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1541 : List Edge := [⟨⟨(4,3),(3,3),none⟩,p1026,1⟩, ⟨⟨(5,5),(3,4),none⟩,p1025,1⟩]
theorem c1541 (h_0 : Good 1 p1026) (h_1 : Good 1 p1025) : Good 2 p1541 :=
  reply (sample := ⟨(4,3),(3,3),none⟩) 1 es1541 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1542 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p960,1⟩, ⟨⟨(5,5),(3,6),none⟩,p1027,1⟩]
theorem c1542 (h_0 : Good 1 p960) (h_1 : Good 1 p1027) : Good 2 p1542 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1542 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1543 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p961,1⟩, ⟨⟨(5,5),(3,6),none⟩,p1028,1⟩]
theorem c1543 (h_0 : Good 1 p961) (h_1 : Good 1 p1028) : Good 2 p1543 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1543 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1544 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p962,1⟩, ⟨⟨(5,5),(3,6),none⟩,p1030,1⟩]
theorem c1544 (h_0 : Good 1 p962) (h_1 : Good 1 p1030) : Good 2 p1544 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1544 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1545 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p963,1⟩, ⟨⟨(5,5),(3,6),none⟩,p1029,1⟩]
theorem c1545 (h_0 : Good 1 p963) (h_1 : Good 1 p1029) : Good 2 p1545 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1545 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1546 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p964,1⟩]
theorem c1546 (h_0 : Good 1 p964) : Good 2 p1546 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1546 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1547 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p957,1⟩]
theorem c1547 (h_0 : Good 1 p957) : Good 2 p1547 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1547 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1548 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p958,1⟩]
theorem c1548 (h_0 : Good 1 p958) : Good 2 p1548 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1548 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1549 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p959,1⟩]
theorem c1549 (h_0 : Good 1 p959) : Good 2 p1549 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1549 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1550 : List Edge := [⟨⟨(4,6),(5,5),none⟩,p1033,1⟩]
theorem c1550 (h_0 : Good 1 p1033) : Good 2 p1550 :=
  reply (sample := ⟨(4,6),(5,5),none⟩) 1 es1550 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1551 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1035,1⟩]
theorem c1551 (h_0 : Good 1 p1035) : Good 2 p1551 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1551 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1552 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1036,1⟩]
theorem c1552 (h_0 : Good 1 p1036) : Good 2 p1552 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1552 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1553 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1037,1⟩]
theorem c1553 (h_0 : Good 1 p1037) : Good 2 p1553 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1553 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1554 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p966,1⟩]
theorem c1554 (h_0 : Good 1 p966) : Good 2 p1554 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1554 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1555 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1290,1⟩, ⟨⟨(6,6),(5,5),none⟩,p1042,1⟩, ⟨⟨(7,6),(7,5),none⟩,p1050,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1041,1⟩, ⟨⟨(0,5),(0,4),none⟩,p1056,1⟩, ⟨⟨(4,4),(4,3),none⟩,p1062,1⟩, ⟨⟨(7,6),(7,4),none⟩,p1051,1⟩]
theorem c1555 (h_0 : Good 1 p1290) (h_1 : Good 1 p1042) (h_2 : Good 1 p1050) (h_3 : Good 1 p1041) (h_4 : Good 1 p1056) (h_5 : Good 1 p1062) (h_6 : Good 1 p1051) : Good 2 p1555 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1555 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.nil))))))))
private def es1556 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1038,1⟩]
theorem c1556 (h_0 : Good 1 p1038) : Good 2 p1556 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1556 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1557 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1039,1⟩]
theorem c1557 (h_0 : Good 1 p1039) : Good 2 p1557 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1557 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1558 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1040,1⟩]
theorem c1558 (h_0 : Good 1 p1040) : Good 2 p1558 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1558 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1559 : List Edge := [⟨⟨(5,4),(6,4),none⟩,p1065,1⟩, ⟨⟨(5,4),(5,3),none⟩,p1066,1⟩]
theorem c1559 (h_0 : Good 1 p1065) (h_1 : Good 1 p1066) : Good 2 p1559 :=
  reply (sample := ⟨(5,4),(6,4),none⟩) 1 es1559 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1560 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p967,1⟩, ⟨⟨(4,6),(3,7),none⟩,p808,1⟩]
theorem c1560 (h_0 : Good 1 p967) (h_1 : Good 1 p808) : Good 2 p1560 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1560 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1561 : List Edge := [⟨⟨(3,3),(3,6),none⟩,p1067,1⟩]
theorem c1561 (h_0 : Good 1 p1067) : Good 2 p1561 :=
  reply (sample := ⟨(3,3),(3,6),none⟩) 1 es1561 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1562 : List Edge := [⟨⟨(3,4),(3,6),none⟩,p1067,1⟩]
theorem c1562 (h_0 : Good 1 p1067) : Good 2 p1562 :=
  reply (sample := ⟨(3,4),(3,6),none⟩) 1 es1562 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1563 : List Edge := [⟨⟨(3,3),(3,6),none⟩,p1069,1⟩]
theorem c1563 (h_0 : Good 1 p1069) : Good 2 p1563 :=
  reply (sample := ⟨(3,3),(3,6),none⟩) 1 es1563 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1564 : List Edge := [⟨⟨(3,2),(3,6),none⟩,p1069,1⟩]
theorem c1564 (h_0 : Good 1 p1069) : Good 2 p1564 :=
  reply (sample := ⟨(3,2),(3,6),none⟩) 1 es1564 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1565 : List Edge := [⟨⟨(3,1),(3,6),none⟩,p1069,1⟩]
theorem c1565 (h_0 : Good 1 p1069) : Good 2 p1565 :=
  reply (sample := ⟨(3,1),(3,6),none⟩) 1 es1565 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1566 : List Edge := [⟨⟨(3,4),(3,6),none⟩,p1069,1⟩]
theorem c1566 (h_0 : Good 1 p1069) : Good 2 p1566 :=
  reply (sample := ⟨(3,4),(3,6),none⟩) 1 es1566 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1567 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p968,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1072,1⟩]
theorem c1567 (h_0 : Good 1 p968) (h_1 : Good 1 p1072) : Good 2 p1567 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1567 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1568 : List Edge := [⟨⟨(4,6),(5,6),none⟩,p1132,1⟩]
theorem c1568 (h_0 : Good 1 p1132) : Good 2 p1568 :=
  reply (sample := ⟨(4,6),(5,6),none⟩) 1 es1568 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1569 : List Edge := [⟨⟨(4,6),(5,6),none⟩,p1133,1⟩]
theorem c1569 (h_0 : Good 1 p1133) : Good 2 p1569 :=
  reply (sample := ⟨(4,6),(5,6),none⟩) 1 es1569 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1570 : List Edge := [⟨⟨(4,6),(3,7),none⟩,p815,1⟩]
theorem c1570 (h_0 : Good 1 p815) : Good 2 p1570 :=
  reply (sample := ⟨(4,6),(3,7),none⟩) 1 es1570 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1571 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1097,1⟩]
theorem c1571 (h_0 : Good 1 p1097) : Good 2 p1571 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1571 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1572 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1098,1⟩]
theorem c1572 (h_0 : Good 1 p1098) : Good 2 p1572 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1572 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1573 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1099,1⟩]
theorem c1573 (h_0 : Good 1 p1099) : Good 2 p1573 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1573 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1574 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1094,1⟩]
theorem c1574 (h_0 : Good 1 p1094) : Good 2 p1574 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1574 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1575 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1095,1⟩]
theorem c1575 (h_0 : Good 1 p1095) : Good 2 p1575 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1575 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1576 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1096,1⟩]
theorem c1576 (h_0 : Good 1 p1096) : Good 2 p1576 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1576 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1577 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1295,1⟩, ⟨⟨(7,7),(7,6),none⟩,p1142,1⟩, ⟨⟨(7,7),(7,5),none⟩,p1138,1⟩, ⟨⟨(4,6),(3,7),none⟩,p809,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1104,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1052,1⟩, ⟨⟨(7,4),(7,3),none⟩,p1110,1⟩, ⟨⟨(4,4),(4,3),none⟩,p1112,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1044,1⟩]
theorem c1577 (h_0 : Good 1 p1295) (h_1 : Good 1 p1142) (h_2 : Good 1 p1138) (h_3 : Good 1 p809) (h_4 : Good 1 p1104) (h_5 : Good 1 p1052) (h_6 : Good 1 p1110) (h_7 : Good 1 p1112) (h_8 : Good 1 p1044) : Good 2 p1577 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1577 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.nil))))))))))
private def es1578 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1296,1⟩, ⟨⟨(7,7),(7,6),none⟩,p1143,1⟩, ⟨⟨(7,7),(7,5),none⟩,p1139,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1105,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1053,1⟩, ⟨⟨(7,4),(7,3),none⟩,p1113,1⟩, ⟨⟨(4,4),(4,3),none⟩,p1116,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1045,1⟩]
theorem c1578 (h_0 : Good 1 p1296) (h_1 : Good 1 p1143) (h_2 : Good 1 p1139) (h_3 : Good 1 p1105) (h_4 : Good 1 p1053) (h_5 : Good 1 p1113) (h_6 : Good 1 p1116) (h_7 : Good 1 p1045) : Good 2 p1578 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1578 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.nil)))))))))
private def es1579 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1297,1⟩, ⟨⟨(7,7),(7,6),none⟩,p1144,1⟩, ⟨⟨(7,7),(7,5),none⟩,p1140,1⟩, ⟨⟨(4,6),(3,7),none⟩,p810,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1106,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1054,1⟩, ⟨⟨(7,4),(7,3),none⟩,p1114,1⟩, ⟨⟨(4,4),(4,3),none⟩,p1117,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1047,1⟩]
theorem c1579 (h_0 : Good 1 p1297) (h_1 : Good 1 p1144) (h_2 : Good 1 p1140) (h_3 : Good 1 p810) (h_4 : Good 1 p1106) (h_5 : Good 1 p1054) (h_6 : Good 1 p1114) (h_7 : Good 1 p1117) (h_8 : Good 1 p1047) : Good 2 p1579 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1579 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.nil))))))))))
private def es1580 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1298,1⟩, ⟨⟨(7,7),(7,6),none⟩,p1145,1⟩, ⟨⟨(7,7),(7,5),none⟩,p1141,1⟩, ⟨⟨(4,6),(3,7),none⟩,p811,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1107,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1055,1⟩, ⟨⟨(7,4),(7,3),none⟩,p1115,1⟩, ⟨⟨(4,4),(4,3),none⟩,p1118,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1049,1⟩]
theorem c1580 (h_0 : Good 1 p1298) (h_1 : Good 1 p1145) (h_2 : Good 1 p1141) (h_3 : Good 1 p811) (h_4 : Good 1 p1107) (h_5 : Good 1 p1055) (h_6 : Good 1 p1115) (h_7 : Good 1 p1118) (h_8 : Good 1 p1049) : Good 2 p1580 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1580 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.nil))))))))))
private def es1581 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1078,1⟩]
theorem c1581 (h_0 : Good 1 p1078) : Good 2 p1581 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1581 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1582 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1079,1⟩]
theorem c1582 (h_0 : Good 1 p1079) : Good 2 p1582 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1582 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1583 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1080,1⟩]
theorem c1583 (h_0 : Good 1 p1080) : Good 2 p1583 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1583 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1584 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1299,1⟩, ⟨⟨(7,6),(7,5),none⟩,p1108,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1100,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1063,1⟩, ⟨⟨(7,6),(7,4),none⟩,p1111,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1057,1⟩]
theorem c1584 (h_0 : Good 1 p1299) (h_1 : Good 1 p1108) (h_2 : Good 1 p1100) (h_3 : Good 1 p1063) (h_4 : Good 1 p1111) (h_5 : Good 1 p1057) : Good 2 p1584 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1584 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.nil)))))))
private def es1585 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1082,1⟩]
theorem c1585 (h_0 : Good 1 p1082) : Good 2 p1585 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1585 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1586 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1085,1⟩]
theorem c1586 (h_0 : Good 1 p1085) : Good 2 p1586 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1586 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1587 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1086,1⟩]
theorem c1587 (h_0 : Good 1 p1086) : Good 2 p1587 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1587 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1588 : List Edge := [⟨⟨(6,3),(5,5),none⟩,p1125,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1087,1⟩]
theorem c1588 (h_0 : Good 1 p1125) (h_1 : Good 1 p1087) : Good 2 p1588 :=
  reply (sample := ⟨(6,3),(5,5),none⟩) 1 es1588 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1589 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1088,1⟩]
theorem c1589 (h_0 : Good 1 p1088) : Good 2 p1589 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1589 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1590 : List Edge := [⟨⟨(6,3),(5,5),none⟩,p1127,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1089,1⟩]
theorem c1590 (h_0 : Good 1 p1127) (h_1 : Good 1 p1089) : Good 2 p1590 :=
  reply (sample := ⟨(6,3),(5,5),none⟩) 1 es1590 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1591 : List Edge := [⟨⟨(6,3),(5,5),none⟩,p1128,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1090,1⟩]
theorem c1591 (h_0 : Good 1 p1128) (h_1 : Good 1 p1090) : Good 2 p1591 :=
  reply (sample := ⟨(6,3),(5,5),none⟩) 1 es1591 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1592 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1091,1⟩]
theorem c1592 (h_0 : Good 1 p1091) : Good 2 p1592 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1592 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1593 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1092,1⟩]
theorem c1593 (h_0 : Good 1 p1092) : Good 2 p1593 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1593 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1594 : List Edge := [⟨⟨(3,5),(5,5),none⟩,p1129,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1093,1⟩]
theorem c1594 (h_0 : Good 1 p1129) (h_1 : Good 1 p1093) : Good 2 p1594 :=
  reply (sample := ⟨(3,5),(5,5),none⟩) 1 es1594 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1595 : List Edge := [⟨⟨(3,6),(4,7),none⟩,p974,1⟩, ⟨⟨(3,6),(4,5),none⟩,p1134,1⟩]
theorem c1595 (h_0 : Good 1 p974) (h_1 : Good 1 p1134) : Good 2 p1595 :=
  reply (sample := ⟨(3,6),(4,7),none⟩) 1 es1595 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1596 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p976,1⟩]
theorem c1596 (h_0 : Good 1 p976) : Good 2 p1596 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1596 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1597 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1138,1⟩, ⟨⟨(7,5),(5,5),none⟩,p1155,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1148,1⟩]
theorem c1597 (h_0 : Good 1 p1138) (h_1 : Good 1 p1155) (h_2 : Good 1 p1148) : Good 2 p1597 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1597 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1598 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1140,1⟩, ⟨⟨(7,5),(5,5),none⟩,p1156,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1149,1⟩]
theorem c1598 (h_0 : Good 1 p1140) (h_1 : Good 1 p1156) (h_2 : Good 1 p1149) : Good 2 p1598 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1598 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1599 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1141,1⟩, ⟨⟨(7,5),(5,5),none⟩,p1157,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1150,1⟩]
theorem c1599 (h_0 : Good 1 p1141) (h_1 : Good 1 p1157) (h_2 : Good 1 p1150) : Good 2 p1599 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1599 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1600 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1142,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1152,1⟩]
theorem c1600 (h_0 : Good 1 p1142) (h_1 : Good 1 p1152) : Good 2 p1600 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1600 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1601 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1144,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1153,1⟩]
theorem c1601 (h_0 : Good 1 p1144) (h_1 : Good 1 p1153) : Good 2 p1601 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1601 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1602 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1145,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1154,1⟩]
theorem c1602 (h_0 : Good 1 p1145) (h_1 : Good 1 p1154) : Good 2 p1602 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1602 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1603 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p978,1⟩, ⟨⟨(4,6),(3,7),none⟩,p819,1⟩]
theorem c1603 (h_0 : Good 1 p978) (h_1 : Good 1 p819) : Good 2 p1603 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1603 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1604 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p977,1⟩, ⟨⟨(4,6),(3,7),none⟩,p818,1⟩]
theorem c1604 (h_0 : Good 1 p977) (h_1 : Good 1 p818) : Good 2 p1604 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1604 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1605 : List Edge := [⟨⟨(3,4),(4,5),none⟩,p1165,1⟩, ⟨⟨(3,4),(3,3),none⟩,p1166,1⟩]
theorem c1605 (h_0 : Good 1 p1165) (h_1 : Good 1 p1166) : Good 2 p1605 :=
  reply (sample := ⟨(3,4),(4,5),none⟩) 1 es1605 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1606 : List Edge := [⟨⟨(3,3),(2,3),none⟩,p1167,1⟩]
theorem c1606 (h_0 : Good 1 p1167) : Good 2 p1606 :=
  reply (sample := ⟨(3,3),(2,3),none⟩) 1 es1606 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1607 : List Edge := [⟨⟨(0,3),(0,4),none⟩,p1169,1⟩]
theorem c1607 (h_0 : Good 1 p1169) : Good 2 p1607 :=
  reply (sample := ⟨(0,3),(0,4),none⟩) 1 es1607 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1608 : List Edge := [⟨⟨(0,4),(0,3),none⟩,p1168,1⟩]
theorem c1608 (h_0 : Good 1 p1168) : Good 2 p1608 :=
  reply (sample := ⟨(0,4),(0,3),none⟩) 1 es1608 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1609 : List Edge := [⟨⟨(6,7),(4,6),none⟩,p1022,1⟩, ⟨⟨(6,7),(7,5),none⟩,p1024,1⟩, ⟨⟨(6,7),(5,5),none⟩,p1023,1⟩, ⟨⟨(5,7),(4,6),none⟩,p1300,1⟩, ⟨⟨(5,7),(3,5),none⟩,p1301,1⟩, ⟨⟨(5,7),(2,4),none⟩,p1302,1⟩, ⟨⟨(5,7),(1,3),none⟩,p1303,1⟩, ⟨⟨(5,7),(0,2),none⟩,p1304,1⟩, ⟨⟨(7,6),(7,5),none⟩,p1163,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1161,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1171,1⟩, ⟨⟨(4,4),(4,3),none⟩,p1170,1⟩, ⟨⟨(7,6),(7,4),none⟩,p1164,1⟩, ⟨⟨(6,6),(6,4),none⟩,p1162,1⟩, ⟨⟨(5,6),(5,4),none⟩,p1172,1⟩]
theorem c1609 (h_0 : Good 1 p1022) (h_1 : Good 1 p1024) (h_2 : Good 1 p1023) (h_3 : Good 1 p1300) (h_4 : Good 1 p1301) (h_5 : Good 1 p1302) (h_6 : Good 1 p1303) (h_7 : Good 1 p1304) (h_8 : Good 1 p1163) (h_9 : Good 1 p1161) (h_10 : Good 1 p1171) (h_11 : Good 1 p1170) (h_12 : Good 1 p1164) (h_13 : Good 1 p1162) (h_14 : Good 1 p1172) : Good 2 p1609 :=
  reply (sample := ⟨(6,7),(4,6),none⟩) 1 es1609 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.cons h_13 (.cons h_14 (.nil))))))))))))))))
private def es1610 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p980,1⟩]
theorem c1610 (h_0 : Good 1 p980) : Good 2 p1610 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1610 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1611 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p981,1⟩]
theorem c1611 (h_0 : Good 1 p981) : Good 2 p1611 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1611 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1612 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p982,1⟩]
theorem c1612 (h_0 : Good 1 p982) : Good 2 p1612 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1612 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1613 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p983,1⟩, ⟨⟨(4,6),(4,5),none⟩,p1174,1⟩]
theorem c1613 (h_0 : Good 1 p983) (h_1 : Good 1 p1174) : Good 2 p1613 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1613 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1614 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p984,1⟩]
theorem c1614 (h_0 : Good 1 p984) : Good 2 p1614 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1614 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1615 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p979,1⟩]
theorem c1615 (h_0 : Good 1 p979) : Good 2 p1615 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1615 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1616 : List Edge := [⟨⟨(5,4),(4,3),none⟩,p1178,1⟩]
theorem c1616 (h_0 : Good 1 p1178) : Good 2 p1616 :=
  reply (sample := ⟨(5,4),(4,3),none⟩) 1 es1616 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1617 : List Edge := [⟨⟨(5,5),(6,5),none⟩,p1179,1⟩]
theorem c1617 (h_0 : Good 1 p1179) : Good 2 p1617 :=
  reply (sample := ⟨(5,5),(6,5),none⟩) 1 es1617 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1618 : List Edge := [⟨⟨(5,4),(6,5),none⟩,p1180,1⟩, ⟨⟨(5,4),(4,3),none⟩,p1182,1⟩]
theorem c1618 (h_0 : Good 1 p1180) (h_1 : Good 1 p1182) : Good 2 p1618 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 1 es1618 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1619 : List Edge := [⟨⟨(5,4),(6,5),none⟩,p1181,1⟩, ⟨⟨(5,4),(4,3),none⟩,p1184,1⟩]
theorem c1619 (h_0 : Good 1 p1181) (h_1 : Good 1 p1184) : Good 2 p1619 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 1 es1619 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
end ChessNc6Mate
