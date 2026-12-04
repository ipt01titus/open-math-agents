import ChessNc6Positions

namespace ChessNc6Mate
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMateDag
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def es1710 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1392,1⟩]
theorem c1710 (h_0 : Good 1 p1392) : Good 2 p1710 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1710 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1711 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1393,1⟩]
theorem c1711 (h_0 : Good 1 p1393) : Good 2 p1711 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1711 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1712 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1394,1⟩]
theorem c1712 (h_0 : Good 1 p1394) : Good 2 p1712 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1712 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1713 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1397,1⟩]
theorem c1713 (h_0 : Good 1 p1397) : Good 2 p1713 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1713 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1714 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1399,1⟩, ⟨⟨(4,6),(4,5),none⟩,p1420,1⟩]
theorem c1714 (h_0 : Good 1 p1399) (h_1 : Good 1 p1420) : Good 2 p1714 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1714 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1715 : List Edge := [⟨⟨(5,4),(6,5),none⟩,p1422,1⟩, ⟨⟨(5,4),(4,3),none⟩,p1421,1⟩]
theorem c1715 (h_0 : Good 1 p1422) (h_1 : Good 1 p1421) : Good 2 p1715 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 1 es1715 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1716 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1400,1⟩]
theorem c1716 (h_0 : Good 1 p1400) : Good 2 p1716 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1716 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1717 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1401,1⟩]
theorem c1717 (h_0 : Good 1 p1401) : Good 2 p1717 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1717 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1718 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1415,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1424,1⟩]
theorem c1718 (h_0 : Good 1 p1415) (h_1 : Good 1 p1424) : Good 2 p1718 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1718 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1719 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1402,1⟩]
theorem c1719 (h_0 : Good 1 p1402) : Good 2 p1719 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1719 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1720 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1403,1⟩]
theorem c1720 (h_0 : Good 1 p1403) : Good 2 p1720 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1720 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1721 : List Edge := [⟨⟨(6,3),(6,4),none⟩,p1427,1⟩, ⟨⟨(6,3),(7,3),none⟩,p1428,1⟩]
theorem c1721 (h_0 : Good 1 p1427) (h_1 : Good 1 p1428) : Good 2 p1721 :=
  reply (sample := ⟨(6,3),(6,4),none⟩) 1 es1721 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1722 : List Edge := [⟨⟨(6,4),(6,3),none⟩,p1429,1⟩]
theorem c1722 (h_0 : Good 1 p1429) : Good 2 p1722 :=
  reply (sample := ⟨(6,4),(6,3),none⟩) 1 es1722 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1723 : List Edge := [⟨⟨(7,4),(7,3),none⟩,p1430,1⟩]
theorem c1723 (h_0 : Good 1 p1430) : Good 2 p1723 :=
  reply (sample := ⟨(7,4),(7,3),none⟩) 1 es1723 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1724 : List Edge := [⟨⟨(7,4),(6,5),none⟩,p1433,1⟩, ⟨⟨(7,4),(7,3),none⟩,p1436,1⟩]
theorem c1724 (h_0 : Good 1 p1433) (h_1 : Good 1 p1436) : Good 2 p1724 :=
  reply (sample := ⟨(7,4),(6,5),none⟩) 1 es1724 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1725 : List Edge := [⟨⟨(6,3),(7,4),none⟩,p1435,1⟩]
theorem c1725 (h_0 : Good 1 p1435) : Good 2 p1725 :=
  reply (sample := ⟨(6,3),(7,4),none⟩) 1 es1725 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1726 : List Edge := [⟨⟨(7,3),(7,4),none⟩,p1434,1⟩]
theorem c1726 (h_0 : Good 1 p1434) : Good 2 p1726 :=
  reply (sample := ⟨(7,3),(7,4),none⟩) 1 es1726 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1727 : List Edge := [⟨⟨(7,3),(7,4),none⟩,p1435,1⟩]
theorem c1727 (h_0 : Good 1 p1435) : Good 2 p1727 :=
  reply (sample := ⟨(7,3),(7,4),none⟩) 1 es1727 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1728 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1404,1⟩]
theorem c1728 (h_0 : Good 1 p1404) : Good 2 p1728 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1728 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1729 : List Edge := [⟨⟨(4,6),(5,7),none⟩,p1439,1⟩, ⟨⟨(4,6),(4,7),none⟩,p1383,1⟩]
theorem c1729 (h_0 : Good 1 p1439) (h_1 : Good 1 p1383) : Good 2 p1729 :=
  reply (sample := ⟨(4,6),(5,7),none⟩) 1 es1729 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1730 : List Edge := [⟨⟨(5,3),(4,3),none⟩,p1443,1⟩]
theorem c1730 (h_0 : Good 1 p1443) : Good 2 p1730 :=
  reply (sample := ⟨(5,3),(4,3),none⟩) 1 es1730 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1731 : List Edge := [⟨⟨(5,4),(4,3),none⟩,p1443,1⟩]
theorem c1731 (h_0 : Good 1 p1443) : Good 2 p1731 :=
  reply (sample := ⟨(5,4),(4,3),none⟩) 1 es1731 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1732 : List Edge := [⟨⟨(7,4),(7,3),none⟩,p1447,1⟩]
theorem c1732 (h_0 : Good 1 p1447) : Good 2 p1732 :=
  reply (sample := ⟨(7,4),(7,3),none⟩) 1 es1732 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1733 : List Edge := [⟨⟨(7,3),(7,4),none⟩,p1446,1⟩]
theorem c1733 (h_0 : Good 1 p1446) : Good 2 p1733 :=
  reply (sample := ⟨(7,3),(7,4),none⟩) 1 es1733 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1734 : List Edge := [⟨⟨(6,6),(6,4),none⟩,p1449,1⟩]
theorem c1734 (h_0 : Good 1 p1449) : Good 2 p1734 :=
  reply (sample := ⟨(6,6),(6,4),none⟩) 1 es1734 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1735 : List Edge := [⟨⟨(6,6),(6,4),none⟩,p1450,1⟩]
theorem c1735 (h_0 : Good 1 p1450) : Good 2 p1735 :=
  reply (sample := ⟨(6,6),(6,4),none⟩) 1 es1735 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1736 : List Edge := [⟨⟨(4,6),(5,7),none⟩,p1438,1⟩, ⟨⟨(4,6),(4,7),none⟩,p1384,1⟩]
theorem c1736 (h_0 : Good 1 p1438) (h_1 : Good 1 p1384) : Good 2 p1736 :=
  reply (sample := ⟨(4,6),(5,7),none⟩) 1 es1736 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
theorem c1737 (h : Good 2 p1554) : Good 3 p1737 :=
  pick (m := ⟨(1,7),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1738 (h : Good 2 p1613) : Good 3 p1738 :=
  pick (m := ⟨(1,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1739 (h : Good 2 p1613) : Good 3 p1739 :=
  pick (m := ⟨(1,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1740 (h : Good 2 p1621) : Good 3 p1740 :=
  pick (m := ⟨(1,7),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1741 (h : Good 2 p1622) : Good 3 p1741 :=
  pick (m := ⟨(1,7),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1742 (h : Good 2 p1626) : Good 3 p1742 :=
  pick (m := ⟨(1,7),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1743 (h : Good 2 p1627) : Good 3 p1743 :=
  pick (m := ⟨(1,7),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1744 (h : Good 2 p1615) : Good 3 p1744 :=
  pick (m := ⟨(1,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1745 (h : Good 2 p1631) : Good 3 p1745 :=
  pick (m := ⟨(1,7),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1746 (h : Good 2 p1633) : Good 3 p1746 :=
  pick (m := ⟨(1,7),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1747 (h : Good 2 p1462) : Good 3 p1747 :=
  pick (m := ⟨(1,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1748 (h : Good 2 p1463) : Good 3 p1748 :=
  pick (m := ⟨(1,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1749 (h : Good 2 p1465) : Good 3 p1749 :=
  pick (m := ⟨(1,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1750 (h : Good 2 p1466) : Good 3 p1750 :=
  pick (m := ⟨(1,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1751 (h : Good 2 p1468) : Good 3 p1751 :=
  pick (m := ⟨(1,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1752 (h : Good 2 p1469) : Good 3 p1752 :=
  pick (m := ⟨(1,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1753 (h : Good 2 p1470) : Good 3 p1753 :=
  pick (m := ⟨(1,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1754 (h : Good 2 p1684) : Good 3 p1754 :=
  pick (m := ⟨(1,7),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1755 (h : Good 2 p1472) : Good 3 p1755 :=
  pick (m := ⟨(1,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1756 (h : Good 2 p1451) : Good 3 p1756 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1757 (h : Good 2 p1452) : Good 3 p1757 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1758 (h : Good 2 p1453) : Good 3 p1758 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1759 (h : Good 2 p1454) : Good 3 p1759 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1760 (h : Good 2 p1542) : Good 3 p1760 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1761 (h : Good 2 p1543) : Good 3 p1761 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1762 (h : Good 2 p1455) : Good 3 p1762 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1763 (h : Good 2 p1550) : Good 3 p1763 :=
  pick (m := ⟨(2,7),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1764 (h : Good 2 p1544) : Good 3 p1764 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1765 (h : Good 2 p1545) : Good 3 p1765 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1766 (h : Good 2 p1546) : Good 3 p1766 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1767 (h : Good 2 p1547) : Good 3 p1767 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1768 (h : Good 2 p1548) : Good 3 p1768 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1769 (h : Good 2 p1549) : Good 3 p1769 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1770 (h : Good 2 p1458) : Good 3 p1770 :=
  pick (m := ⟨(0,0),(3,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1771 (h : Good 2 p1460) : Good 3 p1771 :=
  pick (m := ⟨(0,0),(3,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1772 (h : Good 2 p1610) : Good 3 p1772 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1773 (h : Good 2 p1611) : Good 3 p1773 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1774 (h : Good 2 p1612) : Good 3 p1774 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1775 (h : Good 2 p1461) : Good 3 p1775 :=
  pick (m := ⟨(0,0),(3,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1776 (h : Good 2 p1614) : Good 3 p1776 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1777 (h : Good 2 p1464) : Good 3 p1777 :=
  pick (m := ⟨(3,1),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1778 (h : Good 2 p1467) : Good 3 p1778 :=
  pick (m := ⟨(3,1),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1779 (h : Good 2 p1637) : Good 3 p1779 :=
  pick (m := ⟨(2,7),(2,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1780 (h : Good 2 p1474) : Good 3 p1780 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1781 (h : Good 2 p1687) : Good 3 p1781 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1782 (h : Good 2 p1476) : Good 3 p1782 :=
  pick (m := ⟨(7,2),(5,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1783 (h : Good 2 p1477) : Good 3 p1783 :=
  pick (m := ⟨(7,2),(5,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1784 (h : Good 2 p1478) : Good 3 p1784 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1785 (h : Good 2 p1479) : Good 3 p1785 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1786 (h : Good 2 p1480) : Good 3 p1786 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1787 (h : Good 2 p1481) : Good 3 p1787 :=
  pick (m := ⟨(4,0),(2,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1788 (h : Good 2 p1482) : Good 3 p1788 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1789 (h : Good 2 p1483) : Good 3 p1789 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1790 (h : Good 2 p1484) : Good 3 p1790 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1791 (h : Good 2 p1485) : Good 3 p1791 :=
  pick (m := ⟨(4,3),(5,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1792 (h : Good 2 p1486) : Good 3 p1792 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1793 (h : Good 2 p1487) : Good 3 p1793 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1794 (h : Good 2 p1487) : Good 3 p1794 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1795 (h : Good 2 p1488) : Good 3 p1795 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1796 (h : Good 2 p1489) : Good 3 p1796 :=
  pick (m := ⟨(6,4),(5,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1797 (h : Good 2 p1490) : Good 3 p1797 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1798 (h : Good 2 p1491) : Good 3 p1798 :=
  pick (m := ⟨(6,4),(5,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1799 (h : Good 2 p1492) : Good 3 p1799 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
end ChessNc6Mate
