import ChessNc6Positions

namespace ChessNc6Mate
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMateDag
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem c1980 (h : Good 2 p1650) : Good 3 p1980 :=
  pick (m := ⟨(0,7),(0,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1981 (h : Good 2 p1651) : Good 3 p1981 :=
  pick (m := ⟨(0,7),(0,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1982 (h : Good 2 p1636) : Good 3 p1982 :=
  pick (m := ⟨(0,7),(3,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1983 (h : Good 2 p1471) : Good 3 p1983 :=
  pick (m := ⟨(0,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1984 (h : Good 2 p1473) : Good 3 p1984 :=
  pick (m := ⟨(0,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1985 (h : Good 2 p1697) : Good 3 p1985 :=
  pick (m := ⟨(0,0),(3,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1986 (h : Good 2 p1475) : Good 3 p1986 :=
  pick (m := ⟨(0,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1987 (h : Good 2 p1698) : Good 3 p1987 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1988 (h : Good 2 p1702) : Good 3 p1988 :=
  pick (m := ⟨(0,0),(3,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1989 (h : Good 2 p1699) : Good 3 p1989 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1990 (h : Good 2 p1700) : Good 3 p1990 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1991 (h : Good 2 p1701) : Good 3 p1991 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1992 (h : Good 2 p1703) : Good 3 p1992 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1993 (h : Good 2 p1704) : Good 3 p1993 :=
  pick (m := ⟨(2,5),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1994 (h : Good 2 p1705) : Good 3 p1994 :=
  pick (m := ⟨(2,3),(4,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1995 (h : Good 2 p1706) : Good 3 p1995 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1996 (h : Good 2 p1707) : Good 3 p1996 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1997 (h : Good 2 p1708) : Good 3 p1997 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1998 (h : Good 2 p1709) : Good 3 p1998 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1999 (h : Good 2 p1710) : Good 3 p1999 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2000 (h : Good 2 p1711) : Good 3 p2000 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2001 (h : Good 2 p1712) : Good 3 p2001 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2002 (h : Good 2 p1713) : Good 3 p2002 :=
  pick (m := ⟨(2,5),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2003 (h : Good 2 p1715) : Good 3 p2003 :=
  pick (m := ⟨(2,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2004 (h : Good 2 p1714) : Good 3 p2004 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2005 (h : Good 2 p1716) : Good 3 p2005 :=
  pick (m := ⟨(2,5),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2006 (h : Good 2 p1717) : Good 3 p2006 :=
  pick (m := ⟨(2,5),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2007 (h : Good 2 p1719) : Good 3 p2007 :=
  pick (m := ⟨(2,5),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2008 (h : Good 2 p1718) : Good 3 p2008 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2009 (h : Good 2 p1720) : Good 3 p2009 :=
  pick (m := ⟨(2,5),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2010 (h : Good 2 p1722) : Good 3 p2010 :=
  pick (m := ⟨(3,1),(5,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2011 (h : Good 2 p1721) : Good 3 p2011 :=
  pick (m := ⟨(2,3),(4,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2012 (h : Good 2 p1724) : Good 3 p2012 :=
  pick (m := ⟨(2,5),(5,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2013 (h : Good 2 p1723) : Good 3 p2013 :=
  pick (m := ⟨(5,0),(4,1),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2014 (h : Good 2 p1725) : Good 3 p2014 :=
  pick (m := ⟨(2,5),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2015 (h : Good 2 p1726) : Good 3 p2015 :=
  pick (m := ⟨(2,5),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2016 (h : Good 2 p1727) : Good 3 p2016 :=
  pick (m := ⟨(2,5),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2017 (h : Good 2 p1728) : Good 3 p2017 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2018 (h : Good 2 p1729) : Good 3 p2018 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2019 (h : Good 2 p1732) : Good 3 p2019 :=
  pick (m := ⟨(3,5),(3,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2020 (h : Good 2 p1733) : Good 3 p2020 :=
  pick (m := ⟨(3,5),(3,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2021 (h : Good 2 p1730) : Good 3 p2021 :=
  pick (m := ⟨(3,1),(5,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2022 (h : Good 2 p1731) : Good 3 p2022 :=
  pick (m := ⟨(5,0),(7,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2023 (h : Good 2 p1734) : Good 3 p2023 :=
  pick (m := ⟨(4,4),(5,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2024 (h : Good 2 p1735) : Good 3 p2024 :=
  pick (m := ⟨(4,4),(5,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2025 (h : Good 2 p1736) : Good 3 p2025 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
private def es2026 : List Edge := [⟨⟨(3,6),(4,6),none⟩,p715,1⟩, ⟨⟨(3,6),(4,5),none⟩,p1747,3⟩]
theorem c2026 (h_0 : Good 1 p715) (h_1 : Good 3 p1747) : Good 4 p2026 :=
  reply (sample := ⟨(3,6),(4,6),none⟩) 3 es2026 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2027 : List Edge := [⟨⟨(3,6),(4,6),none⟩,p717,1⟩, ⟨⟨(3,6),(4,5),none⟩,p1748,3⟩]
theorem c2027 (h_0 : Good 1 p717) (h_1 : Good 3 p1748) : Good 4 p2027 :=
  reply (sample := ⟨(3,6),(4,6),none⟩) 3 es2027 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2028 : List Edge := [⟨⟨(3,6),(4,6),none⟩,p719,1⟩, ⟨⟨(3,6),(4,5),none⟩,p1749,3⟩]
theorem c2028 (h_0 : Good 1 p719) (h_1 : Good 3 p1749) : Good 4 p2028 :=
  reply (sample := ⟨(3,6),(4,6),none⟩) 3 es2028 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2029 : List Edge := [⟨⟨(3,6),(4,6),none⟩,p720,1⟩, ⟨⟨(3,6),(4,5),none⟩,p1750,3⟩]
theorem c2029 (h_0 : Good 1 p720) (h_1 : Good 3 p1750) : Good 4 p2029 :=
  reply (sample := ⟨(3,6),(4,6),none⟩) 3 es2029 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2030 : List Edge := [⟨⟨(3,6),(4,6),none⟩,p711,1⟩, ⟨⟨(3,6),(4,5),none⟩,p1752,3⟩]
theorem c2030 (h_0 : Good 1 p711) (h_1 : Good 3 p1752) : Good 4 p2030 :=
  reply (sample := ⟨(3,6),(4,6),none⟩) 3 es2030 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2031 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p705,1⟩, ⟨⟨(4,6),(5,6),none⟩,p721,1⟩, ⟨⟨(4,6),(4,5),none⟩,p1753,3⟩, ⟨⟨(7,6),(7,5),none⟩,p708,1⟩, ⟨⟨(6,6),(6,5),none⟩,p714,1⟩, ⟨⟨(5,5),(5,4),none⟩,p711,1⟩, ⟨⟨(7,6),(7,4),none⟩,p709,1⟩, ⟨⟨(6,6),(6,4),none⟩,p713,1⟩]
theorem c2031 (h_0 : Good 1 p705) (h_1 : Good 1 p721) (h_2 : Good 3 p1753) (h_3 : Good 1 p708) (h_4 : Good 1 p714) (h_5 : Good 1 p711) (h_6 : Good 1 p709) (h_7 : Good 1 p713) : Good 4 p2031 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 3 es2031 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.nil)))))))))
private def es2032 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p707,1⟩, ⟨⟨(6,7),(5,5),none⟩,p706,1⟩, ⟨⟨(4,6),(4,5),none⟩,p1749,3⟩, ⟨⟨(7,6),(7,5),none⟩,p717,1⟩, ⟨⟨(6,6),(6,5),none⟩,p715,1⟩, ⟨⟨(5,6),(5,5),none⟩,p710,1⟩, ⟨⟨(7,6),(7,4),none⟩,p718,1⟩, ⟨⟨(6,6),(6,4),none⟩,p716,1⟩, ⟨⟨(5,6),(5,4),none⟩,p712,1⟩]
theorem c2032 (h_0 : Good 1 p707) (h_1 : Good 1 p706) (h_2 : Good 3 p1749) (h_3 : Good 1 p717) (h_4 : Good 1 p715) (h_5 : Good 1 p710) (h_6 : Good 1 p718) (h_7 : Good 1 p716) (h_8 : Good 1 p712) : Good 4 p2032 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 3 es2032 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.nil))))))))))
private def es2033 : List Edge := [⟨⟨(3,6),(4,6),none⟩,p722,1⟩, ⟨⟨(3,6),(4,5),none⟩,p1755,3⟩]
theorem c2033 (h_0 : Good 1 p722) (h_1 : Good 3 p1755) : Good 4 p2033 :=
  reply (sample := ⟨(3,6),(4,6),none⟩) 3 es2033 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2034 : List Edge := [⟨⟨(6,6),(5,5),none⟩,p1766,3⟩]
theorem c2034 (h_0 : Good 3 p1766) : Good 4 p2034 :=
  reply (sample := ⟨(6,6),(5,5),none⟩) 3 es2034 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2035 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1780,3⟩, ⟨⟨(4,6),(5,6),none⟩,p750,1⟩, ⟨⟨(5,5),(6,7),none⟩,p765,1⟩, ⟨⟨(5,5),(4,7),none⟩,p734,1⟩, ⟨⟨(5,5),(3,6),none⟩,p736,1⟩, ⟨⟨(5,5),(7,4),none⟩,p744,1⟩, ⟨⟨(5,5),(3,4),none⟩,p743,1⟩, ⟨⟨(5,5),(6,3),none⟩,p745,1⟩, ⟨⟨(5,5),(4,3),none⟩,p1763,3⟩, ⟨⟨(7,6),(7,5),none⟩,p1760,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1765,3⟩, ⟨⟨(0,5),(0,4),none⟩,p1762,3⟩, ⟨⟨(7,6),(7,4),none⟩,p1761,3⟩, ⟨⟨(6,6),(6,4),none⟩,p1764,3⟩]
theorem c2035 (h_0 : Good 3 p1780) (h_1 : Good 1 p750) (h_2 : Good 1 p765) (h_3 : Good 1 p734) (h_4 : Good 1 p736) (h_5 : Good 1 p744) (h_6 : Good 1 p743) (h_7 : Good 1 p745) (h_8 : Good 3 p1763) (h_9 : Good 3 p1760) (h_10 : Good 3 p1765) (h_11 : Good 3 p1762) (h_12 : Good 3 p1761) (h_13 : Good 3 p1764) : Good 4 p2035 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 3 es2035 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.cons h_13 (.nil)))))))))))))))
private def es2036 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1781,3⟩, ⟨⟨(7,6),(7,5),none⟩,p1767,3⟩, ⟨⟨(6,6),(6,5),none⟩,p747,1⟩, ⟨⟨(0,5),(0,4),none⟩,p1769,3⟩, ⟨⟨(7,6),(7,4),none⟩,p1768,3⟩]
theorem c2036 (h_0 : Good 3 p1781) (h_1 : Good 3 p1767) (h_2 : Good 1 p747) (h_3 : Good 3 p1769) (h_4 : Good 3 p1768) : Good 4 p2036 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 3 es2036 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.nil))))))
private def es2037 : List Edge := [⟨⟨(4,5),(3,4),none⟩,p1770,3⟩]
theorem c2037 (h_0 : Good 3 p1770) : Good 4 p2037 :=
  reply (sample := ⟨(4,5),(3,4),none⟩) 3 es2037 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2038 : List Edge := [⟨⟨(4,5),(3,4),none⟩,p1771,3⟩]
theorem c2038 (h_0 : Good 3 p1771) : Good 4 p2038 :=
  reply (sample := ⟨(4,5),(3,4),none⟩) 3 es2038 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2039 : List Edge := [⟨⟨(2,7),(3,7),none⟩,p827,1⟩, ⟨⟨(5,6),(5,4),none⟩,p1782,3⟩]
theorem c2039 (h_0 : Good 1 p827) (h_1 : Good 3 p1782) : Good 4 p2039 :=
  reply (sample := ⟨(2,7),(3,7),none⟩) 3 es2039 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2040 : List Edge := [⟨⟨(2,7),(3,7),none⟩,p828,1⟩, ⟨⟨(5,6),(5,4),none⟩,p1783,3⟩]
theorem c2040 (h_0 : Good 1 p828) (h_1 : Good 3 p1783) : Good 4 p2040 :=
  reply (sample := ⟨(2,7),(3,7),none⟩) 3 es2040 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2041 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1784,3⟩]
theorem c2041 (h_0 : Good 3 p1784) : Good 4 p2041 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 3 es2041 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2042 : List Edge := [⟨⟨(3,7),(4,7),none⟩,p975,1⟩, ⟨⟨(5,7),(3,5),none⟩,p1790,3⟩]
theorem c2042 (h_0 : Good 1 p975) (h_1 : Good 3 p1790) : Good 4 p2042 :=
  reply (sample := ⟨(3,7),(4,7),none⟩) 3 es2042 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2043 : List Edge := [⟨⟨(3,7),(4,7),none⟩,p1836,3⟩, ⟨⟨(5,7),(3,5),none⟩,p1792,3⟩]
theorem c2043 (h_0 : Good 3 p1836) (h_1 : Good 3 p1792) : Good 4 p2043 :=
  reply (sample := ⟨(3,7),(4,7),none⟩) 3 es2043 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2044 : List Edge := [⟨⟨(3,7),(4,7),none⟩,p1008,1⟩, ⟨⟨(5,7),(3,5),none⟩,p1789,3⟩]
theorem c2044 (h_0 : Good 1 p1008) (h_1 : Good 3 p1789) : Good 4 p2044 :=
  reply (sample := ⟨(3,7),(4,7),none⟩) 3 es2044 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2045 : List Edge := [⟨⟨(3,7),(4,7),none⟩,p955,1⟩, ⟨⟨(6,6),(5,5),none⟩,p1791,3⟩]
theorem c2045 (h_0 : Good 1 p955) (h_1 : Good 3 p1791) : Good 4 p2045 :=
  reply (sample := ⟨(3,7),(4,7),none⟩) 3 es2045 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2046 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p952,1⟩, ⟨⟨(3,7),(4,7),none⟩,p1011,1⟩, ⟨⟨(3,7),(2,7),none⟩,p799,1⟩, ⟨⟨(3,7),(1,7),none⟩,p726,1⟩, ⟨⟨(3,7),(0,7),none⟩,p1412,1⟩, ⟨⟨(3,7),(3,6),none⟩,p1034,1⟩, ⟨⟨(3,7),(3,5),none⟩,p1064,1⟩, ⟨⟨(3,7),(3,4),none⟩,p1058,1⟩, ⟨⟨(3,7),(3,3),none⟩,p1061,1⟩, ⟨⟨(3,7),(3,2),none⟩,p1059,1⟩, ⟨⟨(3,7),(3,1),none⟩,p1060,1⟩, ⟨⟨(3,7),(3,0),none⟩,p1850,3⟩, ⟨⟨(6,6),(5,5),none⟩,p892,1⟩, ⟨⟨(7,6),(7,5),none⟩,p893,1⟩, ⟨⟨(6,6),(6,5),none⟩,p890,1⟩, ⟨⟨(0,5),(0,4),none⟩,p895,1⟩, ⟨⟨(4,4),(4,3),none⟩,p896,1⟩, ⟨⟨(7,6),(7,4),none⟩,p894,1⟩]
theorem c2046 (h_0 : Good 1 p952) (h_1 : Good 1 p1011) (h_2 : Good 1 p799) (h_3 : Good 1 p726) (h_4 : Good 1 p1412) (h_5 : Good 1 p1034) (h_6 : Good 1 p1064) (h_7 : Good 1 p1058) (h_8 : Good 1 p1061) (h_9 : Good 1 p1059) (h_10 : Good 1 p1060) (h_11 : Good 3 p1850) (h_12 : Good 1 p892) (h_13 : Good 1 p893) (h_14 : Good 1 p890) (h_15 : Good 1 p895) (h_16 : Good 1 p896) (h_17 : Good 1 p894) : Good 4 p2046 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 3 es2046 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.cons h_13 (.cons h_14 (.cons h_15 (.cons h_16 (.cons h_17 (.nil)))))))))))))))))))
private def es2047 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1830,3⟩, ⟨⟨(7,7),(7,6),none⟩,p1812,3⟩, ⟨⟨(7,7),(7,5),none⟩,p1811,3⟩, ⟨⟨(3,7),(4,7),none⟩,p1014,1⟩, ⟨⟨(3,7),(2,7),none⟩,p801,1⟩, ⟨⟨(3,7),(1,7),none⟩,p728,1⟩, ⟨⟨(3,7),(0,7),none⟩,p1415,1⟩, ⟨⟨(3,7),(3,6),none⟩,p1073,1⟩, ⟨⟨(3,7),(3,5),none⟩,p1119,1⟩, ⟨⟨(3,7),(3,4),none⟩,p1875,3⟩, ⟨⟨(3,7),(3,3),none⟩,p1869,3⟩, ⟨⟨(3,7),(3,2),none⟩,p1870,3⟩, ⟨⟨(3,7),(3,1),none⟩,p1872,3⟩, ⟨⟨(3,7),(3,0),none⟩,p1871,3⟩, ⟨⟨(6,6),(6,5),none⟩,p908,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1795,3⟩, ⟨⟨(7,4),(7,3),none⟩,p1805,3⟩, ⟨⟨(4,4),(4,3),none⟩,p1806,3⟩, ⟨⟨(0,6),(0,4),none⟩,p1794,3⟩]
theorem c2047 (h_0 : Good 3 p1830) (h_1 : Good 3 p1812) (h_2 : Good 3 p1811) (h_3 : Good 1 p1014) (h_4 : Good 1 p801) (h_5 : Good 1 p728) (h_6 : Good 1 p1415) (h_7 : Good 1 p1073) (h_8 : Good 1 p1119) (h_9 : Good 3 p1875) (h_10 : Good 3 p1869) (h_11 : Good 3 p1870) (h_12 : Good 3 p1872) (h_13 : Good 3 p1871) (h_14 : Good 1 p908) (h_15 : Good 3 p1795) (h_16 : Good 3 p1805) (h_17 : Good 3 p1806) (h_18 : Good 3 p1794) : Good 4 p2047 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 3 es2047 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.cons h_13 (.cons h_14 (.cons h_15 (.cons h_16 (.cons h_17 (.cons h_18 (.nil))))))))))))))))))))
private def es2048 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1831,3⟩, ⟨⟨(3,7),(4,7),none⟩,p1015,1⟩, ⟨⟨(3,7),(2,7),none⟩,p802,1⟩, ⟨⟨(3,7),(1,7),none⟩,p729,1⟩, ⟨⟨(3,7),(0,7),none⟩,p1416,1⟩, ⟨⟨(3,7),(3,6),none⟩,p1074,1⟩, ⟨⟨(3,7),(3,5),none⟩,p1131,1⟩, ⟨⟨(3,7),(3,4),none⟩,p1121,1⟩, ⟨⟨(3,7),(3,3),none⟩,p1122,1⟩, ⟨⟨(3,7),(3,2),none⟩,p1123,1⟩, ⟨⟨(3,7),(3,1),none⟩,p1124,1⟩, ⟨⟨(3,7),(3,0),none⟩,p1879,3⟩, ⟨⟨(7,6),(7,5),none⟩,p1802,3⟩, ⟨⟨(6,6),(6,5),none⟩,p906,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1798,3⟩, ⟨⟨(7,6),(7,4),none⟩,p1804,3⟩, ⟨⟨(0,6),(0,4),none⟩,p1796,3⟩]
theorem c2048 (h_0 : Good 3 p1831) (h_1 : Good 1 p1015) (h_2 : Good 1 p802) (h_3 : Good 1 p729) (h_4 : Good 1 p1416) (h_5 : Good 1 p1074) (h_6 : Good 1 p1131) (h_7 : Good 1 p1121) (h_8 : Good 1 p1122) (h_9 : Good 1 p1123) (h_10 : Good 1 p1124) (h_11 : Good 3 p1879) (h_12 : Good 3 p1802) (h_13 : Good 1 p906) (h_14 : Good 3 p1798) (h_15 : Good 3 p1804) (h_16 : Good 3 p1796) : Good 4 p2048 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 3 es2048 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.cons h_13 (.cons h_14 (.cons h_15 (.cons h_16 (.nil))))))))))))))))))
private def es2049 : List Edge := [⟨⟨(6,3),(5,5),none⟩,p1808,3⟩, ⟨⟨(5,6),(5,5),none⟩,p900,1⟩]
theorem c2049 (h_0 : Good 3 p1808) (h_1 : Good 1 p900) : Good 4 p2049 :=
  reply (sample := ⟨(6,3),(5,5),none⟩) 3 es2049 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2050 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1811,3⟩, ⟨⟨(7,5),(5,5),none⟩,p1813,3⟩, ⟨⟨(5,6),(5,5),none⟩,p913,1⟩]
theorem c2050 (h_0 : Good 3 p1811) (h_1 : Good 3 p1813) (h_2 : Good 1 p913) : Good 4 p2050 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 3 es2050 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2051 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1812,3⟩, ⟨⟨(5,6),(5,5),none⟩,p915,1⟩]
theorem c2051 (h_0 : Good 3 p1812) (h_1 : Good 1 p915) : Good 4 p2051 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 3 es2051 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2052 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1793,3⟩, ⟨⟨(5,6),(5,5),none⟩,p925,1⟩]
theorem c2052 (h_0 : Good 3 p1793) (h_1 : Good 1 p925) : Good 4 p2052 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 3 es2052 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2053 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1795,3⟩, ⟨⟨(5,6),(5,5),none⟩,p927,1⟩]
theorem c2053 (h_0 : Good 3 p1795) (h_1 : Good 1 p927) : Good 4 p2053 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 3 es2053 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2054 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p906,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1819,3⟩]
theorem c2054 (h_0 : Good 1 p906) (h_1 : Good 3 p1819) : Good 4 p2054 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 3 es2054 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2055 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1805,3⟩, ⟨⟨(5,6),(5,5),none⟩,p934,1⟩]
theorem c2055 (h_0 : Good 3 p1805) (h_1 : Good 1 p934) : Good 4 p2055 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 3 es2055 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2056 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1806,3⟩, ⟨⟨(5,6),(5,5),none⟩,p937,1⟩]
theorem c2056 (h_0 : Good 3 p1806) (h_1 : Good 1 p937) : Good 4 p2056 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 3 es2056 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2057 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1808,3⟩, ⟨⟨(5,6),(5,5),none⟩,p940,1⟩]
theorem c2057 (h_0 : Good 3 p1808) (h_1 : Good 1 p940) : Good 4 p2057 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 3 es2057 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2058 : List Edge := [⟨⟨(4,6),(4,5),none⟩,p1827,3⟩, ⟨⟨(3,7),(3,6),none⟩,p1279,1⟩]
theorem c2058 (h_0 : Good 3 p1827) (h_1 : Good 1 p1279) : Good 4 p2058 :=
  reply (sample := ⟨(4,6),(4,5),none⟩) 3 es2058 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2059 : List Edge := [⟨⟨(4,6),(4,5),none⟩,p1828,3⟩, ⟨⟨(3,7),(3,6),none⟩,p1281,1⟩]
theorem c2059 (h_0 : Good 3 p1828) (h_1 : Good 1 p1281) : Good 4 p2059 :=
  reply (sample := ⟨(4,6),(4,5),none⟩) 3 es2059 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2060 : List Edge := [⟨⟨(5,4),(6,5),none⟩,p1826,3⟩, ⟨⟨(5,4),(5,5),none⟩,p948,1⟩, ⟨⟨(5,4),(6,3),none⟩,p949,1⟩]
theorem c2060 (h_0 : Good 3 p1826) (h_1 : Good 1 p948) (h_2 : Good 1 p949) : Good 4 p2060 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 3 es2060 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2061 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1833,3⟩]
theorem c2061 (h_0 : Good 3 p1833) : Good 4 p2061 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 3 es2061 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2062 : List Edge := [⟨⟨(5,4),(4,3),none⟩,p1854,3⟩]
theorem c2062 (h_0 : Good 3 p1854) : Good 4 p2062 :=
  reply (sample := ⟨(5,4),(4,3),none⟩) 3 es2062 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2063 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1956,3⟩, ⟨⟨(4,6),(3,7),none⟩,p812,1⟩, ⟨⟨(7,5),(6,7),none⟩,p1951,3⟩, ⟨⟨(7,5),(5,4),none⟩,p1884,3⟩, ⟨⟨(7,5),(6,3),none⟩,p1883,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1862,3⟩, ⟨⟨(5,6),(5,5),none⟩,p1081,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1851,3⟩, ⟨⟨(4,4),(4,3),none⟩,p1880,3⟩, ⟨⟨(6,6),(6,4),none⟩,p1865,3⟩, ⟨⟨(5,6),(5,4),none⟩,p1859,3⟩, ⟨⟨(0,6),(0,4),none⟩,p1847,3⟩]
theorem c2063 (h_0 : Good 3 p1956) (h_1 : Good 1 p812) (h_2 : Good 3 p1951) (h_3 : Good 3 p1884) (h_4 : Good 3 p1883) (h_5 : Good 3 p1862) (h_6 : Good 1 p1081) (h_7 : Good 3 p1851) (h_8 : Good 3 p1880) (h_9 : Good 3 p1865) (h_10 : Good 3 p1859) (h_11 : Good 3 p1847) : Good 4 p2063 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 3 es2063 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.nil)))))))))))))
private def es2064 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1857,3⟩]
theorem c2064 (h_0 : Good 3 p1857) : Good 4 p2064 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 3 es2064 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2065 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1957,3⟩, ⟨⟨(4,6),(3,7),none⟩,p813,1⟩, ⟨⟨(7,5),(6,7),none⟩,p1952,3⟩, ⟨⟨(7,5),(5,4),none⟩,p1887,3⟩, ⟨⟨(7,5),(6,3),none⟩,p1885,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1863,3⟩, ⟨⟨(5,6),(5,5),none⟩,p1083,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1852,3⟩, ⟨⟨(4,4),(4,3),none⟩,p1881,3⟩, ⟨⟨(6,6),(6,4),none⟩,p1866,3⟩, ⟨⟨(5,6),(5,4),none⟩,p1860,3⟩, ⟨⟨(0,6),(0,4),none⟩,p1848,3⟩]
theorem c2065 (h_0 : Good 3 p1957) (h_1 : Good 1 p813) (h_2 : Good 3 p1952) (h_3 : Good 3 p1887) (h_4 : Good 3 p1885) (h_5 : Good 3 p1863) (h_6 : Good 1 p1083) (h_7 : Good 3 p1852) (h_8 : Good 3 p1881) (h_9 : Good 3 p1866) (h_10 : Good 3 p1860) (h_11 : Good 3 p1848) : Good 4 p2065 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 3 es2065 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.nil)))))))))))))
private def es2066 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1958,3⟩, ⟨⟨(4,6),(3,7),none⟩,p814,1⟩, ⟨⟨(7,5),(6,7),none⟩,p1953,3⟩, ⟨⟨(7,5),(5,4),none⟩,p1888,3⟩, ⟨⟨(7,5),(6,3),none⟩,p1886,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1864,3⟩, ⟨⟨(5,6),(5,5),none⟩,p1084,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1853,3⟩, ⟨⟨(4,4),(4,3),none⟩,p1882,3⟩, ⟨⟨(6,6),(6,4),none⟩,p1867,3⟩, ⟨⟨(5,6),(5,4),none⟩,p1861,3⟩, ⟨⟨(0,6),(0,4),none⟩,p1849,3⟩]
theorem c2066 (h_0 : Good 3 p1958) (h_1 : Good 1 p814) (h_2 : Good 3 p1953) (h_3 : Good 3 p1888) (h_4 : Good 3 p1886) (h_5 : Good 3 p1864) (h_6 : Good 1 p1084) (h_7 : Good 3 p1853) (h_8 : Good 3 p1882) (h_9 : Good 3 p1867) (h_10 : Good 3 p1861) (h_11 : Good 3 p1849) : Good 4 p2066 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 3 es2066 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.nil)))))))))))))
private def es2067 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1858,3⟩]
theorem c2067 (h_0 : Good 3 p1858) : Good 4 p2067 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 3 es2067 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2068 : List Edge := [⟨⟨(6,6),(5,5),none⟩,p1890,3⟩]
theorem c2068 (h_0 : Good 3 p1890) : Good 4 p2068 :=
  reply (sample := ⟨(6,6),(5,5),none⟩) 3 es2068 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2069 : List Edge := [⟨⟨(1,4),(0,4),none⟩,p1901,3⟩, ⟨⟨(1,4),(2,3),none⟩,p1897,3⟩, ⟨⟨(1,4),(0,3),none⟩,p1899,3⟩]
theorem c2069 (h_0 : Good 3 p1901) (h_1 : Good 3 p1897) (h_2 : Good 3 p1899) : Good 4 p2069 :=
  reply (sample := ⟨(1,4),(0,4),none⟩) 3 es2069 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
end ChessNc6Mate
