import ChessNc6Positions

namespace ChessNc6Mate
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMateDag
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem c2160 (h : Good 4 p2078) : Good 5 p2160 :=
  pick (m := ⟨(3,1),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2161 (h : Good 4 p2079) : Good 5 p2161 :=
  pick (m := ⟨(5,0),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2162 (h : Good 4 p2080) : Good 5 p2162 :=
  pick (m := ⟨(5,0),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2163 (h : Good 4 p2081) : Good 5 p2163 :=
  pick (m := ⟨(3,1),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2164 (h : Good 4 p2069) : Good 5 p2164 :=
  pick (m := ⟨(0,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2165 (h : Good 4 p2072) : Good 5 p2165 :=
  pick (m := ⟨(0,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2166 (h : Good 4 p2074) : Good 5 p2166 :=
  pick (m := ⟨(0,6),(5,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2167 (h : Good 4 p2082) : Good 5 p2167 :=
  pick (m := ⟨(5,0),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2168 (h : Good 4 p2084) : Good 5 p2168 :=
  pick (m := ⟨(4,0),(3,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2169 (h : Good 4 p2086) : Good 5 p2169 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2170 (h : Good 4 p2085) : Good 5 p2170 :=
  pick (m := ⟨(2,4),(3,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2171 (h : Good 4 p2087) : Good 5 p2171 :=
  pick (m := ⟨(4,0),(3,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2172 (h : Good 4 p2088) : Good 5 p2172 :=
  pick (m := ⟨(2,0),(3,1),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2173 (h : Good 4 p2089) : Good 5 p2173 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2174 (h : Good 4 p2083) : Good 5 p2174 :=
  pick (m := ⟨(3,4),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2175 (h : Good 4 p2083) : Good 5 p2175 :=
  pick (m := ⟨(1,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2176 (h : Good 4 p2090) : Good 5 p2176 :=
  pick (m := ⟨(2,3),(3,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2177 (h : Good 4 p2091) : Good 5 p2177 :=
  pick (m := ⟨(1,4),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2178 (h : Good 4 p2035) : Good 5 p2178 :=
  pick (m := ⟨(0,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2179 (h : Good 4 p2092) : Good 5 p2179 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2180 (h : Good 4 p2093) : Good 5 p2180 :=
  pick (m := ⟨(5,0),(7,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2181 (h : Good 4 p2093) : Good 5 p2181 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2182 (h : Good 4 p2094) : Good 5 p2182 :=
  pick (m := ⟨(6,4),(5,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2183 (h : Good 4 p2095) : Good 5 p2183 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2184 (h : Good 4 p2095) : Good 5 p2184 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2185 (h : Good 4 p2096) : Good 5 p2185 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2186 (h : Good 4 p2038) : Good 5 p2186 :=
  pick (m := ⟨(0,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2187 (h : Good 4 p2097) : Good 5 p2187 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2188 (h : Good 4 p2098) : Good 5 p2188 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2189 (h : Good 4 p2099) : Good 5 p2189 :=
  pick (m := ⟨(3,0),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2190 (h : Good 4 p2100) : Good 5 p2190 :=
  pick (m := ⟨(3,0),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2191 (h : Good 4 p2101) : Good 5 p2191 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2192 (h : Good 4 p2102) : Good 5 p2192 :=
  pick (m := ⟨(2,5),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2193 (h : Good 4 p2104) : Good 5 p2193 :=
  pick (m := ⟨(2,6),(5,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2194 (h : Good 4 p2105) : Good 5 p2194 :=
  pick (m := ⟨(2,6),(5,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2195 (h : Good 4 p2103) : Good 5 p2195 :=
  pick (m := ⟨(5,0),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2196 (h : Good 4 p2106) : Good 5 p2196 :=
  pick (m := ⟨(3,1),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2197 (h : Good 4 p2107) : Good 5 p2197 :=
  pick (m := ⟨(3,1),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2198 (h : Good 4 p2109) : Good 5 p2198 :=
  pick (m := ⟨(3,5),(4,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2199 (h : Good 4 p2110) : Good 5 p2199 :=
  pick (m := ⟨(3,5),(4,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2200 (h : Good 4 p2108) : Good 5 p2200 :=
  pick (m := ⟨(5,2),(4,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
private def es2201 : List Edge := [⟨⟨(3,7),(4,6),none⟩,p1740,3⟩, ⟨⟨(3,7),(3,6),none⟩,p2112,5⟩]
theorem c2201 (h_0 : Good 3 p1740) (h_1 : Good 5 p2112) : Good 6 p2201 :=
  reply (sample := ⟨(3,7),(4,6),none⟩) 5 es2201 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2202 : List Edge := [⟨⟨(3,7),(4,6),none⟩,p1742,3⟩, ⟨⟨(3,7),(3,6),none⟩,p2113,5⟩]
theorem c2202 (h_0 : Good 3 p1742) (h_1 : Good 5 p2113) : Good 6 p2202 :=
  reply (sample := ⟨(3,7),(4,6),none⟩) 5 es2202 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2203 : List Edge := [⟨⟨(3,7),(4,6),none⟩,p1745,3⟩, ⟨⟨(3,7),(3,6),none⟩,p2115,5⟩]
theorem c2203 (h_0 : Good 3 p1745) (h_1 : Good 5 p2115) : Good 6 p2203 :=
  reply (sample := ⟨(3,7),(4,6),none⟩) 5 es2203 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2204 : List Edge := [⟨⟨(3,7),(4,6),none⟩,p1746,3⟩, ⟨⟨(3,7),(3,6),none⟩,p2116,5⟩]
theorem c2204 (h_0 : Good 3 p1746) (h_1 : Good 5 p2116) : Good 6 p2204 :=
  reply (sample := ⟨(3,7),(4,6),none⟩) 5 es2204 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2205 : List Edge := [⟨⟨(3,7),(4,6),none⟩,p1738,3⟩, ⟨⟨(3,7),(3,6),none⟩,p2117,5⟩]
theorem c2205 (h_0 : Good 3 p1738) (h_1 : Good 5 p2117) : Good 6 p2205 :=
  reply (sample := ⟨(3,7),(4,6),none⟩) 5 es2205 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2206 : List Edge := [⟨⟨(4,7),(4,6),none⟩,p1754,3⟩, ⟨⟨(4,7),(3,6),none⟩,p2120,5⟩]
theorem c2206 (h_0 : Good 3 p1754) (h_1 : Good 5 p2120) : Good 6 p2206 :=
  reply (sample := ⟨(4,7),(4,6),none⟩) 5 es2206 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2207 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p1744,3⟩, ⟨⟨(4,5),(3,6),none⟩,p2114,5⟩, ⟨⟨(4,5),(5,4),none⟩,p1751,3⟩]
theorem c2207 (h_0 : Good 3 p1744) (h_1 : Good 5 p2114) (h_2 : Good 3 p1751) : Good 6 p2207 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 5 es2207 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2208 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p2121,5⟩, ⟨⟨(5,5),(6,4),none⟩,p1775,3⟩, ⟨⟨(7,6),(7,5),none⟩,p1772,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1776,3⟩, ⟨⟨(0,5),(0,4),none⟩,p1774,3⟩, ⟨⟨(7,6),(7,4),none⟩,p1773,3⟩]
theorem c2208 (h_0 : Good 5 p2121) (h_1 : Good 3 p1775) (h_2 : Good 3 p1772) (h_3 : Good 3 p1776) (h_4 : Good 3 p1774) (h_5 : Good 3 p1773) : Good 6 p2208 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 5 es2208 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.nil)))))))
private def es2209 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p2122,5⟩, ⟨⟨(4,5),(5,5),none⟩,p1778,3⟩, ⟨⟨(4,5),(3,5),none⟩,p1777,3⟩, ⟨⟨(4,5),(3,4),none⟩,p1779,3⟩]
theorem c2209 (h_0 : Good 5 p2122) (h_1 : Good 3 p1778) (h_2 : Good 3 p1777) (h_3 : Good 3 p1779) : Good 6 p2209 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 5 es2209 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.nil)))))
private def es2210 : List Edge := [⟨⟨(3,7),(4,7),none⟩,p1834,3⟩, ⟨⟨(5,7),(3,5),none⟩,p2130,5⟩]
theorem c2210 (h_0 : Good 3 p1834) (h_1 : Good 5 p2130) : Good 6 p2210 :=
  reply (sample := ⟨(3,7),(4,7),none⟩) 5 es2210 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2211 : List Edge := [⟨⟨(3,7),(4,7),none⟩,p1007,1⟩, ⟨⟨(6,7),(4,6),none⟩,p1787,3⟩, ⟨⟨(6,7),(5,5),none⟩,p2127,5⟩, ⟨⟨(5,7),(4,6),none⟩,p1788,3⟩, ⟨⟨(5,6),(5,5),none⟩,p2129,5⟩]
theorem c2211 (h_0 : Good 1 p1007) (h_1 : Good 3 p1787) (h_2 : Good 5 p2127) (h_3 : Good 3 p1788) (h_4 : Good 5 p2129) : Good 6 p2211 :=
  reply (sample := ⟨(3,7),(4,7),none⟩) 5 es2211 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.nil))))))
private def es2212 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1832,3⟩, ⟨⟨(3,7),(4,7),none⟩,p1845,3⟩, ⟨⟨(3,7),(2,7),none⟩,p1785,3⟩, ⟨⟨(3,7),(1,7),none⟩,p1757,3⟩, ⟨⟨(3,7),(0,7),none⟩,p1992,3⟩, ⟨⟨(3,7),(3,6),none⟩,p1856,3⟩, ⟨⟨(3,7),(3,5),none⟩,p1889,3⟩, ⟨⟨(3,7),(3,4),none⟩,p2151,5⟩, ⟨⟨(3,7),(3,3),none⟩,p2147,5⟩, ⟨⟨(3,7),(3,2),none⟩,p2148,5⟩, ⟨⟨(3,7),(3,1),none⟩,p2150,5⟩, ⟨⟨(3,7),(3,0),none⟩,p2149,5⟩, ⟨⟨(7,5),(6,7),none⟩,p2144,5⟩, ⟨⟨(7,5),(5,4),none⟩,p1810,3⟩, ⟨⟨(7,5),(6,3),none⟩,p2134,5⟩, ⟨⟨(6,6),(6,5),none⟩,p1800,3⟩, ⟨⟨(5,6),(5,5),none⟩,p898,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1799,3⟩, ⟨⟨(4,4),(4,3),none⟩,p1809,3⟩, ⟨⟨(6,6),(6,4),none⟩,p1801,3⟩, ⟨⟨(5,6),(5,4),none⟩,p902,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1797,3⟩]
theorem c2212 (h_0 : Good 3 p1832) (h_1 : Good 3 p1845) (h_2 : Good 3 p1785) (h_3 : Good 3 p1757) (h_4 : Good 3 p1992) (h_5 : Good 3 p1856) (h_6 : Good 3 p1889) (h_7 : Good 5 p2151) (h_8 : Good 5 p2147) (h_9 : Good 5 p2148) (h_10 : Good 5 p2150) (h_11 : Good 5 p2149) (h_12 : Good 5 p2144) (h_13 : Good 3 p1810) (h_14 : Good 5 p2134) (h_15 : Good 3 p1800) (h_16 : Good 1 p898) (h_17 : Good 3 p1799) (h_18 : Good 3 p1809) (h_19 : Good 3 p1801) (h_20 : Good 1 p902) (h_21 : Good 3 p1797) : Good 6 p2212 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 5 es2212 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.cons h_13 (.cons h_14 (.cons h_15 (.cons h_16 (.cons h_17 (.cons h_18 (.cons h_19 (.cons h_20 (.cons h_21 (.nil)))))))))))))))))))))))
private def es2213 : List Edge := [⟨⟨(4,5),(5,4),none⟩,p1815,3⟩, ⟨⟨(3,7),(3,4),none⟩,p2155,5⟩]
theorem c2213 (h_0 : Good 3 p1815) (h_1 : Good 5 p2155) : Good 6 p2213 :=
  reply (sample := ⟨(4,5),(5,4),none⟩) 5 es2213 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2214 : List Edge := [⟨⟨(4,5),(5,4),none⟩,p1816,3⟩, ⟨⟨(3,7),(3,4),none⟩,p2157,5⟩]
theorem c2214 (h_0 : Good 3 p1816) (h_1 : Good 5 p2157) : Good 6 p2214 :=
  reply (sample := ⟨(4,5),(5,4),none⟩) 5 es2214 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2215 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p2131,5⟩, ⟨⟨(5,6),(5,5),none⟩,p928,1⟩]
theorem c2215 (h_0 : Good 5 p2131) (h_1 : Good 1 p928) : Good 6 p2215 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 5 es2215 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2216 : List Edge := [⟨⟨(7,7),(7,6),none⟩,p914,1⟩, ⟨⟨(3,7),(4,7),none⟩,p1017,1⟩, ⟨⟨(3,7),(2,7),none⟩,p803,1⟩, ⟨⟨(3,7),(1,7),none⟩,p730,1⟩, ⟨⟨(3,7),(0,7),none⟩,p1423,1⟩, ⟨⟨(3,7),(3,6),none⟩,p1225,1⟩, ⟨⟨(3,7),(3,5),none⟩,p1242,1⟩, ⟨⟨(3,7),(3,4),none⟩,p1928,3⟩, ⟨⟨(3,7),(3,3),none⟩,p1925,3⟩, ⟨⟨(3,7),(3,2),none⟩,p1926,3⟩, ⟨⟨(3,7),(3,1),none⟩,p1927,3⟩, ⟨⟨(3,7),(3,0),none⟩,p2168,5⟩, ⟨⟨(4,6),(5,6),none⟩,p1825,3⟩, ⟨⟨(6,6),(6,5),none⟩,p944,1⟩, ⟨⟨(0,6),(0,5),none⟩,p926,1⟩, ⟨⟨(7,5),(7,4),none⟩,p935,1⟩, ⟨⟨(5,5),(5,4),none⟩,p938,1⟩, ⟨⟨(4,4),(4,3),none⟩,p933,1⟩, ⟨⟨(6,6),(6,4),none⟩,p941,1⟩, ⟨⟨(0,6),(0,4),none⟩,p924,1⟩]
theorem c2216 (h_0 : Good 1 p914) (h_1 : Good 1 p1017) (h_2 : Good 1 p803) (h_3 : Good 1 p730) (h_4 : Good 1 p1423) (h_5 : Good 1 p1225) (h_6 : Good 1 p1242) (h_7 : Good 3 p1928) (h_8 : Good 3 p1925) (h_9 : Good 3 p1926) (h_10 : Good 3 p1927) (h_11 : Good 5 p2168) (h_12 : Good 3 p1825) (h_13 : Good 1 p944) (h_14 : Good 1 p926) (h_15 : Good 1 p935) (h_16 : Good 1 p938) (h_17 : Good 1 p933) (h_18 : Good 1 p941) (h_19 : Good 1 p924) : Good 6 p2216 :=
  reply (sample := ⟨(7,7),(7,6),none⟩) 5 es2216 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.cons h_13 (.cons h_14 (.cons h_15 (.cons h_16 (.cons h_17 (.cons h_18 (.cons h_19 (.nil)))))))))))))))))))))
private def es2217 : List Edge := [⟨⟨(7,7),(7,6),none⟩,p2136,5⟩, ⟨⟨(7,7),(7,5),none⟩,p2135,5⟩, ⟨⟨(6,7),(7,5),none⟩,p1807,3⟩, ⟨⟨(6,7),(5,5),none⟩,p2132,5⟩, ⟨⟨(3,7),(4,7),none⟩,p1846,3⟩, ⟨⟨(3,7),(2,7),none⟩,p1786,3⟩, ⟨⟨(3,7),(1,7),none⟩,p1759,3⟩, ⟨⟨(3,7),(0,7),none⟩,p2008,3⟩, ⟨⟨(3,7),(3,6),none⟩,p1924,3⟩, ⟨⟨(3,7),(3,5),none⟩,p1949,3⟩, ⟨⟨(3,7),(3,4),none⟩,p2173,5⟩, ⟨⟨(3,7),(3,3),none⟩,p2169,5⟩, ⟨⟨(3,7),(3,2),none⟩,p2170,5⟩, ⟨⟨(3,7),(3,1),none⟩,p2172,5⟩, ⟨⟨(3,7),(3,0),none⟩,p2171,5⟩, ⟨⟨(6,6),(6,5),none⟩,p1820,3⟩, ⟨⟨(5,6),(5,5),none⟩,p936,1⟩, ⟨⟨(0,6),(0,5),none⟩,p2138,5⟩, ⟨⟨(7,4),(7,3),none⟩,p2142,5⟩, ⟨⟨(4,4),(4,3),none⟩,p2143,5⟩, ⟨⟨(6,6),(6,4),none⟩,p1823,3⟩, ⟨⟨(5,6),(5,4),none⟩,p939,1⟩, ⟨⟨(0,6),(0,4),none⟩,p2137,5⟩]
theorem c2217 (h_0 : Good 5 p2136) (h_1 : Good 5 p2135) (h_2 : Good 3 p1807) (h_3 : Good 5 p2132) (h_4 : Good 3 p1846) (h_5 : Good 3 p1786) (h_6 : Good 3 p1759) (h_7 : Good 3 p2008) (h_8 : Good 3 p1924) (h_9 : Good 3 p1949) (h_10 : Good 5 p2173) (h_11 : Good 5 p2169) (h_12 : Good 5 p2170) (h_13 : Good 5 p2172) (h_14 : Good 5 p2171) (h_15 : Good 3 p1820) (h_16 : Good 1 p936) (h_17 : Good 5 p2138) (h_18 : Good 5 p2142) (h_19 : Good 5 p2143) (h_20 : Good 3 p1823) (h_21 : Good 1 p939) (h_22 : Good 5 p2137) : Good 6 p2217 :=
  reply (sample := ⟨(7,7),(7,6),none⟩) 5 es2217 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.cons h_13 (.cons h_14 (.cons h_15 (.cons h_16 (.cons h_17 (.cons h_18 (.cons h_19 (.cons h_20 (.cons h_21 (.cons h_22 (.nil))))))))))))))))))))))))
private def es2218 : List Edge := [⟨⟨(4,5),(5,4),none⟩,p1829,3⟩, ⟨⟨(3,7),(3,4),none⟩,p2176,5⟩]
theorem c2218 (h_0 : Good 3 p1829) (h_1 : Good 5 p2176) : Good 6 p2218 :=
  reply (sample := ⟨(4,5),(5,4),none⟩) 5 es2218 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2219 : List Edge := [⟨⟨(5,5),(6,3),none⟩,p2152,5⟩]
theorem c2219 (h_0 : Good 5 p2152) : Good 6 p2219 :=
  reply (sample := ⟨(5,5),(6,3),none⟩) 5 es2219 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2220 : List Edge := [⟨⟨(5,5),(6,3),none⟩,p2153,5⟩]
theorem c2220 (h_0 : Good 5 p2153) : Good 6 p2220 :=
  reply (sample := ⟨(5,5),(6,3),none⟩) 5 es2220 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2221 : List Edge := [⟨⟨(1,4),(2,4),none⟩,p2156,5⟩, ⟨⟨(1,4),(0,4),none⟩,p1902,3⟩, ⟨⟨(1,4),(0,3),none⟩,p1900,3⟩]
theorem c2221 (h_0 : Good 5 p2156) (h_1 : Good 3 p1902) (h_2 : Good 3 p1900) : Good 6 p2221 :=
  reply (sample := ⟨(1,4),(2,4),none⟩) 5 es2221 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2222 : List Edge := [⟨⟨(3,4),(2,4),none⟩,p2158,5⟩, ⟨⟨(5,7),(3,5),none⟩,p2177,5⟩]
theorem c2222 (h_0 : Good 5 p2158) (h_1 : Good 5 p2177) : Good 6 p2222 :=
  reply (sample := ⟨(3,4),(2,4),none⟩) 5 es2222 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2223 : List Edge := [⟨⟨(5,4),(6,3),none⟩,p1912,3⟩, ⟨⟨(5,4),(4,3),none⟩,p1913,3⟩, ⟨⟨(6,7),(5,5),none⟩,p2146,5⟩]
theorem c2223 (h_0 : Good 3 p1912) (h_1 : Good 3 p1913) (h_2 : Good 5 p2146) : Good 6 p2223 :=
  reply (sample := ⟨(5,4),(6,3),none⟩) 5 es2223 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2224 : List Edge := [⟨⟨(2,5),(3,4),none⟩,p1919,3⟩, ⟨⟨(2,5),(1,4),none⟩,p2164,5⟩]
theorem c2224 (h_0 : Good 3 p1919) (h_1 : Good 5 p2164) : Good 6 p2224 :=
  reply (sample := ⟨(2,5),(3,4),none⟩) 5 es2224 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2225 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1002,1⟩, ⟨⟨(4,6),(4,5),none⟩,p2167,5⟩]
theorem c2225 (h_0 : Good 1 p1002) (h_1 : Good 5 p2167) : Good 6 p2225 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 5 es2225 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2226 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p1935,3⟩, ⟨⟨(4,5),(5,4),none⟩,p2174,5⟩]
theorem c2226 (h_0 : Good 3 p1935) (h_1 : Good 5 p2174) : Good 6 p2226 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 5 es2226 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2227 : List Edge := [⟨⟨(4,5),(5,4),none⟩,p2175,5⟩]
theorem c2227 (h_0 : Good 5 p2175) : Good 6 p2227 :=
  reply (sample := ⟨(4,5),(5,4),none⟩) 5 es2227 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2228 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p2154,5⟩, ⟨⟨(5,6),(5,5),none⟩,p1955,3⟩]
theorem c2228 (h_0 : Good 5 p2154) (h_1 : Good 3 p1955) : Good 6 p2228 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 5 es2228 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2229 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p1968,3⟩, ⟨⟨(5,5),(6,3),none⟩,p2186,5⟩]
theorem c2229 (h_0 : Good 3 p1968) (h_1 : Good 5 p2186) : Good 6 p2229 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 5 es2229 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2230 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p1961,3⟩, ⟨⟨(6,7),(5,5),none⟩,p2178,5⟩, ⟨⟨(4,6),(5,6),none⟩,p1982,3⟩, ⟨⟨(7,6),(7,5),none⟩,p1971,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1975,3⟩, ⟨⟨(0,5),(0,4),none⟩,p1973,3⟩, ⟨⟨(7,6),(7,4),none⟩,p1972,3⟩, ⟨⟨(6,6),(6,4),none⟩,p1976,3⟩]
theorem c2230 (h_0 : Good 3 p1961) (h_1 : Good 5 p2178) (h_2 : Good 3 p1982) (h_3 : Good 3 p1971) (h_4 : Good 3 p1975) (h_5 : Good 3 p1973) (h_6 : Good 3 p1972) (h_7 : Good 3 p1976) : Good 6 p2230 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 5 es2230 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.nil)))))))))
private def es2231 : List Edge := [⟨⟨(7,7),(7,6),none⟩,p1350,1⟩, ⟨⟨(7,7),(7,5),none⟩,p1349,1⟩, ⟨⟨(6,7),(7,5),none⟩,p1339,1⟩, ⟨⟨(6,7),(5,5),none⟩,p2183,5⟩, ⟨⟨(4,6),(4,5),none⟩,p1983,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1362,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1356,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1354,1⟩, ⟨⟨(7,4),(7,3),none⟩,p1364,1⟩, ⟨⟨(6,6),(6,4),none⟩,p1363,1⟩, ⟨⟨(5,6),(5,4),none⟩,p1358,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1353,1⟩]
theorem c2231 (h_0 : Good 1 p1350) (h_1 : Good 1 p1349) (h_2 : Good 1 p1339) (h_3 : Good 5 p2183) (h_4 : Good 3 p1983) (h_5 : Good 1 p1362) (h_6 : Good 1 p1356) (h_7 : Good 1 p1354) (h_8 : Good 1 p1364) (h_9 : Good 1 p1363) (h_10 : Good 1 p1358) (h_11 : Good 1 p1353) : Good 6 p2231 :=
  reply (sample := ⟨(7,7),(7,6),none⟩) 5 es2231 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.nil)))))))))))))
private def es2232 : List Edge := [⟨⟨(3,7),(4,6),none⟩,p1413,1⟩, ⟨⟨(5,7),(3,5),none⟩,p2190,5⟩]
theorem c2232 (h_0 : Good 1 p1413) (h_1 : Good 5 p2190) : Good 6 p2232 :=
  reply (sample := ⟨(3,7),(4,6),none⟩) 5 es2232 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2233 : List Edge := [⟨⟨(3,7),(4,6),none⟩,p1419,1⟩, ⟨⟨(5,7),(3,5),none⟩,p2189,5⟩]
theorem c2233 (h_0 : Good 1 p1419) (h_1 : Good 5 p2189) : Good 6 p2233 :=
  reply (sample := ⟨(3,7),(4,6),none⟩) 5 es2233 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2234 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1398,1⟩, ⟨⟨(4,6),(4,5),none⟩,p2195,5⟩]
theorem c2234 (h_0 : Good 1 p1398) (h_1 : Good 5 p2195) : Good 6 p2234 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 5 es2234 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2235 : List Edge := [⟨⟨(4,5),(5,5),none⟩,p2193,5⟩, ⟨⟨(4,5),(5,4),none⟩,p2194,5⟩]
theorem c2235 (h_0 : Good 5 p2193) (h_1 : Good 5 p2194) : Good 6 p2235 :=
  reply (sample := ⟨(4,5),(5,5),none⟩) 5 es2235 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2236 : List Edge := [⟨⟨(5,4),(6,4),none⟩,p2196,5⟩, ⟨⟨(5,4),(5,3),none⟩,p1431,1⟩]
theorem c2236 (h_0 : Good 5 p2196) (h_1 : Good 1 p1431) : Good 6 p2236 :=
  reply (sample := ⟨(5,4),(6,4),none⟩) 5 es2236 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2237 : List Edge := [⟨⟨(6,4),(7,4),none⟩,p2198,5⟩]
theorem c2237 (h_0 : Good 5 p2198) : Good 6 p2237 :=
  reply (sample := ⟨(6,4),(7,4),none⟩) 5 es2237 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2238 : List Edge := [⟨⟨(6,4),(7,4),none⟩,p2199,5⟩, ⟨⟨(6,4),(5,4),none⟩,p2022,3⟩, ⟨⟨(6,4),(6,3),none⟩,p2200,5⟩]
theorem c2238 (h_0 : Good 5 p2199) (h_1 : Good 3 p2022) (h_2 : Good 5 p2200) : Good 6 p2238 :=
  reply (sample := ⟨(6,4),(7,4),none⟩) 5 es2238 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
theorem c2239 (h : Good 6 p2209) : Good 7 p2239 :=
  pick (m := ⟨(1,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2240 (h : Good 6 p2207) : Good 7 p2240 :=
  pick (m := ⟨(5,0),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2241 (h : Good 6 p2206) : Good 7 p2241 :=
  pick (m := ⟨(3,5),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2242 (h : Good 6 p2225) : Good 7 p2242 :=
  pick (m := ⟨(2,7),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2243 (h : Good 6 p2208) : Good 7 p2243 :=
  pick (m := ⟨(2,5),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2244 (h : Good 6 p2210) : Good 7 p2244 :=
  pick (m := ⟨(0,0),(3,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2245 (h : Good 6 p2201) : Good 7 p2245 :=
  pick (m := ⟨(0,6),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2246 (h : Good 6 p2202) : Good 7 p2246 :=
  pick (m := ⟨(0,6),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2247 (h : Good 6 p2203) : Good 7 p2247 :=
  pick (m := ⟨(0,6),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2248 (h : Good 6 p2204) : Good 7 p2248 :=
  pick (m := ⟨(0,6),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2249 (h : Good 6 p2205) : Good 7 p2249 :=
  pick (m := ⟨(0,6),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
end ChessNc6Mate
