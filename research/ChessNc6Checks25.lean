import ChessNc6Positions

namespace ChessNc6Mate
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMateDag
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem c2250 (h : Good 6 p2211) : Good 7 p2250 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2251 (h : Good 6 p2212) : Good 7 p2251 :=
  pick (m := ⟨(4,3),(2,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2252 (h : Good 6 p2213) : Good 7 p2252 :=
  pick (m := ⟨(1,4),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2253 (h : Good 6 p2214) : Good 7 p2253 :=
  pick (m := ⟨(1,4),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2254 (h : Good 6 p2215) : Good 7 p2254 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2255 (h : Good 6 p2216) : Good 7 p2255 :=
  pick (m := ⟨(4,3),(2,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2256 (h : Good 6 p2217) : Good 7 p2256 :=
  pick (m := ⟨(4,3),(2,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2257 (h : Good 6 p2218) : Good 7 p2257 :=
  pick (m := ⟨(1,4),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2258 (h : Good 6 p2219) : Good 7 p2258 :=
  pick (m := ⟨(5,0),(7,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2259 (h : Good 6 p2220) : Good 7 p2259 :=
  pick (m := ⟨(5,0),(7,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2260 (h : Good 6 p2223) : Good 7 p2260 :=
  pick (m := ⟨(0,6),(5,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2261 (h : Good 6 p2224) : Good 7 p2261 :=
  pick (m := ⟨(2,3),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2262 (h : Good 6 p2224) : Good 7 p2262 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2263 (h : Good 6 p2222) : Good 7 p2263 :=
  pick (m := ⟨(0,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2264 (h : Good 6 p2221) : Good 7 p2264 :=
  pick (m := ⟨(0,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2265 (h : Good 6 p2226) : Good 7 p2265 :=
  pick (m := ⟨(1,6),(3,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2266 (h : Good 6 p2227) : Good 7 p2266 :=
  pick (m := ⟨(5,0),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2267 (h : Good 6 p2228) : Good 7 p2267 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2268 (h : Good 6 p2229) : Good 7 p2268 :=
  pick (m := ⟨(5,0),(7,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2269 (h : Good 6 p2230) : Good 7 p2269 :=
  pick (m := ⟨(7,2),(5,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2270 (h : Good 6 p2231) : Good 7 p2270 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2271 (h : Good 6 p2232) : Good 7 p2271 :=
  pick (m := ⟨(4,0),(2,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2272 (h : Good 6 p2233) : Good 7 p2272 :=
  pick (m := ⟨(0,0),(3,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2273 (h : Good 6 p2235) : Good 7 p2273 :=
  pick (m := ⟨(5,0),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2274 (h : Good 6 p2234) : Good 7 p2274 :=
  pick (m := ⟨(2,5),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2275 (h : Good 6 p2236) : Good 7 p2275 :=
  pick (m := ⟨(5,0),(7,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2276 (h : Good 6 p2237) : Good 7 p2276 :=
  pick (m := ⟨(3,1),(5,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2277 (h : Good 6 p2238) : Good 7 p2277 :=
  pick (m := ⟨(3,1),(5,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
private def es2278 : List Edge := [⟨⟨(3,6),(4,6),none⟩,p2119,5⟩, ⟨⟨(3,6),(4,5),none⟩,p2239,7⟩]
theorem c2278 (h_0 : Good 5 p2119) (h_1 : Good 7 p2239) : Good 8 p2278 :=
  reply (sample := ⟨(3,6),(4,6),none⟩) 7 es2278 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2279 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p1737,3⟩, ⟨⟨(6,7),(5,5),none⟩,p2111,5⟩, ⟨⟨(4,6),(3,6),none⟩,p2115,5⟩, ⟨⟨(4,6),(4,5),none⟩,p2240,7⟩, ⟨⟨(7,6),(7,5),none⟩,p1742,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1740,3⟩, ⟨⟨(5,6),(5,5),none⟩,p2118,5⟩, ⟨⟨(7,6),(7,4),none⟩,p1743,3⟩, ⟨⟨(6,6),(6,4),none⟩,p1741,3⟩, ⟨⟨(5,6),(5,4),none⟩,p1739,3⟩]
theorem c2279 (h_0 : Good 3 p1737) (h_1 : Good 5 p2111) (h_2 : Good 5 p2115) (h_3 : Good 7 p2240) (h_4 : Good 3 p1742) (h_5 : Good 3 p1740) (h_6 : Good 5 p2118) (h_7 : Good 3 p1743) (h_8 : Good 3 p1741) (h_9 : Good 3 p1739) : Good 8 p2279 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 7 es2279 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.nil)))))))))))
private def es2280 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p2241,7⟩]
theorem c2280 (h_0 : Good 7 p2241) : Good 8 p2280 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 7 es2280 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2281 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p2242,7⟩, ⟨⟨(4,5),(3,4),none⟩,p788,1⟩]
theorem c2281 (h_0 : Good 7 p2242) (h_1 : Good 1 p788) : Good 8 p2281 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 7 es2281 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2282 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p2125,5⟩, ⟨⟨(5,6),(5,5),none⟩,p2243,7⟩]
theorem c2282 (h_0 : Good 5 p2125) (h_1 : Good 7 p2243) : Good 8 p2282 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 7 es2282 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2283 : List Edge := [⟨⟨(4,6),(4,5),none⟩,p2252,7⟩, ⟨⟨(3,7),(3,6),none⟩,p1159,1⟩]
theorem c2283 (h_0 : Good 7 p2252) (h_1 : Good 1 p1159) : Good 8 p2283 :=
  reply (sample := ⟨(4,6),(4,5),none⟩) 7 es2283 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2284 : List Edge := [⟨⟨(4,6),(4,5),none⟩,p2253,7⟩, ⟨⟨(3,7),(3,6),none⟩,p1160,1⟩]
theorem c2284 (h_0 : Good 7 p2253) (h_1 : Good 1 p1160) : Good 8 p2284 :=
  reply (sample := ⟨(4,6),(4,5),none⟩) 7 es2284 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2285 : List Edge := [⟨⟨(7,7),(7,6),none⟩,p1814,3⟩, ⟨⟨(6,7),(5,5),none⟩,p1803,3⟩, ⟨⟨(3,7),(4,7),none⟩,p1019,1⟩, ⟨⟨(3,7),(2,7),none⟩,p805,1⟩, ⟨⟨(3,7),(1,7),none⟩,p732,1⟩, ⟨⟨(3,7),(0,7),none⟩,p1425,1⟩, ⟨⟨(3,7),(3,6),none⟩,p1227,1⟩, ⟨⟨(3,7),(3,5),none⟩,p1268,1⟩, ⟨⟨(3,7),(3,4),none⟩,p1261,1⟩, ⟨⟨(3,7),(3,3),none⟩,p1262,1⟩, ⟨⟨(3,7),(3,2),none⟩,p1263,1⟩, ⟨⟨(3,7),(3,1),none⟩,p1264,1⟩, ⟨⟨(3,7),(3,0),none⟩,p1942,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1821,3⟩, ⟨⟨(5,6),(5,5),none⟩,p2255,7⟩, ⟨⟨(0,6),(0,5),none⟩,p1818,3⟩, ⟨⟨(7,5),(7,4),none⟩,p1824,3⟩, ⟨⟨(6,6),(6,4),none⟩,p1822,3⟩, ⟨⟨(5,6),(5,4),none⟩,p2139,5⟩, ⟨⟨(0,6),(0,4),none⟩,p1817,3⟩]
theorem c2285 (h_0 : Good 3 p1814) (h_1 : Good 3 p1803) (h_2 : Good 1 p1019) (h_3 : Good 1 p805) (h_4 : Good 1 p732) (h_5 : Good 1 p1425) (h_6 : Good 1 p1227) (h_7 : Good 1 p1268) (h_8 : Good 1 p1261) (h_9 : Good 1 p1262) (h_10 : Good 1 p1263) (h_11 : Good 1 p1264) (h_12 : Good 3 p1942) (h_13 : Good 3 p1821) (h_14 : Good 7 p2255) (h_15 : Good 3 p1818) (h_16 : Good 3 p1824) (h_17 : Good 3 p1822) (h_18 : Good 5 p2139) (h_19 : Good 3 p1817) : Good 8 p2285 :=
  reply (sample := ⟨(7,7),(7,6),none⟩) 7 es2285 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.cons h_13 (.cons h_14 (.cons h_15 (.cons h_16 (.cons h_17 (.cons h_18 (.cons h_19 (.nil)))))))))))))))))))))
private def es2286 : List Edge := [⟨⟨(4,6),(4,5),none⟩,p2257,7⟩, ⟨⟨(3,7),(3,6),none⟩,p1280,1⟩]
theorem c2286 (h_0 : Good 7 p2257) (h_1 : Good 1 p1280) : Good 8 p2286 :=
  reply (sample := ⟨(4,6),(4,5),none⟩) 7 es2286 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2287 : List Edge := [⟨⟨(4,5),(5,4),none⟩,p2145,5⟩, ⟨⟨(3,7),(3,4),none⟩,p2265,7⟩]
theorem c2287 (h_0 : Good 5 p2145) (h_1 : Good 7 p2265) : Good 8 p2287 :=
  reply (sample := ⟨(4,5),(5,4),none⟩) 7 es2287 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2288 : List Edge := [⟨⟨(3,6),(4,7),none⟩,p1837,3⟩, ⟨⟨(3,6),(3,7),none⟩,p2128,5⟩, ⟨⟨(3,6),(4,5),none⟩,p2259,7⟩]
theorem c2288 (h_0 : Good 3 p1837) (h_1 : Good 5 p2128) (h_2 : Good 7 p2259) : Good 8 p2288 :=
  reply (sample := ⟨(3,6),(4,7),none⟩) 7 es2288 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2289 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1835,3⟩, ⟨⟨(4,6),(3,7),none⟩,p2244,7⟩, ⟨⟨(4,6),(4,5),none⟩,p2258,7⟩]
theorem c2289 (h_0 : Good 3 p1835) (h_1 : Good 7 p2244) (h_2 : Good 7 p2258) : Good 8 p2289 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 7 es2289 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2290 : List Edge := [⟨⟨(2,6),(3,7),none⟩,p2247,7⟩, ⟨⟨(2,6),(2,7),none⟩,p2123,5⟩, ⟨⟨(2,6),(2,5),none⟩,p2262,7⟩]
theorem c2290 (h_0 : Good 7 p2247) (h_1 : Good 5 p2123) (h_2 : Good 7 p2262) : Good 8 p2290 :=
  reply (sample := ⟨(2,6),(3,7),none⟩) 7 es2290 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2291 : List Edge := [⟨⟨(3,6),(4,7),none⟩,p1840,3⟩, ⟨⟨(3,6),(3,7),none⟩,p2247,7⟩, ⟨⟨(3,6),(2,7),none⟩,p2123,5⟩, ⟨⟨(3,6),(4,5),none⟩,p2161,5⟩, ⟨⟨(3,6),(2,5),none⟩,p2262,7⟩]
theorem c2291 (h_0 : Good 3 p1840) (h_1 : Good 7 p2247) (h_2 : Good 5 p2123) (h_3 : Good 5 p2161) (h_4 : Good 7 p2262) : Good 8 p2291 :=
  reply (sample := ⟨(3,6),(4,7),none⟩) 7 es2291 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.nil))))))
private def es2292 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1843,3⟩, ⟨⟨(4,6),(3,7),none⟩,p2249,7⟩, ⟨⟨(4,6),(4,5),none⟩,p1212,1⟩]
theorem c2292 (h_0 : Good 3 p1843) (h_1 : Good 7 p2249) (h_2 : Good 1 p1212) : Good 8 p2292 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 7 es2292 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2293 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1838,3⟩, ⟨⟨(4,6),(3,7),none⟩,p2245,7⟩, ⟨⟨(4,6),(4,5),none⟩,p2159,5⟩]
theorem c2293 (h_0 : Good 3 p1838) (h_1 : Good 7 p2245) (h_2 : Good 5 p2159) : Good 8 p2293 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 7 es2293 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2294 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1840,3⟩, ⟨⟨(4,6),(3,7),none⟩,p2247,7⟩, ⟨⟨(4,6),(4,5),none⟩,p2161,5⟩]
theorem c2294 (h_0 : Good 3 p1840) (h_1 : Good 7 p2247) (h_2 : Good 5 p2161) : Good 8 p2294 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 7 es2294 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2295 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1842,3⟩, ⟨⟨(4,6),(3,7),none⟩,p2248,7⟩, ⟨⟨(4,6),(4,5),none⟩,p2162,5⟩]
theorem c2295 (h_0 : Good 3 p1842) (h_1 : Good 7 p2248) (h_2 : Good 5 p2162) : Good 8 p2295 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 7 es2295 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2296 : List Edge := [⟨⟨(4,5),(5,4),none⟩,p2260,7⟩]
theorem c2296 (h_0 : Good 7 p2260) : Good 8 p2296 :=
  reply (sample := ⟨(4,5),(5,4),none⟩) 7 es2296 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2297 : List Edge := [⟨⟨(2,5),(3,5),none⟩,p2160,5⟩, ⟨⟨(2,5),(3,4),none⟩,p2263,7⟩, ⟨⟨(2,5),(1,4),none⟩,p2264,7⟩]
theorem c2297 (h_0 : Good 5 p2160) (h_1 : Good 7 p2263) (h_2 : Good 7 p2264) : Good 8 p2297 :=
  reply (sample := ⟨(2,5),(3,5),none⟩) 7 es2297 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2298 : List Edge := [⟨⟨(3,5),(2,5),none⟩,p2261,7⟩]
theorem c2298 (h_0 : Good 7 p2261) : Good 8 p2298 :=
  reply (sample := ⟨(3,5),(2,5),none⟩) 7 es2298 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2299 : List Edge := [⟨⟨(3,5),(4,5),none⟩,p2161,5⟩, ⟨⟨(3,5),(2,5),none⟩,p2262,7⟩, ⟨⟨(3,5),(3,4),none⟩,p2165,5⟩]
theorem c2299 (h_0 : Good 5 p2161) (h_1 : Good 7 p2262) (h_2 : Good 5 p2165) : Good 8 p2299 :=
  reply (sample := ⟨(3,5),(4,5),none⟩) 7 es2299 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2300 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1844,3⟩, ⟨⟨(4,6),(3,7),none⟩,p2250,7⟩, ⟨⟨(4,6),(4,5),none⟩,p2266,7⟩]
theorem c2300 (h_0 : Good 3 p1844) (h_1 : Good 7 p2250) (h_2 : Good 7 p2266) : Good 8 p2300 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 7 es2300 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2301 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p1965,3⟩, ⟨⟨(6,7),(5,5),none⟩,p2181,5⟩, ⟨⟨(7,6),(7,5),none⟩,p1979,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1977,3⟩, ⟨⟨(5,6),(5,5),none⟩,p1974,3⟩, ⟨⟨(0,5),(0,4),none⟩,p1981,3⟩, ⟨⟨(7,6),(7,4),none⟩,p1980,3⟩, ⟨⟨(6,6),(6,4),none⟩,p1978,3⟩, ⟨⟨(5,6),(5,4),none⟩,p2269,7⟩]
theorem c2301 (h_0 : Good 3 p1965) (h_1 : Good 5 p2181) (h_2 : Good 3 p1979) (h_3 : Good 3 p1977) (h_4 : Good 3 p1974) (h_5 : Good 3 p1981) (h_6 : Good 3 p1980) (h_7 : Good 3 p1978) (h_8 : Good 7 p2269) : Good 8 p2301 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 7 es2301 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.nil))))))))))
private def es2302 : List Edge := [⟨⟨(6,7),(4,6),none⟩,p1381,1⟩, ⟨⟨(6,7),(5,5),none⟩,p2271,7⟩, ⟨⟨(5,7),(4,6),none⟩,p1382,1⟩, ⟨⟨(5,6),(5,5),none⟩,p2272,7⟩]
theorem c2302 (h_0 : Good 1 p1381) (h_1 : Good 7 p2271) (h_2 : Good 1 p1382) (h_3 : Good 7 p2272) : Good 8 p2302 :=
  reply (sample := ⟨(6,7),(4,6),none⟩) 7 es2302 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.nil)))))
private def es2303 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p2017,3⟩, ⟨⟨(0,7),(4,7),none⟩,p1012,1⟩, ⟨⟨(0,7),(3,7),none⟩,p2131,5⟩, ⟨⟨(0,7),(2,7),none⟩,p2125,5⟩, ⟨⟨(0,7),(1,7),none⟩,p1756,3⟩, ⟨⟨(0,7),(0,6),none⟩,p2154,5⟩, ⟨⟨(4,6),(3,7),none⟩,p2271,7⟩, ⟨⟨(7,6),(7,5),none⟩,p1989,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1411,1⟩, ⟨⟨(0,5),(0,4),none⟩,p1991,3⟩, ⟨⟨(7,6),(7,4),none⟩,p1990,3⟩]
theorem c2303 (h_0 : Good 3 p2017) (h_1 : Good 1 p1012) (h_2 : Good 5 p2131) (h_3 : Good 5 p2125) (h_4 : Good 3 p1756) (h_5 : Good 5 p2154) (h_6 : Good 7 p2271) (h_7 : Good 3 p1989) (h_8 : Good 1 p1411) (h_9 : Good 3 p1991) (h_10 : Good 3 p1990) : Good 8 p2303 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 7 es2303 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.nil))))))))))))
private def es2304 : List Edge := [⟨⟨(5,4),(6,4),none⟩,p2276,7⟩, ⟨⟨(5,4),(5,3),none⟩,p2021,3⟩]
theorem c2304 (h_0 : Good 7 p2276) (h_1 : Good 3 p2021) : Good 8 p2304 :=
  reply (sample := ⟨(5,4),(6,4),none⟩) 7 es2304 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
theorem c2305 (h : Good 8 p2278) : Good 9 p2305 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2306 (h : Good 8 p2279) : Good 9 p2306 :=
  pick (m := ⟨(3,1),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2307 (h : Good 8 p2280) : Good 9 p2307 :=
  pick (m := ⟨(2,5),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2308 (h : Good 8 p2282) : Good 9 p2308 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2309 (h : Good 8 p2283) : Good 9 p2309 :=
  pick (m := ⟨(2,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2310 (h : Good 8 p2284) : Good 9 p2310 :=
  pick (m := ⟨(2,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2311 (h : Good 8 p2286) : Good 9 p2311 :=
  pick (m := ⟨(2,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2312 (h : Good 8 p2285) : Good 9 p2312 :=
  pick (m := ⟨(6,0),(5,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2313 (h : Good 8 p2287) : Good 9 p2313 :=
  pick (m := ⟨(1,4),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2314 (h : Good 8 p2296) : Good 9 p2314 :=
  pick (m := ⟨(5,0),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2315 (h : Good 8 p2297) : Good 9 p2315 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2316 (h : Good 8 p2298) : Good 9 p2316 :=
  pick (m := ⟨(3,1),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2317 (h : Good 8 p2299) : Good 9 p2317 :=
  pick (m := ⟨(3,1),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2318 (h : Good 8 p2288) : Good 9 p2318 :=
  pick (m := ⟨(0,7),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2319 (h : Good 8 p2289) : Good 9 p2319 :=
  pick (m := ⟨(0,7),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2320 (h : Good 8 p2295) : Good 9 p2320 :=
  pick (m := ⟨(0,7),(0,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2321 (h : Good 8 p2301) : Good 9 p2321 :=
  pick (m := ⟨(5,0),(7,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2322 (h : Good 8 p2290) : Good 9 p2322 :=
  pick (m := ⟨(0,7),(0,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2323 (h : Good 8 p2291) : Good 9 p2323 :=
  pick (m := ⟨(0,7),(0,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2324 (h : Good 8 p2292) : Good 9 p2324 :=
  pick (m := ⟨(0,7),(0,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2325 (h : Good 8 p2293) : Good 9 p2325 :=
  pick (m := ⟨(0,7),(0,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2326 (h : Good 8 p2300) : Good 9 p2326 :=
  pick (m := ⟨(0,7),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2327 (h : Good 8 p2294) : Good 9 p2327 :=
  pick (m := ⟨(0,7),(0,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2328 (h : Good 8 p2281) : Good 9 p2328 :=
  pick (m := ⟨(0,7),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2329 (h : Good 8 p2302) : Good 9 p2329 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2330 (h : Good 8 p2303) : Good 9 p2330 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2331 (h : Good 8 p2304) : Good 9 p2331 :=
  pick (m := ⟨(5,0),(7,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
private def es2332 : List Edge := [⟨⟨(3,7),(4,6),none⟩,p2306,9⟩, ⟨⟨(3,7),(3,6),none⟩,p2305,9⟩]
theorem c2332 (h_0 : Good 9 p2306) (h_1 : Good 9 p2305) : Good 10 p2332 :=
  reply (sample := ⟨(3,7),(4,6),none⟩) 9 es2332 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2333 : List Edge := [⟨⟨(4,6),(4,5),none⟩,p2313,9⟩, ⟨⟨(3,7),(3,6),none⟩,p1282,1⟩]
theorem c2333 (h_0 : Good 9 p2313) (h_1 : Good 1 p1282) : Good 10 p2333 :=
  reply (sample := ⟨(4,6),(4,5),none⟩) 9 es2333 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2334 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1839,3⟩, ⟨⟨(4,6),(3,7),none⟩,p2246,7⟩, ⟨⟨(4,6),(4,5),none⟩,p2314,9⟩]
theorem c2334 (h_0 : Good 3 p1839) (h_1 : Good 7 p2246) (h_2 : Good 9 p2314) : Good 10 p2334 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 9 es2334 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2335 : List Edge := [⟨⟨(4,5),(5,5),none⟩,p2163,5⟩, ⟨⟨(4,5),(3,5),none⟩,p2316,9⟩, ⟨⟨(4,5),(5,4),none⟩,p2166,5⟩]
theorem c2335 (h_0 : Good 5 p2163) (h_1 : Good 9 p2316) (h_2 : Good 5 p2166) : Good 10 p2335 :=
  reply (sample := ⟨(4,5),(5,5),none⟩) 9 es2335 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2336 : List Edge := [⟨⟨(3,7),(4,6),none⟩,p2327,9⟩, ⟨⟨(3,7),(3,6),none⟩,p2323,9⟩, ⟨⟨(3,7),(2,6),none⟩,p2322,9⟩]
theorem c2336 (h_0 : Good 9 p2327) (h_1 : Good 9 p2323) (h_2 : Good 9 p2322) : Good 10 p2336 :=
  reply (sample := ⟨(3,7),(4,6),none⟩) 9 es2336 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2337 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p2188,5⟩, ⟨⟨(4,6),(3,6),none⟩,p2318,9⟩, ⟨⟨(4,6),(4,5),none⟩,p2268,7⟩, ⟨⟨(7,6),(7,5),none⟩,p2319,9⟩, ⟨⟨(6,6),(6,5),none⟩,p2182,5⟩, ⟨⟨(0,6),(0,5),none⟩,p2180,5⟩, ⟨⟨(7,6),(7,4),none⟩,p2184,5⟩, ⟨⟨(0,6),(0,4),none⟩,p2179,5⟩]
theorem c2337 (h_0 : Good 5 p2188) (h_1 : Good 9 p2318) (h_2 : Good 7 p2268) (h_3 : Good 9 p2319) (h_4 : Good 5 p2182) (h_5 : Good 5 p2180) (h_6 : Good 5 p2184) (h_7 : Good 5 p2179) : Good 10 p2337 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 9 es2337 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.nil)))))))))
private def es2338 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p2191,5⟩, ⟨⟨(6,7),(5,5),none⟩,p2330,9⟩, ⟨⟨(0,7),(4,7),none⟩,p1016,1⟩, ⟨⟨(0,7),(3,7),none⟩,p2254,7⟩, ⟨⟨(0,7),(2,7),none⟩,p2308,9⟩, ⟨⟨(0,7),(1,7),none⟩,p1758,3⟩, ⟨⟨(0,7),(0,6),none⟩,p2267,7⟩, ⟨⟨(4,6),(3,7),none⟩,p2329,9⟩, ⟨⟨(7,6),(7,5),none⟩,p1999,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1997,3⟩, ⟨⟨(5,6),(5,5),none⟩,p1995,3⟩, ⟨⟨(0,5),(0,4),none⟩,p2001,3⟩, ⟨⟨(7,6),(7,4),none⟩,p2000,3⟩, ⟨⟨(6,6),(6,4),none⟩,p1998,3⟩, ⟨⟨(5,6),(5,4),none⟩,p1996,3⟩]
theorem c2338 (h_0 : Good 5 p2191) (h_1 : Good 9 p2330) (h_2 : Good 1 p1016) (h_3 : Good 7 p2254) (h_4 : Good 9 p2308) (h_5 : Good 3 p1758) (h_6 : Good 7 p2267) (h_7 : Good 9 p2329) (h_8 : Good 3 p1999) (h_9 : Good 3 p1997) (h_10 : Good 3 p1995) (h_11 : Good 3 p2001) (h_12 : Good 3 p2000) (h_13 : Good 3 p1998) (h_14 : Good 3 p1996) : Good 10 p2338 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 9 es2338 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.cons h_13 (.cons h_14 (.nil))))))))))))))))
private def es2339 : List Edge := [⟨⟨(5,5),(6,4),none⟩,p2277,7⟩, ⟨⟨(5,5),(5,4),none⟩,p2331,9⟩]
theorem c2339 (h_0 : Good 7 p2277) (h_1 : Good 9 p2331) : Good 10 p2339 :=
  reply (sample := ⟨(5,5),(6,4),none⟩) 9 es2339 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
end ChessNc6Mate
