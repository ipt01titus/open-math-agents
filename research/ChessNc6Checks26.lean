import ChessNc6Positions

namespace ChessNc6Mate
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMateDag
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem c2340 (h : Good 10 p2332) : Good 11 p2340 :=
  pick (m := ⟨(0,6),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2341 (h : Good 10 p2333) : Good 11 p2341 :=
  pick (m := ⟨(2,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2342 (h : Good 10 p2335) : Good 11 p2342 :=
  pick (m := ⟨(5,0),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2343 (h : Good 10 p2337) : Good 11 p2343 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2344 (h : Good 10 p2334) : Good 11 p2344 :=
  pick (m := ⟨(0,7),(0,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2345 (h : Good 10 p2336) : Good 11 p2345 :=
  pick (m := ⟨(2,5),(0,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2346 (h : Good 10 p2338) : Good 11 p2346 :=
  pick (m := ⟨(5,0),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2347 (h : Good 10 p2339) : Good 11 p2347 :=
  pick (m := ⟨(2,5),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
private def es2348 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p2251,7⟩, ⟨⟨(6,7),(5,5),none⟩,p2133,5⟩, ⟨⟨(3,7),(4,7),none⟩,p1020,1⟩, ⟨⟨(3,7),(2,7),none⟩,p806,1⟩, ⟨⟨(3,7),(1,7),none⟩,p733,1⟩, ⟨⟨(3,7),(0,7),none⟩,p1426,1⟩, ⟨⟨(3,7),(3,6),none⟩,p1228,1⟩, ⟨⟨(3,7),(3,5),none⟩,p1273,1⟩, ⟨⟨(3,7),(3,4),none⟩,p1269,1⟩, ⟨⟨(3,7),(3,3),none⟩,p1270,1⟩, ⟨⟨(3,7),(3,2),none⟩,p1271,1⟩, ⟨⟨(3,7),(3,1),none⟩,p1272,1⟩, ⟨⟨(3,7),(3,0),none⟩,p1950,3⟩, ⟨⟨(7,6),(7,5),none⟩,p2312,9⟩, ⟨⟨(6,6),(6,5),none⟩,p2141,5⟩, ⟨⟨(5,6),(5,5),none⟩,p2311,9⟩, ⟨⟨(0,6),(0,5),none⟩,p2310,9⟩, ⟨⟨(7,6),(7,4),none⟩,p2256,7⟩, ⟨⟨(6,6),(6,4),none⟩,p2341,11⟩, ⟨⟨(5,6),(5,4),none⟩,p2140,5⟩, ⟨⟨(0,6),(0,4),none⟩,p2309,9⟩]
theorem c2348 (h_0 : Good 7 p2251) (h_1 : Good 5 p2133) (h_2 : Good 1 p1020) (h_3 : Good 1 p806) (h_4 : Good 1 p733) (h_5 : Good 1 p1426) (h_6 : Good 1 p1228) (h_7 : Good 1 p1273) (h_8 : Good 1 p1269) (h_9 : Good 1 p1270) (h_10 : Good 1 p1271) (h_11 : Good 1 p1272) (h_12 : Good 3 p1950) (h_13 : Good 9 p2312) (h_14 : Good 5 p2141) (h_15 : Good 9 p2311) (h_16 : Good 9 p2310) (h_17 : Good 7 p2256) (h_18 : Good 11 p2341) (h_19 : Good 5 p2140) (h_20 : Good 9 p2309) : Good 12 p2348 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 11 es2348 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.cons h_13 (.cons h_14 (.cons h_15 (.cons h_16 (.cons h_17 (.cons h_18 (.cons h_19 (.cons h_20 (.nil))))))))))))))))))))))
private def es2349 : List Edge := [⟨⟨(2,6),(3,7),none⟩,p2340,11⟩, ⟨⟨(2,6),(2,7),none⟩,p2124,5⟩, ⟨⟨(2,6),(3,5),none⟩,p2317,9⟩, ⟨⟨(2,6),(2,5),none⟩,p2315,9⟩]
theorem c2349 (h_0 : Good 11 p2340) (h_1 : Good 5 p2124) (h_2 : Good 9 p2317) (h_3 : Good 9 p2315) : Good 12 p2349 :=
  reply (sample := ⟨(2,6),(3,7),none⟩) 11 es2349 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.nil)))))
private def es2350 : List Edge := [⟨⟨(3,6),(4,7),none⟩,p1841,3⟩, ⟨⟨(3,6),(3,7),none⟩,p2340,11⟩, ⟨⟨(3,6),(2,7),none⟩,p2124,5⟩, ⟨⟨(3,6),(4,5),none⟩,p2342,11⟩, ⟨⟨(3,6),(3,5),none⟩,p2317,9⟩, ⟨⟨(3,6),(2,5),none⟩,p2315,9⟩]
theorem c2350 (h_0 : Good 3 p1841) (h_1 : Good 11 p2340) (h_2 : Good 5 p2124) (h_3 : Good 11 p2342) (h_4 : Good 9 p2317) (h_5 : Good 9 p2315) : Good 12 p2350 :=
  reply (sample := ⟨(3,6),(4,7),none⟩) 11 es2350 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.nil)))))))
private def es2351 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p2185,5⟩, ⟨⟨(6,7),(5,5),none⟩,p2343,11⟩, ⟨⟨(4,6),(3,6),none⟩,p2323,9⟩, ⟨⟨(4,6),(4,5),none⟩,p2328,9⟩, ⟨⟨(7,6),(7,5),none⟩,p2344,11⟩, ⟨⟨(6,6),(6,5),none⟩,p2325,9⟩, ⟨⟨(5,6),(5,5),none⟩,p2187,5⟩, ⟨⟨(0,6),(0,5),none⟩,p2321,9⟩, ⟨⟨(7,6),(7,4),none⟩,p2270,7⟩, ⟨⟨(6,6),(6,4),none⟩,p2326,9⟩, ⟨⟨(5,6),(5,4),none⟩,p2324,9⟩, ⟨⟨(0,6),(0,4),none⟩,p2320,9⟩]
theorem c2351 (h_0 : Good 5 p2185) (h_1 : Good 11 p2343) (h_2 : Good 9 p2323) (h_3 : Good 9 p2328) (h_4 : Good 11 p2344) (h_5 : Good 9 p2325) (h_6 : Good 5 p2187) (h_7 : Good 9 p2321) (h_8 : Good 7 p2270) (h_9 : Good 9 p2326) (h_10 : Good 9 p2324) (h_11 : Good 9 p2320) : Good 12 p2351 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 11 es2351 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.nil)))))))))))))
theorem c2352 (h : Good 12 p2348) : Good 13 p2352 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2353 (h : Good 12 p2349) : Good 13 p2353 :=
  pick (m := ⟨(0,7),(0,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2354 (h : Good 12 p2350) : Good 13 p2354 :=
  pick (m := ⟨(0,7),(0,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2355 (h : Good 12 p2351) : Good 13 p2355 :=
  pick (m := ⟨(3,1),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
private def es2356 : List Edge := [⟨⟨(3,7),(4,6),none⟩,p2355,13⟩, ⟨⟨(3,7),(3,6),none⟩,p2354,13⟩, ⟨⟨(3,7),(2,6),none⟩,p2353,13⟩]
theorem c2356 (h_0 : Good 13 p2355) (h_1 : Good 13 p2354) (h_2 : Good 13 p2353) : Good 14 p2356 :=
  reply (sample := ⟨(3,7),(4,6),none⟩) 13 es2356 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2357 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p1993,3⟩, ⟨⟨(6,7),(5,5),none⟩,p2192,5⟩, ⟨⟨(0,7),(4,7),none⟩,p1021,1⟩, ⟨⟨(0,7),(3,7),none⟩,p2352,13⟩, ⟨⟨(0,7),(2,7),none⟩,p2126,5⟩, ⟨⟨(0,7),(1,7),none⟩,p2307,9⟩, ⟨⟨(4,6),(3,7),none⟩,p2345,11⟩, ⟨⟨(7,6),(7,5),none⟩,p2007,3⟩, ⟨⟨(6,6),(6,5),none⟩,p2005,3⟩, ⟨⟨(5,6),(5,5),none⟩,p2274,7⟩, ⟨⟨(0,6),(0,5),none⟩,p2346,11⟩, ⟨⟨(7,6),(7,4),none⟩,p2009,3⟩, ⟨⟨(6,6),(6,4),none⟩,p2006,3⟩, ⟨⟨(5,6),(5,4),none⟩,p2004,3⟩, ⟨⟨(0,6),(0,4),none⟩,p2002,3⟩]
theorem c2357 (h_0 : Good 3 p1993) (h_1 : Good 5 p2192) (h_2 : Good 1 p1021) (h_3 : Good 13 p2352) (h_4 : Good 5 p2126) (h_5 : Good 9 p2307) (h_6 : Good 11 p2345) (h_7 : Good 3 p2007) (h_8 : Good 3 p2005) (h_9 : Good 7 p2274) (h_10 : Good 11 p2346) (h_11 : Good 3 p2009) (h_12 : Good 3 p2006) (h_13 : Good 3 p2004) (h_14 : Good 3 p2002) : Good 14 p2357 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 13 es2357 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.cons h_13 (.cons h_14 (.nil))))))))))))))))
theorem c2358 (h : Good 14 p2356) : Good 15 p2358 :=
  pick (m := ⟨(2,5),(0,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2359 (h : Good 14 p2357) : Good 15 p2359 :=
  pick (m := ⟨(3,1),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
private def es2360 : List Edge := [⟨⟨(4,7),(3,7),none⟩,p2358,15⟩, ⟨⟨(4,7),(4,6),none⟩,p2359,15⟩]
theorem c2360 (h_0 : Good 15 p2358) (h_1 : Good 15 p2359) : Good 16 p2360 :=
  reply (sample := ⟨(4,7),(3,7),none⟩) 15 es2360 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2361 : List Edge := [⟨⟨(5,5),(4,6),none⟩,p2359,15⟩, ⟨⟨(5,5),(6,4),none⟩,p2197,5⟩, ⟨⟨(5,5),(5,4),none⟩,p2275,7⟩, ⟨⟨(5,7),(3,5),none⟩,p2347,11⟩]
theorem c2361 (h_0 : Good 15 p2359) (h_1 : Good 5 p2197) (h_2 : Good 7 p2275) (h_3 : Good 11 p2347) : Good 16 p2361 :=
  reply (sample := ⟨(5,5),(4,6),none⟩) 15 es2361 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.nil)))))
theorem c2362 (h : Good 16 p2360) : Good 17 p2362 :=
  pick (m := ⟨(2,6),(2,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2363 (h : Good 16 p2361) : Good 17 p2363 :=
  pick (m := ⟨(2,6),(2,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
private def es2364 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p2362,17⟩, ⟨⟨(4,6),(5,5),none⟩,p2363,17⟩, ⟨⟨(4,6),(4,5),none⟩,p2273,7⟩]
theorem c2364 (h_0 : Good 17 p2362) (h_1 : Good 17 p2363) (h_2 : Good 7 p2273) : Good 18 p2364 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 17 es2364 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
theorem c2365 (h : Good 18 p2364) : Good 19 p2365 :=
  pick (m := ⟨(1,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
end ChessNc6Mate
