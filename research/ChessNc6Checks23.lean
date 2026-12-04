import ChessNc6Positions

namespace ChessNc6Mate
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMateDag
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def es2070 : List Edge := [⟨⟨(2,4),(3,3),none⟩,p1898,3⟩, ⟨⟨(2,4),(2,3),none⟩,p1897,3⟩]
theorem c2070 (h_0 : Good 3 p1898) (h_1 : Good 3 p1897) : Good 4 p2070 :=
  reply (sample := ⟨(2,4),(3,3),none⟩) 3 es2070 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2071 : List Edge := [⟨⟨(4,5),(5,4),none⟩,p1903,3⟩]
theorem c2071 (h_0 : Good 3 p1903) : Good 4 p2071 :=
  reply (sample := ⟨(4,5),(5,4),none⟩) 3 es2071 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2072 : List Edge := [⟨⟨(3,4),(4,3),none⟩,p1183,1⟩, ⟨⟨(5,7),(3,5),none⟩,p1960,3⟩]
theorem c2072 (h_0 : Good 1 p1183) (h_1 : Good 3 p1960) : Good 4 p2072 :=
  reply (sample := ⟨(3,4),(4,3),none⟩) 3 es2072 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2073 : List Edge := [⟨⟨(4,6),(5,5),none⟩,p1904,3⟩]
theorem c2073 (h_0 : Good 3 p1904) : Good 4 p2073 :=
  reply (sample := ⟨(4,6),(5,5),none⟩) 3 es2073 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2074 : List Edge := [⟨⟨(5,4),(6,4),none⟩,p1914,3⟩, ⟨⟨(5,4),(6,3),none⟩,p1915,3⟩, ⟨⟨(6,7),(5,5),none⟩,p1855,3⟩]
theorem c2074 (h_0 : Good 3 p1914) (h_1 : Good 3 p1915) (h_2 : Good 3 p1855) : Good 4 p2074 :=
  reply (sample := ⟨(5,4),(6,4),none⟩) 3 es2074 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2075 : List Edge := [⟨⟨(2,4),(3,3),none⟩,p1203,1⟩, ⟨⟨(2,4),(1,3),none⟩,p1916,3⟩]
theorem c2075 (h_0 : Good 1 p1203) (h_1 : Good 3 p1916) : Good 4 p2075 :=
  reply (sample := ⟨(2,4),(3,3),none⟩) 3 es2075 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2076 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p1911,3⟩, ⟨⟨(4,5),(5,4),none⟩,p1917,3⟩]
theorem c2076 (h_0 : Good 3 p1911) (h_1 : Good 3 p1917) : Good 4 p2076 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 3 es2076 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2077 : List Edge := [⟨⟨(4,5),(5,4),none⟩,p1918,3⟩]
theorem c2077 (h_0 : Good 3 p1918) : Good 4 p2077 :=
  reply (sample := ⟨(4,5),(5,4),none⟩) 3 es2077 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2078 : List Edge := [⟨⟨(3,5),(4,5),none⟩,p1210,1⟩, ⟨⟨(3,5),(3,4),none⟩,p1919,3⟩]
theorem c2078 (h_0 : Good 1 p1210) (h_1 : Good 3 p1919) : Good 4 p2078 :=
  reply (sample := ⟨(3,5),(4,5),none⟩) 3 es2078 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2079 : List Edge := [⟨⟨(4,5),(5,4),none⟩,p1920,3⟩]
theorem c2079 (h_0 : Good 3 p1920) : Good 4 p2079 :=
  reply (sample := ⟨(4,5),(5,4),none⟩) 3 es2079 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2080 : List Edge := [⟨⟨(4,5),(5,4),none⟩,p1921,3⟩]
theorem c2080 (h_0 : Good 3 p1921) : Good 4 p2080 :=
  reply (sample := ⟨(4,5),(5,4),none⟩) 3 es2080 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2081 : List Edge := [⟨⟨(5,5),(6,5),none⟩,p1211,1⟩, ⟨⟨(5,5),(5,4),none⟩,p1920,3⟩]
theorem c2081 (h_0 : Good 1 p1211) (h_1 : Good 3 p1920) : Good 4 p2081 :=
  reply (sample := ⟨(5,5),(6,5),none⟩) 3 es2081 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2082 : List Edge := [⟨⟨(4,5),(5,4),none⟩,p1922,3⟩]
theorem c2082 (h_0 : Good 3 p1922) : Good 4 p2082 :=
  reply (sample := ⟨(4,5),(5,4),none⟩) 3 es2082 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2083 : List Edge := [⟨⟨(5,4),(6,5),none⟩,p1923,3⟩, ⟨⟨(5,4),(4,3),none⟩,p1220,1⟩]
theorem c2083 (h_0 : Good 3 p1923) (h_1 : Good 1 p1220) : Good 4 p2083 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 3 es2083 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2084 : List Edge := [⟨⟨(7,7),(7,6),none⟩,p1151,1⟩, ⟨⟨(4,6),(3,7),none⟩,p844,1⟩, ⟨⟨(4,6),(5,6),none⟩,p1275,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1255,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1191,1⟩, ⟨⟨(7,5),(7,4),none⟩,p1236,1⟩, ⟨⟨(5,5),(5,4),none⟩,p1931,3⟩, ⟨⟨(4,4),(4,3),none⟩,p1230,1⟩, ⟨⟨(6,6),(6,4),none⟩,p1249,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1187,1⟩]
theorem c2084 (h_0 : Good 1 p1151) (h_1 : Good 1 p844) (h_2 : Good 1 p1275) (h_3 : Good 1 p1255) (h_4 : Good 1 p1191) (h_5 : Good 1 p1236) (h_6 : Good 3 p1931) (h_7 : Good 1 p1230) (h_8 : Good 1 p1249) (h_9 : Good 1 p1187) : Good 4 p2084 :=
  reply (sample := ⟨(7,7),(7,6),none⟩) 3 es2084 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.nil)))))))))))
private def es2085 : List Edge := [⟨⟨(7,7),(7,6),none⟩,p1894,3⟩, ⟨⟨(7,7),(7,5),none⟩,p1891,3⟩, ⟨⟨(6,7),(7,5),none⟩,p1876,3⟩, ⟨⟨(6,7),(5,5),none⟩,p1868,3⟩, ⟨⟨(4,6),(3,7),none⟩,p840,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1936,3⟩, ⟨⟨(5,6),(5,5),none⟩,p1232,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1908,3⟩, ⟨⟨(7,4),(7,3),none⟩,p1943,3⟩, ⟨⟨(4,4),(4,3),none⟩,p1944,3⟩, ⟨⟨(6,6),(6,4),none⟩,p1939,3⟩, ⟨⟨(5,6),(5,4),none⟩,p1932,3⟩, ⟨⟨(0,6),(0,4),none⟩,p1905,3⟩]
theorem c2085 (h_0 : Good 3 p1894) (h_1 : Good 3 p1891) (h_2 : Good 3 p1876) (h_3 : Good 3 p1868) (h_4 : Good 1 p840) (h_5 : Good 3 p1936) (h_6 : Good 1 p1232) (h_7 : Good 3 p1908) (h_8 : Good 3 p1943) (h_9 : Good 3 p1944) (h_10 : Good 3 p1939) (h_11 : Good 3 p1932) (h_12 : Good 3 p1905) : Good 4 p2085 :=
  reply (sample := ⟨(7,7),(7,6),none⟩) 3 es2085 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.nil))))))))))))))
private def es2086 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1869,3⟩, ⟨⟨(5,6),(5,5),none⟩,p1929,3⟩]
theorem c2086 (h_0 : Good 3 p1869) (h_1 : Good 3 p1929) : Good 4 p2086 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 3 es2086 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2087 : List Edge := [⟨⟨(7,7),(7,6),none⟩,p1895,3⟩, ⟨⟨(7,7),(7,5),none⟩,p1892,3⟩, ⟨⟨(6,7),(7,5),none⟩,p1877,3⟩, ⟨⟨(6,7),(5,5),none⟩,p1873,3⟩, ⟨⟨(4,6),(3,7),none⟩,p841,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1937,3⟩, ⟨⟨(5,6),(5,5),none⟩,p1237,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1909,3⟩, ⟨⟨(7,4),(7,3),none⟩,p1945,3⟩, ⟨⟨(4,4),(4,3),none⟩,p1947,3⟩, ⟨⟨(6,6),(6,4),none⟩,p1940,3⟩, ⟨⟨(5,6),(5,4),none⟩,p1933,3⟩, ⟨⟨(0,6),(0,4),none⟩,p1906,3⟩]
theorem c2087 (h_0 : Good 3 p1895) (h_1 : Good 3 p1892) (h_2 : Good 3 p1877) (h_3 : Good 3 p1873) (h_4 : Good 1 p841) (h_5 : Good 3 p1937) (h_6 : Good 1 p1237) (h_7 : Good 3 p1909) (h_8 : Good 3 p1945) (h_9 : Good 3 p1947) (h_10 : Good 3 p1940) (h_11 : Good 3 p1933) (h_12 : Good 3 p1906) : Good 4 p2087 :=
  reply (sample := ⟨(7,7),(7,6),none⟩) 3 es2087 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.nil))))))))))))))
private def es2088 : List Edge := [⟨⟨(7,7),(7,6),none⟩,p1896,3⟩, ⟨⟨(7,7),(7,5),none⟩,p1893,3⟩, ⟨⟨(6,7),(7,5),none⟩,p1878,3⟩, ⟨⟨(6,7),(5,5),none⟩,p1874,3⟩, ⟨⟨(4,6),(3,7),none⟩,p842,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1938,3⟩, ⟨⟨(5,6),(5,5),none⟩,p1238,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1910,3⟩, ⟨⟨(7,4),(7,3),none⟩,p1946,3⟩, ⟨⟨(4,4),(4,3),none⟩,p1948,3⟩, ⟨⟨(6,6),(6,4),none⟩,p1941,3⟩, ⟨⟨(5,6),(5,4),none⟩,p1934,3⟩, ⟨⟨(0,6),(0,4),none⟩,p1907,3⟩]
theorem c2088 (h_0 : Good 3 p1896) (h_1 : Good 3 p1893) (h_2 : Good 3 p1878) (h_3 : Good 3 p1874) (h_4 : Good 1 p842) (h_5 : Good 3 p1938) (h_6 : Good 1 p1238) (h_7 : Good 3 p1910) (h_8 : Good 3 p1946) (h_9 : Good 3 p1948) (h_10 : Good 3 p1941) (h_11 : Good 3 p1934) (h_12 : Good 3 p1907) : Good 4 p2088 :=
  reply (sample := ⟨(7,7),(7,6),none⟩) 3 es2088 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.cons h_11 (.cons h_12 (.nil))))))))))))))
private def es2089 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p1875,3⟩, ⟨⟨(5,6),(5,5),none⟩,p1930,3⟩]
theorem c2089 (h_0 : Good 3 p1875) (h_1 : Good 3 p1930) : Good 4 p2089 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 3 es2089 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2090 : List Edge := [⟨⟨(4,5),(5,4),none⟩,p1954,3⟩]
theorem c2090 (h_0 : Good 3 p1954) : Good 4 p2090 :=
  reply (sample := ⟨(4,5),(5,4),none⟩) 3 es2090 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2091 : List Edge := [⟨⟨(3,4),(2,4),none⟩,p1959,3⟩, ⟨⟨(3,4),(3,3),none⟩,p1305,1⟩]
theorem c2091 (h_0 : Good 3 p1959) (h_1 : Good 1 p1305) : Good 4 p2091 :=
  reply (sample := ⟨(3,4),(2,4),none⟩) 3 es2091 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2092 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1372,1⟩, ⟨⟨(4,6),(4,5),none⟩,p1966,3⟩, ⟨⟨(7,6),(7,5),none⟩,p1315,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1310,1⟩, ⟨⟨(0,4),(0,3),none⟩,p1324,1⟩, ⟨⟨(7,6),(7,4),none⟩,p1319,1⟩]
theorem c2092 (h_0 : Good 1 p1372) (h_1 : Good 3 p1966) (h_2 : Good 1 p1315) (h_3 : Good 1 p1310) (h_4 : Good 1 p1324) (h_5 : Good 1 p1319) : Good 4 p2092 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 3 es2092 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.nil)))))))
private def es2093 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1985,3⟩, ⟨⟨(7,6),(7,5),none⟩,p1962,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1311,1⟩, ⟨⟨(0,5),(0,4),none⟩,p1964,3⟩, ⟨⟨(7,6),(7,4),none⟩,p1963,3⟩]
theorem c2093 (h_0 : Good 3 p1985) (h_1 : Good 3 p1962) (h_2 : Good 1 p1311) (h_3 : Good 3 p1964) (h_4 : Good 3 p1963) : Good 4 p2093 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 3 es2093 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.nil))))))
private def es2094 : List Edge := [⟨⟨(4,6),(3,6),none⟩,p1967,3⟩, ⟨⟨(4,6),(4,5),none⟩,p1343,1⟩]
theorem c2094 (h_0 : Good 3 p1967) (h_1 : Good 1 p1343) : Good 4 p2094 :=
  reply (sample := ⟨(4,6),(3,6),none⟩) 3 es2094 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2095 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1377,1⟩, ⟨⟨(7,7),(7,6),none⟩,p1348,1⟩, ⟨⟨(7,7),(7,5),none⟩,p1347,1⟩, ⟨⟨(4,6),(4,5),none⟩,p1969,3⟩, ⟨⟨(6,6),(6,5),none⟩,p1335,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1320,1⟩, ⟨⟨(7,4),(7,3),none⟩,p1337,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1318,1⟩]
theorem c2095 (h_0 : Good 1 p1377) (h_1 : Good 1 p1348) (h_2 : Good 1 p1347) (h_3 : Good 3 p1969) (h_4 : Good 1 p1335) (h_5 : Good 1 p1320) (h_6 : Good 1 p1337) (h_7 : Good 1 p1318) : Good 4 p2095 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 3 es2095 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.nil)))))))))
private def es2096 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p1380,1⟩, ⟨⟨(4,6),(4,5),none⟩,p1970,3⟩, ⟨⟨(7,5),(6,7),none⟩,p1365,1⟩, ⟨⟨(7,5),(5,4),none⟩,p1342,1⟩, ⟨⟨(7,5),(6,3),none⟩,p1341,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1333,1⟩, ⟨⟨(5,6),(5,5),none⟩,p1330,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1329,1⟩, ⟨⟨(6,6),(6,4),none⟩,p1334,1⟩, ⟨⟨(5,6),(5,4),none⟩,p1331,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1327,1⟩]
theorem c2096 (h_0 : Good 1 p1380) (h_1 : Good 3 p1970) (h_2 : Good 1 p1365) (h_3 : Good 1 p1342) (h_4 : Good 1 p1341) (h_5 : Good 1 p1333) (h_6 : Good 1 p1330) (h_7 : Good 1 p1329) (h_8 : Good 1 p1334) (h_9 : Good 1 p1331) (h_10 : Good 1 p1327) : Good 4 p2096 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 3 es2096 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.cons h_10 (.nil))))))))))))
private def es2097 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p1330,1⟩, ⟨⟨(4,6),(5,6),none⟩,p1366,1⟩, ⟨⟨(4,6),(4,5),none⟩,p1984,3⟩, ⟨⟨(7,6),(7,5),none⟩,p1355,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1361,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1352,1⟩, ⟨⟨(5,5),(5,4),none⟩,p1359,1⟩, ⟨⟨(7,6),(7,4),none⟩,p1357,1⟩, ⟨⟨(6,6),(6,4),none⟩,p1360,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1351,1⟩]
theorem c2097 (h_0 : Good 1 p1330) (h_1 : Good 1 p1366) (h_2 : Good 3 p1984) (h_3 : Good 1 p1355) (h_4 : Good 1 p1361) (h_5 : Good 1 p1352) (h_6 : Good 1 p1359) (h_7 : Good 1 p1357) (h_8 : Good 1 p1360) (h_9 : Good 1 p1351) : Good 4 p2097 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 3 es2097 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.nil)))))))))))
private def es2098 : List Edge := [⟨⟨(6,7),(7,7),none⟩,p1340,1⟩, ⟨⟨(4,6),(4,5),none⟩,p1986,3⟩, ⟨⟨(7,6),(7,5),none⟩,p1376,1⟩, ⟨⟨(6,6),(6,5),none⟩,p1375,1⟩, ⟨⟨(0,6),(0,5),none⟩,p1374,1⟩, ⟨⟨(7,6),(7,4),none⟩,p1378,1⟩, ⟨⟨(0,6),(0,4),none⟩,p1373,1⟩]
theorem c2098 (h_0 : Good 1 p1340) (h_1 : Good 3 p1986) (h_2 : Good 1 p1376) (h_3 : Good 1 p1375) (h_4 : Good 1 p1374) (h_5 : Good 1 p1378) (h_6 : Good 1 p1373) : Good 4 p2098 :=
  reply (sample := ⟨(6,7),(7,7),none⟩) 3 es2098 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.nil))))))))
private def es2099 : List Edge := [⟨⟨(3,7),(4,6),none⟩,p2018,3⟩]
theorem c2099 (h_0 : Good 3 p2018) : Good 4 p2099 :=
  reply (sample := ⟨(3,7),(4,6),none⟩) 3 es2099 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2100 : List Edge := [⟨⟨(3,7),(4,6),none⟩,p2025,3⟩]
theorem c2100 (h_0 : Good 3 p2025) : Good 4 p2100 :=
  reply (sample := ⟨(3,7),(4,6),none⟩) 3 es2100 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2101 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p1988,3⟩]
theorem c2101 (h_0 : Good 3 p1988) : Good 4 p2101 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 3 es2101 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2102 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p1987,3⟩]
theorem c2102 (h_0 : Good 3 p1987) : Good 4 p2102 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 3 es2102 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2103 : List Edge := [⟨⟨(4,5),(5,4),none⟩,p2003,3⟩]
theorem c2103 (h_0 : Good 3 p2003) : Good 4 p2103 :=
  reply (sample := ⟨(4,5),(5,4),none⟩) 3 es2103 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2104 : List Edge := [⟨⟨(5,5),(6,4),none⟩,p2010,3⟩]
theorem c2104 (h_0 : Good 3 p2010) : Good 4 p2104 :=
  reply (sample := ⟨(5,5),(6,4),none⟩) 3 es2104 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es2105 : List Edge := [⟨⟨(5,4),(6,4),none⟩,p2010,3⟩, ⟨⟨(5,4),(6,3),none⟩,p2011,3⟩, ⟨⟨(6,7),(5,5),none⟩,p1994,3⟩]
theorem c2105 (h_0 : Good 3 p2010) (h_1 : Good 3 p2011) (h_2 : Good 3 p1994) : Good 4 p2105 :=
  reply (sample := ⟨(5,4),(6,4),none⟩) 3 es2105 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2106 : List Edge := [⟨⟨(6,4),(7,4),none⟩,p2012,3⟩, ⟨⟨(6,4),(7,3),none⟩,p2015,3⟩]
theorem c2106 (h_0 : Good 3 p2012) (h_1 : Good 3 p2015) : Good 4 p2106 :=
  reply (sample := ⟨(6,4),(7,4),none⟩) 3 es2106 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es2107 : List Edge := [⟨⟨(6,4),(7,4),none⟩,p2013,3⟩, ⟨⟨(6,4),(5,4),none⟩,p1432,1⟩, ⟨⟨(6,4),(7,3),none⟩,p2016,3⟩, ⟨⟨(6,4),(6,3),none⟩,p2014,3⟩]
theorem c2107 (h_0 : Good 3 p2013) (h_1 : Good 1 p1432) (h_2 : Good 3 p2016) (h_3 : Good 3 p2014) : Good 4 p2107 :=
  reply (sample := ⟨(6,4),(7,4),none⟩) 3 es2107 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.nil)))))
private def es2108 : List Edge := [⟨⟨(6,3),(7,4),none⟩,p2019,3⟩, ⟨⟨(6,3),(5,4),none⟩,p1442,1⟩, ⟨⟨(6,3),(7,3),none⟩,p2020,3⟩]
theorem c2108 (h_0 : Good 3 p2019) (h_1 : Good 1 p1442) (h_2 : Good 3 p2020) : Good 4 p2108 :=
  reply (sample := ⟨(6,3),(7,4),none⟩) 3 es2108 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2109 : List Edge := [⟨⟨(7,4),(6,5),none⟩,p1444,1⟩, ⟨⟨(6,6),(6,4),none⟩,p1440,1⟩, ⟨⟨(5,6),(5,4),none⟩,p2023,3⟩]
theorem c2109 (h_0 : Good 1 p1444) (h_1 : Good 1 p1440) (h_2 : Good 3 p2023) : Good 4 p2109 :=
  reply (sample := ⟨(7,4),(6,5),none⟩) 3 es2109 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es2110 : List Edge := [⟨⟨(7,4),(6,5),none⟩,p1445,1⟩, ⟨⟨(7,4),(6,3),none⟩,p1448,1⟩, ⟨⟨(6,6),(6,4),none⟩,p1441,1⟩, ⟨⟨(5,6),(5,4),none⟩,p2024,3⟩]
theorem c2110 (h_0 : Good 1 p1445) (h_1 : Good 1 p1448) (h_2 : Good 1 p1441) (h_3 : Good 3 p2024) : Good 4 p2110 :=
  reply (sample := ⟨(7,4),(6,5),none⟩) 3 es2110 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.nil)))))
theorem c2111 (h : Good 4 p2061) : Good 5 p2111 :=
  pick (m := ⟨(1,7),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2112 (h : Good 4 p2026) : Good 5 p2112 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2113 (h : Good 4 p2027) : Good 5 p2113 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2114 (h : Good 4 p2028) : Good 5 p2114 :=
  pick (m := ⟨(2,3),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2115 (h : Good 4 p2028) : Good 5 p2115 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2116 (h : Good 4 p2029) : Good 5 p2116 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2117 (h : Good 4 p2030) : Good 5 p2117 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2118 (h : Good 4 p2031) : Good 5 p2118 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2119 (h : Good 4 p2032) : Good 5 p2119 :=
  pick (m := ⟨(3,1),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2120 (h : Good 4 p2033) : Good 5 p2120 :=
  pick (m := ⟨(5,0),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2121 (h : Good 4 p2034) : Good 5 p2121 :=
  pick (m := ⟨(6,4),(5,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2122 (h : Good 4 p2073) : Good 5 p2122 :=
  pick (m := ⟨(2,7),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2123 (h : Good 4 p2039) : Good 5 p2123 :=
  pick (m := ⟨(5,0),(7,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2124 (h : Good 4 p2040) : Good 5 p2124 :=
  pick (m := ⟨(5,0),(7,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2125 (h : Good 4 p2036) : Good 5 p2125 :=
  pick (m := ⟨(2,5),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2126 (h : Good 4 p2041) : Good 5 p2126 :=
  pick (m := ⟨(2,5),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2127 (h : Good 4 p2042) : Good 5 p2127 :=
  pick (m := ⟨(4,0),(2,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2128 (h : Good 4 p2043) : Good 5 p2128 :=
  pick (m := ⟨(0,0),(3,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2129 (h : Good 4 p2044) : Good 5 p2129 :=
  pick (m := ⟨(0,0),(3,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2130 (h : Good 4 p2045) : Good 5 p2130 :=
  pick (m := ⟨(6,4),(5,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2131 (h : Good 4 p2046) : Good 5 p2131 :=
  pick (m := ⟨(4,3),(5,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2132 (h : Good 4 p2047) : Good 5 p2132 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2133 (h : Good 4 p2048) : Good 5 p2133 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2134 (h : Good 4 p2049) : Good 5 p2134 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2135 (h : Good 4 p2050) : Good 5 p2135 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2136 (h : Good 4 p2051) : Good 5 p2136 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2137 (h : Good 4 p2052) : Good 5 p2137 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2138 (h : Good 4 p2053) : Good 5 p2138 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2139 (h : Good 4 p2058) : Good 5 p2139 :=
  pick (m := ⟨(2,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2140 (h : Good 4 p2059) : Good 5 p2140 :=
  pick (m := ⟨(2,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2141 (h : Good 4 p2054) : Good 5 p2141 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2142 (h : Good 4 p2055) : Good 5 p2142 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2143 (h : Good 4 p2056) : Good 5 p2143 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2144 (h : Good 4 p2057) : Good 5 p2144 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2145 (h : Good 4 p2060) : Good 5 p2145 :=
  pick (m := ⟨(4,3),(6,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2146 (h : Good 4 p2062) : Good 5 p2146 :=
  pick (m := ⟨(2,3),(4,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2147 (h : Good 4 p2064) : Good 5 p2147 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2148 (h : Good 4 p2063) : Good 5 p2148 :=
  pick (m := ⟨(2,4),(3,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2149 (h : Good 4 p2065) : Good 5 p2149 :=
  pick (m := ⟨(4,0),(3,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2150 (h : Good 4 p2066) : Good 5 p2150 :=
  pick (m := ⟨(2,0),(3,1),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2151 (h : Good 4 p2067) : Good 5 p2151 :=
  pick (m := ⟨(2,0),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2152 (h : Good 4 p2037) : Good 5 p2152 :=
  pick (m := ⟨(1,6),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2153 (h : Good 4 p2038) : Good 5 p2153 :=
  pick (m := ⟨(1,6),(2,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2154 (h : Good 4 p2068) : Good 5 p2154 :=
  pick (m := ⟨(6,4),(5,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2155 (h : Good 4 p2076) : Good 5 p2155 :=
  pick (m := ⟨(1,6),(3,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2156 (h : Good 4 p2070) : Good 5 p2156 :=
  pick (m := ⟨(3,1),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2157 (h : Good 4 p2071) : Good 5 p2157 :=
  pick (m := ⟨(2,3),(3,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2158 (h : Good 4 p2075) : Good 5 p2158 :=
  pick (m := ⟨(3,6),(2,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c2159 (h : Good 4 p2077) : Good 5 p2159 :=
  pick (m := ⟨(5,0),(2,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
end ChessNc6Mate
