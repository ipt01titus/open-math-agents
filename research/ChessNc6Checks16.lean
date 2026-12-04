import ChessNc6Positions

namespace ChessNc6Mate
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMateDag
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem c1440 (h : Good 0 p694) : Good 1 p1440 :=
  pick (m := ⟨(4,4),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1441 (h : Good 0 p695) : Good 1 p1441 :=
  pick (m := ⟨(4,4),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1442 (h : Good 0 p697) : Good 1 p1442 :=
  pick (m := ⟨(5,0),(3,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1443 (h : Good 0 p696) : Good 1 p1443 :=
  pick (m := ⟨(3,5),(2,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1444 (h : Good 0 p698) : Good 1 p1444 :=
  pick (m := ⟨(4,4),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1445 (h : Good 0 p699) : Good 1 p1445 :=
  pick (m := ⟨(4,4),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1446 (h : Good 0 p700) : Good 1 p1446 :=
  pick (m := ⟨(3,3),(6,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1447 (h : Good 0 p701) : Good 1 p1447 :=
  pick (m := ⟨(3,0),(6,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1448 (h : Good 0 p702) : Good 1 p1448 :=
  pick (m := ⟨(4,4),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1449 (h : Good 0 p703) : Good 1 p1449 :=
  pick (m := ⟨(5,4),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
theorem c1450 (h : Good 0 p704) : Good 1 p1450 :=
  pick (m := ⟨(5,4),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) h
private def es1451 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p723,1⟩]
theorem c1451 (h_0 : Good 1 p723) : Good 2 p1451 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1451 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1452 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p727,1⟩]
theorem c1452 (h_0 : Good 1 p727) : Good 2 p1452 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1452 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1453 : List Edge := [⟨⟨(4,6),(4,7),none⟩,p724,1⟩]
theorem c1453 (h_0 : Good 1 p724) : Good 2 p1453 :=
  reply (sample := ⟨(4,6),(4,7),none⟩) 1 es1453 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1454 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p728,1⟩, ⟨⟨(5,6),(5,5),none⟩,p731,1⟩]
theorem c1454 (h_0 : Good 1 p728) (h_1 : Good 1 p731) : Good 2 p1454 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1454 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1455 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p792,1⟩, ⟨⟨(4,6),(5,6),none⟩,p749,1⟩, ⟨⟨(7,6),(7,5),none⟩,p737,1⟩, ⟨⟨(6,6),(6,5),none⟩,p746,1⟩, ⟨⟨(0,4),(0,3),none⟩,p739,1⟩, ⟨⟨(7,6),(7,4),none⟩,p738,1⟩]
theorem c1455 (h_0 : Good 1 p792) (h_1 : Good 1 p749) (h_2 : Good 1 p737) (h_3 : Good 1 p746) (h_4 : Good 1 p739) (h_5 : Good 1 p738) : Good 2 p1455 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1455 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.nil)))))))
private def es1456 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p748,1⟩, ⟨⟨(4,5),(3,4),none⟩,p751,1⟩, ⟨⟨(5,5),(3,6),none⟩,p735,1⟩]
theorem c1456 (h_0 : Good 1 p748) (h_1 : Good 1 p751) (h_2 : Good 1 p735) : Good 2 p1456 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 1 es1456 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1457 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p753,1⟩, ⟨⟨(4,5),(3,4),none⟩,p755,1⟩, ⟨⟨(5,5),(3,6),none⟩,p752,1⟩]
theorem c1457 (h_0 : Good 1 p753) (h_1 : Good 1 p755) (h_2 : Good 1 p752) : Good 2 p1457 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 1 es1457 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1458 : List Edge := [⟨⟨(3,4),(4,3),none⟩,p756,1⟩]
theorem c1458 (h_0 : Good 1 p756) : Good 2 p1458 :=
  reply (sample := ⟨(3,4),(4,3),none⟩) 1 es1458 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1459 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p754,1⟩, ⟨⟨(4,5),(3,4),none⟩,p757,1⟩]
theorem c1459 (h_0 : Good 1 p754) (h_1 : Good 1 p757) : Good 2 p1459 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 1 es1459 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1460 : List Edge := [⟨⟨(3,4),(4,3),none⟩,p758,1⟩]
theorem c1460 (h_0 : Good 1 p758) : Good 2 p1460 :=
  reply (sample := ⟨(3,4),(4,3),none⟩) 1 es1460 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1461 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p742,1⟩, ⟨⟨(6,7),(5,5),none⟩,p740,1⟩, ⟨⟨(7,6),(7,5),none⟩,p759,1⟩, ⟨⟨(6,6),(6,5),none⟩,p766,1⟩, ⟨⟨(0,5),(0,4),none⟩,p763,1⟩, ⟨⟨(6,4),(6,3),none⟩,p764,1⟩, ⟨⟨(7,6),(7,4),none⟩,p760,1⟩]
theorem c1461 (h_0 : Good 1 p742) (h_1 : Good 1 p740) (h_2 : Good 1 p759) (h_3 : Good 1 p766) (h_4 : Good 1 p763) (h_5 : Good 1 p764) (h_6 : Good 1 p760) : Good 2 p1461 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 1 es1461 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.nil))))))))
private def es1462 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p767,1⟩, ⟨⟨(4,5),(3,4),none⟩,p773,1⟩]
theorem c1462 (h_0 : Good 1 p767) (h_1 : Good 1 p773) : Good 2 p1462 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 1 es1462 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1463 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p768,1⟩, ⟨⟨(4,5),(3,4),none⟩,p774,1⟩]
theorem c1463 (h_0 : Good 1 p768) (h_1 : Good 1 p774) : Good 2 p1463 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 1 es1463 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1464 : List Edge := [⟨⟨(3,5),(4,6),none⟩,p769,1⟩, ⟨⟨(3,5),(3,4),none⟩,p777,1⟩]
theorem c1464 (h_0 : Good 1 p769) (h_1 : Good 1 p777) : Good 2 p1464 :=
  reply (sample := ⟨(3,5),(4,6),none⟩) 1 es1464 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1465 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p769,1⟩, ⟨⟨(4,5),(3,4),none⟩,p777,1⟩]
theorem c1465 (h_0 : Good 1 p769) (h_1 : Good 1 p777) : Good 2 p1465 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 1 es1465 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1466 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p770,1⟩, ⟨⟨(4,5),(3,4),none⟩,p779,1⟩]
theorem c1466 (h_0 : Good 1 p770) (h_1 : Good 1 p779) : Good 2 p1466 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 1 es1466 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1467 : List Edge := [⟨⟨(5,5),(4,6),none⟩,p769,1⟩, ⟨⟨(5,5),(6,5),none⟩,p775,1⟩]
theorem c1467 (h_0 : Good 1 p769) (h_1 : Good 1 p775) : Good 2 p1467 :=
  reply (sample := ⟨(5,5),(4,6),none⟩) 1 es1467 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1468 : List Edge := [⟨⟨(5,4),(6,5),none⟩,p776,1⟩, ⟨⟨(5,4),(4,3),none⟩,p778,1⟩]
theorem c1468 (h_0 : Good 1 p776) (h_1 : Good 1 p778) : Good 2 p1468 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 1 es1468 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1469 : List Edge := [⟨⟨(4,5),(5,6),none⟩,p772,1⟩, ⟨⟨(4,5),(4,6),none⟩,p762,1⟩, ⟨⟨(4,5),(3,4),none⟩,p781,1⟩]
theorem c1469 (h_0 : Good 1 p772) (h_1 : Good 1 p762) (h_2 : Good 1 p781) : Good 2 p1469 :=
  reply (sample := ⟨(4,5),(5,6),none⟩) 1 es1469 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1470 : List Edge := [⟨⟨(4,5),(5,6),none⟩,p771,1⟩, ⟨⟨(4,5),(4,6),none⟩,p761,1⟩, ⟨⟨(4,5),(3,4),none⟩,p780,1⟩]
theorem c1470 (h_0 : Good 1 p771) (h_1 : Good 1 p761) (h_2 : Good 1 p780) : Good 2 p1470 :=
  reply (sample := ⟨(4,5),(5,6),none⟩) 1 es1470 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1471 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p783,1⟩, ⟨⟨(4,5),(3,4),none⟩,p786,1⟩]
theorem c1471 (h_0 : Good 1 p783) (h_1 : Good 1 p786) : Good 2 p1471 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 1 es1471 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1472 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p784,1⟩, ⟨⟨(4,5),(3,4),none⟩,p787,1⟩]
theorem c1472 (h_0 : Good 1 p784) (h_1 : Good 1 p787) : Good 2 p1472 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 1 es1472 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1473 : List Edge := [⟨⟨(4,5),(5,6),none⟩,p785,1⟩, ⟨⟨(4,5),(4,6),none⟩,p782,1⟩, ⟨⟨(4,5),(3,4),none⟩,p789,1⟩]
theorem c1473 (h_0 : Good 1 p785) (h_1 : Good 1 p782) (h_2 : Good 1 p789) : Good 2 p1473 :=
  reply (sample := ⟨(4,5),(5,6),none⟩) 1 es1473 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1474 : List Edge := [⟨⟨(6,7),(7,7),none⟩,p741,1⟩, ⟨⟨(4,6),(5,6),none⟩,p794,1⟩, ⟨⟨(7,6),(7,5),none⟩,p790,1⟩, ⟨⟨(6,6),(6,5),none⟩,p793,1⟩, ⟨⟨(0,5),(0,4),none⟩,p792,1⟩, ⟨⟨(7,6),(7,4),none⟩,p791,1⟩]
theorem c1474 (h_0 : Good 1 p741) (h_1 : Good 1 p794) (h_2 : Good 1 p790) (h_3 : Good 1 p793) (h_4 : Good 1 p792) (h_5 : Good 1 p791) : Good 2 p1474 :=
  reply (sample := ⟨(6,7),(7,7),none⟩) 1 es1474 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.nil)))))))
private def es1475 : List Edge := [⟨⟨(4,5),(4,6),none⟩,p796,1⟩, ⟨⟨(4,5),(3,4),none⟩,p797,1⟩, ⟨⟨(5,5),(3,6),none⟩,p795,1⟩]
theorem c1475 (h_0 : Good 1 p796) (h_1 : Good 1 p797) (h_2 : Good 1 p795) : Good 2 p1475 :=
  reply (sample := ⟨(4,5),(4,6),none⟩) 1 es1475 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1476 : List Edge := [⟨⟨(2,7),(3,7),none⟩,p834,1⟩]
theorem c1476 (h_0 : Good 1 p834) : Good 2 p1476 :=
  reply (sample := ⟨(2,7),(3,7),none⟩) 1 es1476 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1477 : List Edge := [⟨⟨(2,7),(3,7),none⟩,p835,1⟩]
theorem c1477 (h_0 : Good 1 p835) : Good 2 p1477 :=
  reply (sample := ⟨(2,7),(3,7),none⟩) 1 es1477 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1478 : List Edge := [⟨⟨(2,7),(2,5),none⟩,p1005,1⟩]
theorem c1478 (h_0 : Good 1 p1005) : Good 2 p1478 :=
  reply (sample := ⟨(2,7),(2,5),none⟩) 1 es1478 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1479 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p800,1⟩]
theorem c1479 (h_0 : Good 1 p800) : Good 2 p1479 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1479 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1480 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p801,1⟩, ⟨⟨(5,6),(5,5),none⟩,p804,1⟩]
theorem c1480 (h_0 : Good 1 p801) (h_1 : Good 1 p804) : Good 2 p1480 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1480 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1481 : List Edge := [⟨⟨(3,7),(4,7),none⟩,p973,1⟩]
theorem c1481 (h_0 : Good 1 p973) : Good 2 p1481 :=
  reply (sample := ⟨(3,7),(4,7),none⟩) 1 es1481 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1482 : List Edge := [⟨⟨(6,7),(7,5),none⟩,p872,1⟩, ⟨⟨(6,7),(5,5),none⟩,p871,1⟩, ⟨⟨(4,6),(5,5),none⟩,p857,1⟩, ⟨⟨(4,6),(6,4),none⟩,p858,1⟩, ⟨⟨(7,6),(7,5),none⟩,p855,1⟩, ⟨⟨(5,6),(5,5),none⟩,p853,1⟩, ⟨⟨(0,6),(0,5),none⟩,p850,1⟩, ⟨⟨(7,6),(7,4),none⟩,p856,1⟩, ⟨⟨(5,6),(5,4),none⟩,p854,1⟩, ⟨⟨(0,6),(0,4),none⟩,p849,1⟩]
theorem c1482 (h_0 : Good 1 p872) (h_1 : Good 1 p871) (h_2 : Good 1 p857) (h_3 : Good 1 p858) (h_4 : Good 1 p855) (h_5 : Good 1 p853) (h_6 : Good 1 p850) (h_7 : Good 1 p856) (h_8 : Good 1 p854) (h_9 : Good 1 p849) : Good 2 p1482 :=
  reply (sample := ⟨(6,7),(7,5),none⟩) 1 es1482 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.cons h_8 (.cons h_9 (.nil)))))))))))
private def es1483 : List Edge := [⟨⟨(6,7),(4,6),none⟩,p873,1⟩, ⟨⟨(6,7),(7,5),none⟩,p881,1⟩, ⟨⟨(5,5),(6,4),none⟩,p859,1⟩, ⟨⟨(7,6),(7,5),none⟩,p860,1⟩, ⟨⟨(0,6),(0,5),none⟩,p852,1⟩, ⟨⟨(7,6),(7,4),none⟩,p861,1⟩, ⟨⟨(0,6),(0,4),none⟩,p851,1⟩]
theorem c1483 (h_0 : Good 1 p873) (h_1 : Good 1 p881) (h_2 : Good 1 p859) (h_3 : Good 1 p860) (h_4 : Good 1 p852) (h_5 : Good 1 p861) (h_6 : Good 1 p851) : Good 2 p1483 :=
  reply (sample := ⟨(6,7),(4,6),none⟩) 1 es1483 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.nil))))))))
private def es1484 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p862,1⟩, ⟨⟨(7,7),(5,7),none⟩,p846,1⟩, ⟨⟨(7,7),(4,7),none⟩,p883,1⟩, ⟨⟨(7,6),(7,5),none⟩,p877,1⟩, ⟨⟨(0,6),(0,5),none⟩,p866,1⟩, ⟨⟨(7,6),(7,4),none⟩,p878,1⟩, ⟨⟨(0,6),(0,4),none⟩,p865,1⟩]
theorem c1484 (h_0 : Good 1 p862) (h_1 : Good 1 p846) (h_2 : Good 1 p883) (h_3 : Good 1 p877) (h_4 : Good 1 p866) (h_5 : Good 1 p878) (h_6 : Good 1 p865) : Good 2 p1484 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1484 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.nil))))))))
private def es1485 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p863,1⟩, ⟨⟨(7,7),(5,7),none⟩,p847,1⟩, ⟨⟨(7,7),(4,7),none⟩,p884,1⟩, ⟨⟨(7,7),(7,6),none⟩,p882,1⟩, ⟨⟨(0,6),(0,5),none⟩,p868,1⟩, ⟨⟨(7,5),(7,4),none⟩,p876,1⟩, ⟨⟨(4,4),(4,3),none⟩,p875,1⟩, ⟨⟨(0,6),(0,4),none⟩,p867,1⟩]
theorem c1485 (h_0 : Good 1 p863) (h_1 : Good 1 p847) (h_2 : Good 1 p884) (h_3 : Good 1 p882) (h_4 : Good 1 p868) (h_5 : Good 1 p876) (h_6 : Good 1 p875) (h_7 : Good 1 p867) : Good 2 p1485 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1485 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.nil)))))))))
private def es1486 : List Edge := [⟨⟨(7,7),(6,7),none⟩,p864,1⟩, ⟨⟨(7,7),(5,7),none⟩,p848,1⟩, ⟨⟨(7,7),(4,7),none⟩,p885,1⟩, ⟨⟨(7,6),(7,5),none⟩,p879,1⟩, ⟨⟨(6,6),(6,5),none⟩,p874,1⟩, ⟨⟨(0,6),(0,5),none⟩,p870,1⟩, ⟨⟨(7,6),(7,4),none⟩,p880,1⟩, ⟨⟨(0,6),(0,4),none⟩,p869,1⟩]
theorem c1486 (h_0 : Good 1 p864) (h_1 : Good 1 p848) (h_2 : Good 1 p885) (h_3 : Good 1 p879) (h_4 : Good 1 p874) (h_5 : Good 1 p870) (h_6 : Good 1 p880) (h_7 : Good 1 p869) : Good 2 p1486 :=
  reply (sample := ⟨(7,7),(6,7),none⟩) 1 es1486 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.cons h_3 (.cons h_4 (.cons h_5 (.cons h_6 (.cons h_7 (.nil)))))))))
private def es1487 : List Edge := [⟨⟨(3,7),(3,6),none⟩,p1031,1⟩]
theorem c1487 (h_0 : Good 1 p1031) : Good 2 p1487 :=
  reply (sample := ⟨(3,7),(3,6),none⟩) 1 es1487 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1488 : List Edge := [⟨⟨(3,7),(3,6),none⟩,p1032,1⟩]
theorem c1488 (h_0 : Good 1 p1032) : Good 2 p1488 :=
  reply (sample := ⟨(3,7),(3,6),none⟩) 1 es1488 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1489 : List Edge := [⟨⟨(6,6),(5,5),none⟩,p889,1⟩]
theorem c1489 (h_0 : Good 1 p889) : Good 2 p1489 :=
  reply (sample := ⟨(6,6),(5,5),none⟩) 1 es1489 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1490 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p886,1⟩]
theorem c1490 (h_0 : Good 1 p886) : Good 2 p1490 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1490 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1491 : List Edge := [⟨⟨(6,6),(5,5),none⟩,p891,1⟩]
theorem c1491 (h_0 : Good 1 p891) : Good 2 p1491 :=
  reply (sample := ⟨(6,6),(5,5),none⟩) 1 es1491 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1492 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p887,1⟩]
theorem c1492 (h_0 : Good 1 p887) : Good 2 p1492 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1492 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1493 : List Edge := [⟨⟨(3,7),(3,6),none⟩,p1068,1⟩]
theorem c1493 (h_0 : Good 1 p1068) : Good 2 p1493 :=
  reply (sample := ⟨(3,7),(3,6),none⟩) 1 es1493 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1494 : List Edge := [⟨⟨(3,7),(3,6),none⟩,p1070,1⟩]
theorem c1494 (h_0 : Good 1 p1070) : Good 2 p1494 :=
  reply (sample := ⟨(3,7),(3,6),none⟩) 1 es1494 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1495 : List Edge := [⟨⟨(3,7),(3,6),none⟩,p1071,1⟩]
theorem c1495 (h_0 : Good 1 p1071) : Good 2 p1495 :=
  reply (sample := ⟨(3,7),(3,6),none⟩) 1 es1495 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1496 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p905,1⟩]
theorem c1496 (h_0 : Good 1 p905) : Good 2 p1496 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1496 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1497 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p904,1⟩]
theorem c1497 (h_0 : Good 1 p904) : Good 2 p1497 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1497 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1498 : List Edge := [⟨⟨(6,6),(5,5),none⟩,p909,1⟩]
theorem c1498 (h_0 : Good 1 p909) : Good 2 p1498 :=
  reply (sample := ⟨(6,6),(5,5),none⟩) 1 es1498 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1499 : List Edge := [⟨⟨(6,6),(5,5),none⟩,p910,1⟩]
theorem c1499 (h_0 : Good 1 p910) : Good 2 p1499 :=
  reply (sample := ⟨(6,6),(5,5),none⟩) 1 es1499 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1500 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p897,1⟩]
theorem c1500 (h_0 : Good 1 p897) : Good 2 p1500 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1500 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1501 : List Edge := [⟨⟨(4,6),(4,5),none⟩,p911,1⟩, ⟨⟨(3,7),(3,5),none⟩,p1120,1⟩]
theorem c1501 (h_0 : Good 1 p911) (h_1 : Good 1 p1120) : Good 2 p1501 :=
  reply (sample := ⟨(4,6),(4,5),none⟩) 1 es1501 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1502 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p899,1⟩]
theorem c1502 (h_0 : Good 1 p899) : Good 2 p1502 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1502 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1503 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p901,1⟩]
theorem c1503 (h_0 : Good 1 p901) : Good 2 p1503 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1503 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1504 : List Edge := [⟨⟨(3,7),(3,6),none⟩,p1136,1⟩]
theorem c1504 (h_0 : Good 1 p1136) : Good 2 p1504 :=
  reply (sample := ⟨(3,7),(3,6),none⟩) 1 es1504 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1505 : List Edge := [⟨⟨(3,7),(3,6),none⟩,p1137,1⟩]
theorem c1505 (h_0 : Good 1 p1137) : Good 2 p1505 :=
  reply (sample := ⟨(3,7),(3,6),none⟩) 1 es1505 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1506 : List Edge := [⟨⟨(3,7),(3,6),none⟩,p1146,1⟩]
theorem c1506 (h_0 : Good 1 p1146) : Good 2 p1506 :=
  reply (sample := ⟨(3,7),(3,6),none⟩) 1 es1506 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1507 : List Edge := [⟨⟨(4,6),(4,5),none⟩,p912,1⟩, ⟨⟨(3,7),(3,6),none⟩,p1147,1⟩]
theorem c1507 (h_0 : Good 1 p912) (h_1 : Good 1 p1147) : Good 2 p1507 :=
  reply (sample := ⟨(4,6),(4,5),none⟩) 1 es1507 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1508 : List Edge := [⟨⟨(5,4),(6,5),none⟩,p917,1⟩, ⟨⟨(5,4),(5,5),none⟩,p916,1⟩, ⟨⟨(5,4),(6,3),none⟩,p918,1⟩]
theorem c1508 (h_0 : Good 1 p917) (h_1 : Good 1 p916) (h_2 : Good 1 p918) : Good 2 p1508 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 1 es1508 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1509 : List Edge := [⟨⟨(5,4),(6,5),none⟩,p920,1⟩, ⟨⟨(5,4),(5,5),none⟩,p919,1⟩, ⟨⟨(5,4),(6,3),none⟩,p921,1⟩]
theorem c1509 (h_0 : Good 1 p920) (h_1 : Good 1 p919) (h_2 : Good 1 p921) : Good 2 p1509 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 1 es1509 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.cons h_2 (.nil))))
private def es1510 : List Edge := [⟨⟨(4,6),(4,5),none⟩,p922,1⟩, ⟨⟨(3,7),(3,6),none⟩,p1175,1⟩]
theorem c1510 (h_0 : Good 1 p922) (h_1 : Good 1 p1175) : Good 2 p1510 :=
  reply (sample := ⟨(4,6),(4,5),none⟩) 1 es1510 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1511 : List Edge := [⟨⟨(4,6),(4,5),none⟩,p923,1⟩, ⟨⟨(3,7),(3,6),none⟩,p1176,1⟩]
theorem c1511 (h_0 : Good 1 p923) (h_1 : Good 1 p1176) : Good 2 p1511 :=
  reply (sample := ⟨(4,6),(4,5),none⟩) 1 es1511 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1512 : List Edge := [⟨⟨(4,6),(4,5),none⟩,p929,1⟩, ⟨⟨(3,7),(3,6),none⟩,p1217,1⟩]
theorem c1512 (h_0 : Good 1 p929) (h_1 : Good 1 p1217) : Good 2 p1512 :=
  reply (sample := ⟨(4,6),(4,5),none⟩) 1 es1512 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1513 : List Edge := [⟨⟨(4,6),(4,5),none⟩,p930,1⟩, ⟨⟨(3,7),(3,6),none⟩,p1218,1⟩]
theorem c1513 (h_0 : Good 1 p930) (h_1 : Good 1 p1218) : Good 2 p1513 :=
  reply (sample := ⟨(4,6),(4,5),none⟩) 1 es1513 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1514 : List Edge := [⟨⟨(4,6),(4,5),none⟩,p931,1⟩, ⟨⟨(3,7),(3,6),none⟩,p1219,1⟩]
theorem c1514 (h_0 : Good 1 p931) (h_1 : Good 1 p1219) : Good 2 p1514 :=
  reply (sample := ⟨(4,6),(4,5),none⟩) 1 es1514 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1515 : List Edge := [⟨⟨(4,6),(5,6),none⟩,p946,1⟩, ⟨⟨(6,7),(5,5),none⟩,p903,1⟩]
theorem c1515 (h_0 : Good 1 p946) (h_1 : Good 1 p903) : Good 2 p1515 :=
  reply (sample := ⟨(4,6),(5,6),none⟩) 1 es1515 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1516 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p908,1⟩, ⟨⟨(5,6),(5,5),none⟩,p943,1⟩]
theorem c1516 (h_0 : Good 1 p908) (h_1 : Good 1 p943) : Good 2 p1516 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1516 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1517 : List Edge := [⟨⟨(6,7),(5,5),none⟩,p907,1⟩, ⟨⟨(5,6),(5,5),none⟩,p942,1⟩]
theorem c1517 (h_0 : Good 1 p907) (h_1 : Good 1 p942) : Good 2 p1517 :=
  reply (sample := ⟨(6,7),(5,5),none⟩) 1 es1517 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1518 : List Edge := [⟨⟨(6,5),(7,5),none⟩,p945,1⟩]
theorem c1518 (h_0 : Good 1 p945) : Good 2 p1518 :=
  reply (sample := ⟨(6,5),(7,5),none⟩) 1 es1518 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1519 : List Edge := [⟨⟨(5,6),(4,6),none⟩,p932,1⟩, ⟨⟨(5,5),(4,4),none⟩,p947,1⟩]
theorem c1519 (h_0 : Good 1 p932) (h_1 : Good 1 p947) : Good 2 p1519 :=
  reply (sample := ⟨(5,6),(4,6),none⟩) 1 es1519 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1520 : List Edge := [⟨⟨(3,7),(3,4),none⟩,p1283,1⟩]
theorem c1520 (h_0 : Good 1 p1283) : Good 2 p1520 :=
  reply (sample := ⟨(3,7),(3,4),none⟩) 1 es1520 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1521 : List Edge := [⟨⟨(3,7),(3,4),none⟩,p1284,1⟩]
theorem c1521 (h_0 : Good 1 p1284) : Good 2 p1521 :=
  reply (sample := ⟨(3,7),(3,4),none⟩) 1 es1521 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1522 : List Edge := [⟨⟨(5,4),(6,5),none⟩,p951,1⟩, ⟨⟨(5,4),(6,3),none⟩,p950,1⟩]
theorem c1522 (h_0 : Good 1 p951) (h_1 : Good 1 p950) : Good 2 p1522 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 1 es1522 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1523 : List Edge := [⟨⟨(3,7),(3,6),none⟩,p1291,1⟩]
theorem c1523 (h_0 : Good 1 p1291) : Good 2 p1523 :=
  reply (sample := ⟨(3,7),(3,6),none⟩) 1 es1523 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1524 : List Edge := [⟨⟨(6,6),(5,5),none⟩,p954,1⟩]
theorem c1524 (h_0 : Good 1 p954) : Good 2 p1524 :=
  reply (sample := ⟨(6,6),(5,5),none⟩) 1 es1524 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1525 : List Edge := [⟨⟨(5,6),(5,5),none⟩,p953,1⟩]
theorem c1525 (h_0 : Good 1 p953) : Good 2 p1525 :=
  reply (sample := ⟨(5,6),(5,5),none⟩) 1 es1525 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1526 : List Edge := [⟨⟨(5,5),(3,6),none⟩,p965,1⟩]
theorem c1526 (h_0 : Good 1 p965) : Good 2 p1526 :=
  reply (sample := ⟨(5,5),(3,6),none⟩) 1 es1526 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1527 : List Edge := [⟨⟨(5,5),(3,6),none⟩,p969,1⟩]
theorem c1527 (h_0 : Good 1 p969) : Good 2 p1527 :=
  reply (sample := ⟨(5,5),(3,6),none⟩) 1 es1527 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
private def es1528 : List Edge := [⟨⟨(4,7),(3,7),none⟩,p816,1⟩, ⟨⟨(5,5),(3,6),none⟩,p970,1⟩]
theorem c1528 (h_0 : Good 1 p816) (h_1 : Good 1 p970) : Good 2 p1528 :=
  reply (sample := ⟨(4,7),(3,7),none⟩) 1 es1528 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.cons h_1 (.nil)))
private def es1529 : List Edge := [⟨⟨(5,5),(3,6),none⟩,p971,1⟩]
theorem c1529 (h_0 : Good 1 p971) : Good 2 p1529 :=
  reply (sample := ⟨(5,5),(3,6),none⟩) 1 es1529 (by decide) (by decide) (by decide) (by decide)
    (.cons h_0 (.nil))
end ChessNc6Mate
