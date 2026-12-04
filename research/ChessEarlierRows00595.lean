import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step595  : Safe .white (position 0x400000000000450000c0060600000000006060700000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step596  : Safe .white (position 0x400000000000450000c0060600000000706060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step597  : Safe .white (position 0x400000000000450000c0060670000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step598  : Safe .white (position 0x400000000000450000c0067600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step599  : Safe .white (position 0x40000000000045000000060600c00007006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step600 (h595 : Safe .white (position 0x400000000000450000c0060600000000006060700000000010000 .white)) (h596 : Safe .white (position 0x400000000000450000c0060600000000706060000000000010000 .white)) (h597 : Safe .white (position 0x400000000000450000c0060670000000006060000000000010000 .white)) (h598 : Safe .white (position 0x400000000000450000c0067600000000006060000000000010000 .white)) (h599 : Safe .white (position 0x40000000000045000000060600c00007006060000000000010000 .white)) : Safe .white (position 0x400000000000450000c0060600000007006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,2),(6,1),none⟩,some (position 0x400000000000450000c0060600000000006060700000000010000 .white)⟩, ⟨⟨(5,2),(4,2),none⟩,some (position 0x400000000000450000c0060600000000706060000000000010000 .white)⟩, ⟨⟨(5,2),(4,3),none⟩,some (position 0x400000000000450000c0060670000000006060000000000010000 .white)⟩, ⟨⟨(5,2),(6,3),none⟩,some (position 0x400000000000450000c0067600000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x40000000000045000000060600c00007006060000000000010000 .white)⟩]) (by decide) (.cons h595 (.cons h596 (.cons h597 (.cons h598 (.cons h599 .nil)))))

theorem step601 (h600 : Safe .white (position 0x400000000000450000c0060600000007006060000000000010000 .black)) : Safe .white (position 0x454000c0060600000007006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(4,6),none⟩,some (position 0x400000000000450000c0060600000007006060000000000010000 .black)⟩]) (by decide) (.cons h600 .nil)

theorem step602  : Safe .white (position 0x400000000000450000c0060600000007006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step603  : Safe .white (position 0x400000000000450007c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step604  : Safe .white (position 0x400000000000450700c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step605  : Safe .white (position 0x40000000000045000000060670c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step606 (h596 : Safe .white (position 0x400000000000450000c0060600000000706060000000000010000 .white)) (h602 : Safe .white (position 0x400000000000450000c0060600000007006060000000000010000 .white)) (h603 : Safe .white (position 0x400000000000450007c0060600000000006060000000000010000 .white)) (h604 : Safe .white (position 0x400000000000450700c0060600000000006060000000000010000 .white)) (h605 : Safe .white (position 0x40000000000045000000060670c00000006060000000000010000 .white)) : Safe .white (position 0x400000000000450000c0060670000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x400000000000450000c0060600000000706060000000000010000 .white)⟩, ⟨⟨(4,3),(5,2),none⟩,some (position 0x400000000000450000c0060600000007006060000000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x400000000000450007c0060600000000006060000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x400000000000450700c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x40000000000045000000060670c00000006060000000000010000 .white)⟩]) (by decide) (.cons h596 (.cons h602 (.cons h603 (.cons h604 (.cons h605 .nil)))))

theorem step607 (h606 : Safe .white (position 0x400000000000450000c0060670000000006060000000000010000 .black)) : Safe .white (position 0x454000c0060670000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(4,6),none⟩,some (position 0x400000000000450000c0060670000000006060000000000010000 .black)⟩]) (by decide) (.cons h606 .nil)

theorem step608  : Safe .white (position 0x45400000060600c00000706060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step609 (h601 : Safe .white (position 0x454000c0060600000007006060000000000010000 .white)) (h607 : Safe .white (position 0x454000c0060670000000006060000000000010000 .white)) (h608 : Safe .white (position 0x45400000060600c00000706060000000000010000 .white)) : Safe .white (position 0x454000c0060600000000706060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(5,2),none⟩,some (position 0x454000c0060600000007006060000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x454000c0060670000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x45400000060600c00000706060000000000010000 .white)⟩]) (by decide) (.cons h601 (.cons h607 (.cons h608 .nil)))

theorem step610 (h609 : Safe .white (position 0x454000c0060600000000706060000000000010000 .black)) : Safe .white (position 0x4c4000c0060600000050706060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,some (position 0x454000c0060600000000706060000000000010000 .black)⟩]) (by decide) (.cons h609 .nil)

theorem step611  : Safe .white (position 0x400000000000450000c0060600000000006060000000007010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step612  : Safe .white (position 0x400000000000450000c0060600000000006060000000070010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step613  : Safe .white (position 0x400000000000450000c0060600000000006067000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step614  : Safe .white (position 0x400000000000450000c0060600000700006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step615  : Safe .white (position 0x40000000000045000000060600c00000006060700000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step616 (h611 : Safe .white (position 0x400000000000450000c0060600000000006060000000007010000 .white)) (h612 : Safe .white (position 0x400000000000450000c0060600000000006060000000070010000 .white)) (h613 : Safe .white (position 0x400000000000450000c0060600000000006067000000000010000 .white)) (h602 : Safe .white (position 0x400000000000450000c0060600000007006060000000000010000 .white)) (h614 : Safe .white (position 0x400000000000450000c0060600000700006060000000000010000 .white)) (h615 : Safe .white (position 0x40000000000045000000060600c00000006060700000000010000 .white)) : Safe .white (position 0x400000000000450000c0060600000000006060700000000010000 .black) :=
  node_sound (es := [⟨⟨(6,1),(6,0),none⟩,some (position 0x400000000000450000c0060600000000006060000000007010000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x400000000000450000c0060600000000006060000000070010000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x400000000000450000c0060600000000006067000000000010000 .white)⟩, ⟨⟨(6,1),(5,2),none⟩,some (position 0x400000000000450000c0060600000007006060000000000010000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x400000000000450000c0060600000700006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x40000000000045000000060600c00000006060700000000010000 .white)⟩]) (by decide) (.cons h611 (.cons h612 (.cons h613 (.cons h602 (.cons h614 (.cons h615 .nil))))))

theorem step617 (h616 : Safe .white (position 0x400000000000450000c0060600000000006060700000000010000 .black)) : Safe .white (position 0x454000c0060600000000006060700000000010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(4,6),none⟩,some (position 0x400000000000450000c0060600000000006060700000000010000 .black)⟩]) (by decide) (.cons h616 .nil)

theorem step618  : Safe .white (position 0x40000000000045000000060600c00000706060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step619 (h602 : Safe .white (position 0x400000000000450000c0060600000007006060000000000010000 .white)) (h597 : Safe .white (position 0x400000000000450000c0060670000000006060000000000010000 .white)) (h618 : Safe .white (position 0x40000000000045000000060600c00000706060000000000010000 .white)) : Safe .white (position 0x400000000000450000c0060600000000706060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(5,2),none⟩,some (position 0x400000000000450000c0060600000007006060000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x400000000000450000c0060670000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x40000000000045000000060600c00000706060000000000010000 .white)⟩]) (by decide) (.cons h602 (.cons h597 (.cons h618 .nil)))

theorem step620 (h619 : Safe .white (position 0x400000000000450000c0060600000000706060000000000010000 .black)) : Safe .white (position 0x454000c0060600000000706060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(4,6),none⟩,some (position 0x400000000000450000c0060600000000706060000000000010000 .black)⟩]) (by decide) (.cons h619 .nil)

theorem step621  : Safe .white (position 0x400000000000470000c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step622  : Safe .white (position 0x40000000000045000000067600c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step623 (h602 : Safe .white (position 0x400000000000450000c0060600000007006060000000000010000 .white)) (h614 : Safe .white (position 0x400000000000450000c0060600000700006060000000000010000 .white)) (h604 : Safe .white (position 0x400000000000450700c0060600000000006060000000000010000 .white)) (h621 : Safe .white (position 0x400000000000470000c0060600000000006060000000000010000 .white)) (h622 : Safe .white (position 0x40000000000045000000067600c00000006060000000000010000 .white)) : Safe .white (position 0x400000000000450000c0067600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(5,2),none⟩,some (position 0x400000000000450000c0060600000007006060000000000010000 .white)⟩, ⟨⟨(6,3),(7,2),none⟩,some (position 0x400000000000450000c0060600000700006060000000000010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x400000000000450700c0060600000000006060000000000010000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x400000000000470000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x40000000000045000000067600c00000006060000000000010000 .white)⟩]) (by decide) (.cons h602 (.cons h614 (.cons h604 (.cons h621 (.cons h622 .nil)))))

theorem step624 (h623 : Safe .white (position 0x400000000000450000c0067600000000006060000000000010000 .black)) : Safe .white (position 0x454000c0067600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(4,6),none⟩,some (position 0x400000000000450000c0067600000000006060000000000010000 .black)⟩]) (by decide) (.cons h623 .nil)

theorem step625  : Safe .white (position 0x45400000060600c00007006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step626 (h617 : Safe .white (position 0x454000c0060600000000006060700000000010000 .white)) (h620 : Safe .white (position 0x454000c0060600000000706060000000000010000 .white)) (h607 : Safe .white (position 0x454000c0060670000000006060000000000010000 .white)) (h624 : Safe .white (position 0x454000c0067600000000006060000000000010000 .white)) (h625 : Safe .white (position 0x45400000060600c00007006060000000000010000 .white)) : Safe .white (position 0x454000c0060600000007006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,2),(6,1),none⟩,some (position 0x454000c0060600000000006060700000000010000 .white)⟩, ⟨⟨(5,2),(4,2),none⟩,some (position 0x454000c0060600000000706060000000000010000 .white)⟩, ⟨⟨(5,2),(4,3),none⟩,some (position 0x454000c0060670000000006060000000000010000 .white)⟩, ⟨⟨(5,2),(6,3),none⟩,some (position 0x454000c0067600000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x45400000060600c00007006060000000000010000 .white)⟩]) (by decide) (.cons h617 (.cons h620 (.cons h607 (.cons h624 (.cons h625 .nil)))))

theorem step627 (h626 : Safe .white (position 0x454000c0060600000007006060000000000010000 .black)) : Safe .white (position 0x4c4000c0060600000057006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,some (position 0x454000c0060600000007006060000000000010000 .black)⟩]) (by decide) (.cons h626 .nil)

theorem step628  : Safe .white (position 0x400000000007450000c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step629  : Safe .white (position 0x407000000000450000c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step630  : Safe .white (position 0x470000000000450000c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step631  : Safe .white (position 0x40000000007045000000060600c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step632 (h603 : Safe .white (position 0x400000000000450007c0060600000000006060000000000010000 .white)) (h628 : Safe .white (position 0x400000000007450000c0060600000000006060000000000010000 .white)) (h629 : Safe .white (position 0x407000000000450000c0060600000000006060000000000010000 .white)) (h630 : Safe .white (position 0x470000000000450000c0060600000000006060000000000010000 .white)) (h631 : Safe .white (position 0x40000000007045000000060600c00000006060000000000010000 .white)) : Safe .white (position 0x400000000070450000c0060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(3,4),none⟩,some (position 0x400000000000450007c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x400000000007450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x407000000000450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x470000000000450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x40000000007045000000060600c00000006060000000000010000 .white)⟩]) (by decide) (.cons h603 (.cons h628 (.cons h629 (.cons h630 (.cons h631 .nil)))))

theorem step633 (h632 : Safe .white (position 0x400000000070450000c0060600000000006060000000000010000 .black)) : Safe .white (position 0x4000000000704c0000c0060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,some (position 0x400000000070450000c0060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h632 .nil)

theorem step634  : Safe .white (position 0x4c000740060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step635  : Safe .white (position 0x700004c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step636  : Safe .white (position 0x700000000004c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step637  : Safe .white (position 0x70000000000004c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step638 (h634 : Safe .white (position 0x4c000740060600000050006060000000000010000 .white)) (h635 : Safe .white (position 0x700004c000040060600000050006060000000000010000 .white)) (h636 : Safe .white (position 0x700000000004c000040060600000050006060000000000010000 .white)) (h637 : Safe .white (position 0x70000000000004c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x70004c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x4c000740060600000050006060000000000010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x700004c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x700000000004c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x70000000000004c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h634 (.cons h635 (.cons h636 (.cons h637 .nil))))

theorem step639 (h638 : Safe .white (position 0x70004c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x4000000070004c0000c0060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,some (position 0x70004c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h638 .nil)

theorem step640  : Safe .white (position 0x4000000000000c000000060600700050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step641  : Safe .white (position 0x4000000000700c000000060600400050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step642 (h640 : Safe .white (position 0x4000000000000c000000060600700050006060000000000010000 .white)) (h641 : Safe .white (position 0x4000000000700c000000060600400050006060000000000010000 .white)) : Safe .white (position 0x4000000000000c000700060600400050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x4000000000000c000000060600700050006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x4000000000700c000000060600400050006060000000000010000 .white)⟩]) (by decide) (.cons h640 (.cons h641 .nil))

theorem step643 (h642 : Safe .white (position 0x4000000000000c000700060600400050006060000000000010000 .black)) : Safe .white (position 0x4000000000004c000700060600c00050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,some (position 0x4000000000000c000700060600400050006060000000000010000 .black)⟩]) (by decide) (.cons h642 .nil)

theorem step644 (h633 : Safe .white (position 0x4000000000704c0000c0060600000050006060000000000010000 .white)) (h639 : Safe .white (position 0x4000000070004c0000c0060600000050006060000000000010000 .white)) (h643 : Safe .white (position 0x4000000000004c000700060600c00050006060000000000010000 .white)) : Safe .white (position 0x4000000000004c0007c0060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,5),none⟩,some (position 0x4000000000704c0000c0060600000050006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x4000000070004c0000c0060600000050006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000000004c000700060600c00050006060000000000010000 .white)⟩]) (by decide) (.cons h633 (.cons h639 (.cons h643 .nil)))

theorem step645 (h644 : Safe .white (position 0x4000000000004c0007c0060600000050006060000000000010000 .black)) : Safe .white (position 0x4c4007c0060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(4,6),none⟩,some (position 0x4000000000004c0007c0060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h644 .nil)

theorem step646 (h610 : Safe .white (position 0x4c4000c0060600000050706060000000000010000 .white)) (h627 : Safe .white (position 0x4c4000c0060600000057006060000000000010000 .white)) (h645 : Safe .white (position 0x4c4007c0060600000050006060000000000010000 .white)) : Safe .white (position 0x4c4000c0060670000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x4c4000c0060600000050706060000000000010000 .white)⟩, ⟨⟨(4,3),(5,2),none⟩,some (position 0x4c4000c0060600000057006060000000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x4c4007c0060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h610 (.cons h627 (.cons h645 .nil)))

theorem step647 (h646 : Safe .white (position 0x4c4000c0060670000050006060000000000010000 .black)) : Safe .white (position 0x4c4500c0060670000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x4c4000c0060670000050006060000000000010000 .black)⟩]) (by decide) (.cons h646 .nil)

theorem step648  : Safe .white (position 0x4c000040060600000057006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step649  : Safe .white (position 0x4c000040060700000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step650 (h648 : Safe .white (position 0x4c000040060600000057006060000000000010000 .white)) (h649 : Safe .white (position 0x4c000040060700000050006060000000000010000 .white)) (h634 : Safe .white (position 0x4c000740060600000050006060000000000010000 .white)) : Safe .white (position 0x4c000040060670000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(5,2),none⟩,some (position 0x4c000040060600000057006060000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x4c000040060700000050006060000000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x4c000740060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h648 (.cons h649 (.cons h634 .nil)))

theorem step651 (h650 : Safe .white (position 0x4c000040060670000050006060000000000010000 .black)) : Safe .white (position 0x4c050040060670000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x4c000040060670000050006060000000000010000 .black)⟩]) (by decide) (.cons h650 .nil)

theorem step652  : Safe .white (position 0x4c000700060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step653  : Safe .white (position 0x74c000000060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step654  : Safe .white (position 0x704c000000060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step655  : Safe .white (position 0x7004c000000060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step656 (h652 : Safe .white (position 0x4c000700060600000050006060000000000010000 .white)) (h653 : Safe .white (position 0x74c000000060600000050006060000000000010000 .white)) (h654 : Safe .white (position 0x704c000000060600000050006060000000000010000 .white)) (h655 : Safe .white (position 0x7004c000000060600000050006060000000000010000 .white)) : Safe .white (position 0x4c000070060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,4),(3,4),none⟩,some (position 0x4c000700060600000050006060000000000010000 .white)⟩, ⟨⟨(2,4),(1,5),none⟩,some (position 0x74c000000060600000050006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,5),none⟩,some (position 0x704c000000060600000050006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,5),none⟩,some (position 0x7004c000000060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h652 (.cons h653 (.cons h654 (.cons h655 .nil))))

theorem step657 (h656 : Safe .white (position 0x4c000070060600000050006060000000000010000 .black)) : Safe .white (position 0x4c050070060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x4c000070060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h656 .nil)

theorem step658  : Safe .white (position 0x4c000070060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step659  : Safe .white (position 0x70000000004c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step660 (h658 : Safe .white (position 0x4c000070060600000050006060000000000010000 .white)) (h634 : Safe .white (position 0x4c000740060600000050006060000000000010000 .white)) (h659 : Safe .white (position 0x70000000004c000040060600000050006060000000000010000 .white)) (h636 : Safe .white (position 0x700000000004c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x704c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(2,4),none⟩,some (position 0x4c000070060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0x4c000740060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x70000000004c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x700000000004c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h658 (.cons h634 (.cons h659 (.cons h636 .nil))))

theorem step661 (h660 : Safe .white (position 0x704c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x704c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x704c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h660 .nil)

theorem step662  : Safe .white (position 0x500000000000004c000740060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step663  : Safe .white (position 0x500000000700004c000040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step664  : Safe .white (position 0x500700000000004c000040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step665  : Safe .white (position 0x570000000000004c000040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step666 (h662 : Safe .white (position 0x500000000000004c000740060600000000006060000000000010000 .white)) (h663 : Safe .white (position 0x500000000700004c000040060600000000006060000000000010000 .white)) (h664 : Safe .white (position 0x500700000000004c000040060600000000006060000000000010000 .white)) (h665 : Safe .white (position 0x570000000000004c000040060600000000006060000000000010000 .white)) : Safe .white (position 0x500000000070004c000040060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x500000000000004c000740060600000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x500000000700004c000040060600000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x500700000000004c000040060600000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x570000000000004c000040060600000000006060000000000010000 .white)⟩]) (by decide) (.cons h662 (.cons h663 (.cons h664 (.cons h665 .nil))))

theorem step667 (h666 : Safe .white (position 0x500000000070004c000040060600000000006060000000000010000 .black)) : Safe .white (position 0x70004c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,6),none⟩,some (position 0x500000000070004c000040060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h666 .nil)

theorem step668 (h651 : Safe .white (position 0x4c050040060670000000006060000000000010000 .white)) (h657 : Safe .white (position 0x4c050070060600000000006060000000000010000 .white)) (h661 : Safe .white (position 0x704c050040060600000000006060000000000010000 .white)) (h667 : Safe .white (position 0x70004c050040060600000000006060000000000010000 .white)) : Safe .white (position 0x4c050740060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0x4c050040060670000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,4),none⟩,some (position 0x4c050070060600000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x704c050040060600000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70004c050040060600000000006060000000000010000 .white)⟩]) (by decide) (.cons h651 (.cons h657 (.cons h661 (.cons h667 .nil))))

theorem step669 (h668 : Safe .white (position 0x4c050740060600000000006060000000000010000 .black)) : Safe .white (position 0x4000000000004c0507c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,some (position 0x4c050740060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h668 .nil)

theorem step670  : Safe .white (position 0x4c000040060600007050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step671  : Safe .white (position 0x7c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step672 (h670 : Safe .white (position 0x4c000040060600007050006060000000000010000 .white)) (h671 : Safe .white (position 0x7c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x4c000040760600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,4),(0,3),none⟩,some (position 0x4c000040060600007050006060000000000010000 .white)⟩, ⟨⟨(0,4),(0,5),none⟩,some (position 0x7c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h670 (.cons h671 .nil))

theorem step673 (h672 : Safe .white (position 0x4c000040760600000050006060000000000010000 .black)) : Safe .white (position 0x4c050040760600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x4c000040760600000050006060000000000010000 .black)⟩]) (by decide) (.cons h672 .nil)

theorem step674  : Safe .white (position 0xc000040760600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step675  : Safe .white (position 0xc000047060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step676  : Safe .white (position 0x7000000000c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step677 (h674 : Safe .white (position 0xc000040760600000050006060000000000010000 .white)) (h675 : Safe .white (position 0xc000047060600000050006060000000000010000 .white)) (h676 : Safe .white (position 0x7000000000c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x7c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,5),(0,4),none⟩,some (position 0xc000040760600000050006060000000000010000 .white)⟩, ⟨⟨(0,5),(1,4),none⟩,some (position 0xc000047060600000050006060000000000010000 .white)⟩, ⟨⟨(0,5),(1,6),none⟩,some (position 0x7000000000c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h674 (.cons h675 (.cons h676 .nil)))

theorem step678 (h677 : Safe .white (position 0x7c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x7c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x7c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h677 .nil)

theorem step679  : Safe .white (position 0x704c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step680  : Safe .white (position 0x700000000000000004c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step681  : Safe .white (position 0x70000000000000000004c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step682 (h679 : Safe .white (position 0x704c000040060600000050006060000000000010000 .white)) (h636 : Safe .white (position 0x700000000004c000040060600000050006060000000000010000 .white)) (h680 : Safe .white (position 0x700000000000000004c000040060600000050006060000000000010000 .white)) (h681 : Safe .white (position 0x70000000000000000004c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x70000000004c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(2,5),none⟩,some (position 0x704c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x700000000004c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x700000000000000004c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x70000000000000000004c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h679 (.cons h636 (.cons h680 (.cons h681 .nil))))

theorem step683 (h682 : Safe .white (position 0x70000000004c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x70000000004c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x70000000004c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h682 .nil)

theorem step684 (h673 : Safe .white (position 0x4c050040760600000000006060000000000010000 .white)) (h657 : Safe .white (position 0x4c050070060600000000006060000000000010000 .white)) (h678 : Safe .white (position 0x7c050040060600000000006060000000000010000 .white)) (h661 : Safe .white (position 0x704c050040060600000000006060000000000010000 .white)) (h683 : Safe .white (position 0x70000000004c050040060600000000006060000000000010000 .white)) : Safe .white (position 0x74c050040060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,some (position 0x4c050040760600000000006060000000000010000 .white)⟩, ⟨⟨(1,5),(2,4),none⟩,some (position 0x4c050070060600000000006060000000000010000 .white)⟩, ⟨⟨(1,5),(0,5),none⟩,some (position 0x7c050040060600000000006060000000000010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x704c050040060600000000006060000000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x70000000004c050040060600000000006060000000000010000 .white)⟩]) (by decide) (.cons h673 (.cons h657 (.cons h678 (.cons h661 (.cons h683 .nil)))))

theorem step685 (h684 : Safe .white (position 0x74c050040060600000000006060000000000010000 .black)) : Safe .white (position 0x4000000000074c0500c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,some (position 0x74c050040060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h684 .nil)

theorem step686  : Safe .white (position 0x70004c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step687  : Safe .white (position 0x700000000000000000004c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step688 (h679 : Safe .white (position 0x704c000040060600000050006060000000000010000 .white)) (h686 : Safe .white (position 0x70004c000040060600000050006060000000000010000 .white)) (h659 : Safe .white (position 0x70000000004c000040060600000050006060000000000010000 .white)) (h681 : Safe .white (position 0x70000000000000000004c000040060600000050006060000000000010000 .white)) (h687 : Safe .white (position 0x700000000000000000004c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x700000000004c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x704c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x70004c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x70000000004c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x70000000000000000004c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x700000000000000000004c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h679 (.cons h686 (.cons h659 (.cons h681 (.cons h687 .nil)))))

theorem step689 (h688 : Safe .white (position 0x700000000004c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x700000000004c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x700000000004c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h688 .nil)

theorem step690  : Safe .white (position 0x70000000000000004c000040060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step691 (h659 : Safe .white (position 0x70000000004c000040060600000050006060000000000010000 .white)) (h690 : Safe .white (position 0x70000000000000004c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x700000000000000004c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,7),(2,6),none⟩,some (position 0x70000000004c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(1,7),(0,7),none⟩,some (position 0x70000000000000004c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h659 (.cons h690 .nil))

theorem step692 (h691 : Safe .white (position 0x700000000000000004c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x700000000000000004c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x700000000000000004c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h691 .nil)

theorem step693 (h659 : Safe .white (position 0x70000000004c000040060600000050006060000000000010000 .white)) (h636 : Safe .white (position 0x700000000004c000040060600000050006060000000000010000 .white)) (h687 : Safe .white (position 0x700000000000000000004c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x70000000000000000004c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,7),(2,6),none⟩,some (position 0x70000000004c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(3,7),(3,6),none⟩,some (position 0x700000000004c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(3,7),(4,7),none⟩,some (position 0x700000000000000000004c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h659 (.cons h636 (.cons h687 .nil)))

theorem step694 (h693 : Safe .white (position 0x70000000000000000004c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x70000000000000000004c050040060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,4),(6,2),none⟩,some (position 0x70000000000000000004c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h693 .nil)

end ChessEarlierStrategy
