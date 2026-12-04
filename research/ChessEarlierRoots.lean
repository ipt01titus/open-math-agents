import ChessBranchRoots

/-! The previous Black turn after 25.h4. The official position still records
the passed square h3. All nine replies are tested against that position. -/
namespace ChessEarlierRoots
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBareStrategy ChessBranchRoots
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem incoming_ep : p49.enPassant = some (7,2) := rfl

theorem rootC4 : play p49 moveC4 = (position 0x700000000000000c0000cc400000060600c00000006060000000005410000 .white) :=
  posEq_sound (by decide)

theorem rootKf8 : play p49 moveKf8 = (position 0x7000000000000000c0000cc4000c0060600000000006060000000005410000 .white) :=
  posEq_sound (by decide)

theorem rootKd8 : play p49 moveKd8 = (position 0x70000000000000c0000cc4000c0060600000000006060000000005410000 .white) :=
  posEq_sound (by decide)

theorem rootKd7 : play p49 moveKd7 = (position 0x700000c0000cc4000c0060600000000006060000000005410000 .white) :=
  posEq_sound (by decide)

theorem rootFxg5 : play p49 moveFxg5 = (position 0x70000000000000000000ccc000c0060600000000006060000000005410000 .white) :=
  posEq_sound (by decide)

theorem rootKf7 : play p49 moveKf7 = (position 0x70000000c0000cc4000c0060600000000006060000000005410000 .white) :=
  posEq_sound (by decide)

theorem rootKe7 : play p49 moveKe7 = (position 0x7000000c0000cc4000c0060600000000006060000000005410000 .white) :=
  posEq_sound (by decide)

theorem rootF5 : play p49 m52 = (position 0x70000000000000000000cc4c00c0060600000000006060000000005410000 .white) :=
  posEq_sound (by decide)

/-- The nine Black replies suffice for unbounded nonloss after 25.h4. -/
theorem assemble (hA5 : Safe .white p50)
    (hC4 : Safe .white (play p49 moveC4))
    (hKf8 : Safe .white (play p49 moveKf8))
    (hKd8 : Safe .white (play p49 moveKd8))
    (hKd7 : Safe .white (play p49 moveKd7))
    (hFxg5 : Safe .white (play p49 moveFxg5))
    (hKf7 : Safe .white (play p49 moveKf7))
    (hKe7 : Safe .white (play p49 moveKe7))
    (hF5 : Safe .white (play p49 m52))
    : Safe .white p49 :=
  node_sound
    (es := [⟨m50,some p50⟩,
      ⟨moveC4,some (play p49 moveC4)⟩,
      ⟨moveKf8,some (play p49 moveKf8)⟩,
      ⟨moveKd8,some (play p49 moveKd8)⟩,
      ⟨moveKd7,some (play p49 moveKd7)⟩,
      ⟨moveFxg5,some (play p49 moveFxg5)⟩,
      ⟨moveKf7,some (play p49 moveKf7)⟩,
      ⟨moveKe7,some (play p49 moveKe7)⟩,
      ⟨m52,some (play p49 m52)⟩])
    (by decide)
    (.cons hA5 (.cons hC4 (.cons hKf8 (.cons hKd8 (.cons hKd7 (.cons hFxg5 (.cons hKf7 (.cons hKe7 (.cons hF5 .nil)))))))))
    
theorem before_h4 (safe : Safe .white p49) : Safe .white p48 :=
  node_sound (es := [⟨m49,some p49⟩]) (by decide) (.cons safe .nil)

#print axioms assemble
#print axioms before_h4
end ChessEarlierRoots
