import ChessBareBoard
import ChessPawnRoomFrontier

/-! The seven continuations of 26.a4, with board identity checked against
the full official position, including side to move and special rights. -/
namespace ChessBranchRoots
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def moveC4 : Move := (⟨(2,4),(2,3),none⟩ : Move)
theorem rootC4 : play p51 moveC4 = (position 0x700000000000000c00000c400000c60600c06000006000000000005410000 .white) :=
  posEq_sound (by decide)

def moveKf8 : Move := (⟨(4,7),(5,7),none⟩ : Move)
theorem rootKf8 : play p51 moveKf8 = (position 0x7000000000000000c00000c4000c0c60600006000006000000000005410000 .white) :=
  posEq_sound (by decide)

def moveKd8 : Move := (⟨(4,7),(3,7),none⟩ : Move)
theorem rootKd8 : play p51 moveKd8 = (position 0x70000000000000c00000c4000c0c60600006000006000000000005410000 .white) :=
  posEq_sound (by decide)

def moveKd7 : Move := (⟨(4,7),(3,6),none⟩ : Move)
theorem rootKd7 : play p51 moveKd7 = (position 0x700000c00000c4000c0c60600006000006000000000005410000 .white) :=
  posEq_sound (by decide)

def moveFxg5 : Move := (⟨(5,5),(6,4),none⟩ : Move)
theorem rootFxg5 : play p51 moveFxg5 = (position 0x700000000000000000000cc000c0c60600006000006000000000005410000 .white) :=
  posEq_sound (by decide)

def moveKf7 : Move := (⟨(4,7),(5,6),none⟩ : Move)
theorem rootKf7 : play p51 moveKf7 = (position 0x70000000c00000c4000c0c60600006000006000000000005410000 .white) :=
  posEq_sound (by decide)

def moveKe7 : Move := (⟨(4,7),(4,6),none⟩ : Move)
theorem rootKe7 : play p51 moveKe7 = (position 0x7000000c00000c4000c0c60600006000006000000000005410000 .white) :=
  posEq_sound (by decide)

theorem f5 : Safe .white (play p51 m52) := by
  rw [show play p51 m52 = p52 from posEq_sound (by decide)]
  exact ChessPawnRoomEntry.route_nonloss ChessPawnRoomEntry.forced_entry

/-- All seven remaining reply certificates together with the previously proved
26...f5 close the position for all game histories at this board. -/
theorem assemble
    (hC4 : Safe .white (play p51 moveC4))
    (hKf8 : Safe .white (play p51 moveKf8))
    (hKd8 : Safe .white (play p51 moveKd8))
    (hKd7 : Safe .white (play p51 moveKd7))
    (hFxg5 : Safe .white (play p51 moveFxg5))
    (hKf7 : Safe .white (play p51 moveKf7))
    (hKe7 : Safe .white (play p51 moveKe7))
    : Safe .white p51 :=
  node_sound
    (es := [⟨m52,some (play p51 m52)⟩,
      ⟨moveC4,some (play p51 moveC4)⟩,
      ⟨moveKf8,some (play p51 moveKf8)⟩,
      ⟨moveKd8,some (play p51 moveKd8)⟩,
      ⟨moveKd7,some (play p51 moveKd7)⟩,
      ⟨moveFxg5,some (play p51 moveFxg5)⟩,
      ⟨moveKf7,some (play p51 moveKf7)⟩,
      ⟨moveKe7,some (play p51 moveKe7)⟩])
    (by decide)
    (.cons f5 (.cons hC4 (.cons hKf8 (.cons hKd8 (.cons hKd7 (.cons hFxg5 (.cons hKf7 (.cons hKe7 .nil))))))))

theorem before_a4 (safe : Safe .white p51) : Safe .white p50 :=
  node_sound (es := [⟨m51,some p51⟩]) (by decide) (.cons safe .nil)

#print axioms assemble
#print axioms before_a4
end ChessBranchRoots
