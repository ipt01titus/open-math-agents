import ChessEndpointPair
namespace ChessEndpointPublished
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessEndpointTempo ChessChainEndpoint
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def route0 : Route := ⟨⟨(3,7),(3,6),none⟩,⟨(2,1),(3,1),none⟩⟩
theorem route0_valid : works finalGame ⟨(3,0),(2,1),none⟩ route0 = true := by decide +kernel
def route1 : Route := ⟨⟨(3,7),(4,6),none⟩,⟨(2,1),(4,1),none⟩⟩
theorem route1_valid : works finalGame ⟨(3,0),(2,1),none⟩ route1 = true := by decide +kernel
def route2 : Route := ⟨⟨(3,7),(2,6),none⟩,⟨(3,1),(2,1),none⟩⟩
theorem route2_valid : works finalGame ⟨(3,0),(3,1),none⟩ route2 = true := by decide +kernel
def route3 : Route := ⟨⟨(3,7),(4,6),none⟩,⟨(3,1),(4,1),none⟩⟩
theorem route3_valid : works finalGame ⟨(3,0),(3,1),none⟩ route3 = true := by decide +kernel
def route4 : Route := ⟨⟨(3,7),(2,6),none⟩,⟨(4,1),(2,1),none⟩⟩
theorem route4_valid : works finalGame ⟨(3,0),(4,1),none⟩ route4 = true := by decide +kernel
def route5 : Route := ⟨⟨(3,7),(3,6),none⟩,⟨(4,1),(3,1),none⟩⟩
theorem route5_valid : works finalGame ⟨(3,0),(4,1),none⟩ route5 = true := by decide +kernel
def route6 : Route := ⟨⟨(4,7),(4,6),none⟩,⟨(3,1),(4,1),none⟩⟩
theorem route6_valid : works finalGame ⟨(4,0),(3,1),none⟩ route6 = true := by decide +kernel
def route7 : Route := ⟨⟨(4,7),(3,6),none⟩,⟨(4,1),(3,1),none⟩⟩
theorem route7_valid : works finalGame ⟨(4,0),(4,1),none⟩ route7 = true := by decide +kernel
def route8 : Route := ⟨⟨(4,7),(5,6),none⟩,⟨(4,1),(5,1),none⟩⟩
theorem route8_valid : works finalGame ⟨(4,0),(4,1),none⟩ route8 = true := by decide +kernel
def route9 : Route := ⟨⟨(4,7),(4,6),none⟩,⟨(5,1),(4,1),none⟩⟩
theorem route9_valid : works finalGame ⟨(4,0),(5,1),none⟩ route9 = true := by decide +kernel

theorem endpoint (h : covered finalGame [route2,route3]) : Safe .white finalGame ∧ Safe .black finalGame := by
  apply draw_of_cover (s := ⟨(3,0),(3,1),none⟩) rfl (by decide +kernel) (by decide +kernel) _ h
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · exact route2_valid
  · exact route3_valid

theorem initialDraw (side : ChessPawnChain.SideDefences initial ChessChainShort.files)
    (h : covered finalGame [route2,route3]) : type_of% @OMA.S_wp_first_move_advantage_in_chess.main :=
  shortReduction side (endpoint h)

theorem count_moves : (ChessPawnChain.moves finalGame).length = 22 := by decide +kernel
#print axioms endpoint
#print axioms initialDraw
#print axioms count_moves
end ChessEndpointPublished
