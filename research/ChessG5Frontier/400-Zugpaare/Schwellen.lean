import ChessPolicyRows
namespace ChessPolicyRange
open OMA.S_wp_first_move_advantage_in_chess ChessOpeningValueTable ChessTwentyMinimum
open ChessPawnRepairs ChessPolicyObstruction ChessPolicyCount ChessPolicyRows ChessRestart
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

private def block (p : File × Opening) : List Cell := [(p.2,d p.1),(s p.1,p.2)]
private def witnessPairs : List (File × Opening) := [(0,0), (0,2), (0,3), (0,4), (1,0), (0,6), (2,0), (0,8), (3,0), (0,10), (4,0), (0,12), (5,0), (0,14), (0,15), (0,16), (6,0), (0,18), (7,0), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (1,3), (2,3), (3,3), (4,3), (5,3), (6,3), (7,3), (1,4), (1,6), (2,4), (1,8), (3,4), (1,10), (4,4), (1,12), (5,4), (1,14), (1,15), (1,16), (6,4), (1,18), (7,4), (2,6), (2,8), (3,6), (2,10), (4,6), (2,12), (5,6), (2,14), (2,15), (2,16), (6,6), (2,18), (7,6), (3,8), (3,10), (4,8), (3,12), (5,8), (3,14), (3,15), (3,16), (6,8), (3,18), (7,8), (4,10), (4,12), (5,10), (4,14), (4,15), (4,16), (6,10), (4,18), (7,10), (5,12), (5,14), (5,15), (5,16), (6,12), (5,18), (7,12), (6,14), (7,14), (6,15), (7,15), (6,16), (6,18), (7,16), (7,18)]

theorem floor96 (a : Table) (ok : Compatible a) : 96 ≤ (safeCells a).card := by
  classical
  have uniq : (witnessPairs.map block).flatten.Nodup := by decide +kernel
  have enough := countBlocks (witnessPairs.map block) (safeCells a) uniq (by
    intro l hl
    obtain ⟨⟨f,u⟩,_,rfl⟩ := List.mem_map.mp hl
    have pair := ok.2 f u
    by_cases h : 1 ≤ a u (d f)
    · exact ⟨(u,d f),by simp [block],Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    · exact ⟨(s f,u),by simp [block],Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change 1 ≤ a (s f) u; omega⟩⟩)
  exact enough

theorem blackCeiling (w : ChessOpeningObligations.Wins .black initial) :
    (safeCells actual).card ≤ 380 := by
  classical
  obtain ⟨π,_,wins⟩ := possibleBlackPolicy w
  let edge : Opening → Cell := fun u => (u,π u)
  have inj : Function.Injective edge := fun _ _ eq => congrArg Prod.fst eq
  have sub : Finset.univ.image edge ⊆ (safeCells actual)ᶜ := by
    intro p hp
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    apply Finset.mem_compl.mpr
    intro good
    have lower : 1 ≤ actual u (π u) := (Finset.mem_filter.mp good).2
    have bad : actual u (π u) = 0 := (ChessPawnScores.pointsMeaning _).2.2.mpr (wins u)
    omega
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Finset.card_compl] at le
  have left : Fintype.card Opening = 20 := by decide
  have right : Fintype.card Cell = 400 := by decide
  rw [left,right] at le
  omega

theorem whiteSafeIfLarge (n : 380 < (safeCells actual).card) : Safe .white initial := by
  by_contra lose
  exact (Nat.not_le_of_lt n) (blackCeiling ((ChessOutcomeDuality.win_iff (c := .white)).mpr lose))

#print axioms floor96
#print axioms blackCeiling
#print axioms whiteSafeIfLarge
end ChessPolicyRange
