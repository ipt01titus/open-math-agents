import ChessMasterGiriBoards

namespace ChessMasterGiri
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private def q83 := ChessDefenseAdvance.packed 0x70000000c0090cccbc00c00005000060000066060306100060900000030000 .white false false false false none
private def ann83 : Game := ⟨q83,11,p83 :: g83.earlier⟩
private theorem next83 : g83.next ⟨(3,7),(3,1),none⟩ = ann83 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
private theorem repeat83 : Repeated 3 ann83 := by
  refine ⟨[q83,q83,q83],?_,rfl,?_⟩
  · exact (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))))))))
  · intro q h; simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; subst q; exact ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
theorem claim83 : CanClaimDraw g83 := .inr (.inr ⟨⟨(3,7),(3,1),none⟩,by decide,.inl (next83 ▸ repeat83)⟩)
theorem draw83 : Guarantees .black (fun o => o = .draw) g83 :=
  force_claim (m := ⟨(3,7),(3,1),none⟩) rfl (by decide) claim83
#print axioms draw83
private theorem repeat84 : Repeated 3 g84 := by
  refine ⟨[p84,p84,p84],?_,rfl,?_⟩
  · exact (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))))))))
  · intro q h; simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; subst q; exact ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
theorem claim84 : CanClaimDraw g84 := .inl repeat84
theorem draw84 : Guarantees .white (fun o => o = .draw) g84 :=
  force_claim (m := ⟨(4,4),(5,6),none⟩) rfl (by decide) claim84
#print axioms draw84
end ChessMasterGiri
