import ChessMasterWeiBoards

namespace ChessMasterWei
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private def q208 := ChessDefenseAdvance.packed 0xa007c00060009000000000000001002000000000000000000000000000 .black false false false false none
private def ann208 : Game := ⟨q208,32,p208 :: g208.earlier⟩
private theorem next208 : g208.next ⟨(3,2),(3,3),none⟩ = ann208 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
private theorem repeat208 : Repeated 3 ann208 := by
  refine ⟨[q208,q208,q208],?_,rfl,?_⟩
  · exact (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))))))))
  · intro q h; simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; subst q; exact ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
theorem claim208 : CanClaimDraw g208 := .inr (.inr ⟨⟨(3,2),(3,3),none⟩,by decide,.inl (next208 ▸ repeat208)⟩)
theorem draw208 : Guarantees .white (fun o => o = .draw) g208 :=
  force_claim (m := ⟨(3,2),(3,3),none⟩) rfl (by decide) claim208
#print axioms draw208
private def q210 := ChessDefenseAdvance.packed 0xa000c00060079000000000000001000000000020000000000000000000 .black false false false false none
private def ann210 : Game := ⟨q210,34,p210 :: g210.earlier⟩
private theorem next210 : g210.next ⟨(2,2),(3,2),none⟩ = ann210 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
private theorem repeat210 : Repeated 3 ann210 := by
  refine ⟨[q210,q210,q210],?_,rfl,?_⟩
  · exact (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))))))))
  · intro q h; simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; subst q; exact ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
theorem claim210 : CanClaimDraw g210 := .inr (.inr ⟨⟨(2,2),(3,2),none⟩,by decide,.inl (next210 ▸ repeat210)⟩)
theorem draw210 : Guarantees .white (fun o => o = .draw) g210 :=
  force_claim (m := ⟨(2,2),(3,2),none⟩) rfl (by decide) claim210
#print axioms draw210
private def q214 := ChessDefenseAdvance.packed 0xa000c00060079000000000000001000000000020000000000000000000 .black false false false false none
private def ann214 : Game := ⟨q214,38,p214 :: g214.earlier⟩
private theorem next214 : g214.next ⟨(2,2),(3,2),none⟩ = ann214 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
private theorem repeat214 : Repeated 3 ann214 := by
  refine ⟨[q214,q214,q214],?_,rfl,?_⟩
  · exact (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))))))))))))
  · intro q h; simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; subst q; exact ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
theorem claim214 : CanClaimDraw g214 := .inr (.inr ⟨⟨(2,2),(3,2),none⟩,by decide,.inl (next214 ▸ repeat214)⟩)
theorem draw214 : Guarantees .white (fun o => o = .draw) g214 :=
  force_claim (m := ⟨(2,2),(3,2),none⟩) rfl (by decide) claim214
#print axioms draw214
private theorem repeat216 : Repeated 3 g216 := by
  refine ⟨[p216,p216,p216],?_,rfl,?_⟩
  · exact (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))))))))))))
  · intro q h; simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; subst q; exact ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
theorem claim216 : CanClaimDraw g216 := .inl repeat216
theorem draw216 : Guarantees .white (fun o => o = .draw) g216 :=
  force_claim (m := ⟨(6,3),(7,4),none⟩) rfl (by decide) claim216
#print axioms draw216
end ChessMasterWei
