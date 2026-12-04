import ChessDefenseAdvanceData17
namespace ChessDefenseAdvance17
open OMA.S_wp_first_move_advantage_in_chess ChessDefenseAdvance
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def secondMove : Fin 22 → Move
  | 0 => ⟨(2,2),(3,4),none⟩
  | 1 => ⟨(2,2),(1,4),none⟩
  | 2 => ⟨(2,2),(4,3),none⟩
  | 3 => ⟨(2,2),(0,3),none⟩
  | 4 => ⟨(2,2),(1,0),none⟩
  | 5 => ⟨(6,0),(7,2),none⟩
  | 6 => ⟨(6,0),(5,2),none⟩
  | 7 => ⟨(0,0),(1,0),none⟩
  | 8 => ⟨(7,1),(7,2),none⟩
  | 9 => ⟨(6,1),(6,2),none⟩
  | 10 => ⟨(5,1),(5,2),none⟩
  | 11 => ⟨(4,1),(4,2),none⟩
  | 12 => ⟨(3,1),(3,2),none⟩
  | 13 => ⟨(1,1),(1,2),none⟩
  | 14 => ⟨(0,1),(0,2),none⟩
  | 15 => ⟨(7,1),(7,3),none⟩
  | 16 => ⟨(6,1),(6,3),none⟩
  | 17 => ⟨(5,1),(5,3),none⟩
  | 18 => ⟨(4,1),(4,3),none⟩
  | 19 => ⟨(3,1),(3,3),none⟩
  | 20 => ⟨(1,1),(1,3),none⟩
  | _ => ⟨(0,1),(0,3),none⟩
theorem e00 : Legal (play p2 (secondMove 0)) nf6 ∧
    play (play p2 (secondMove 0)) nf6 = p00 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e01 : Legal (play p2 (secondMove 1)) nf6 ∧
    play (play p2 (secondMove 1)) nf6 = p01 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e02 : Legal (play p2 (secondMove 2)) nf6 ∧
    play (play p2 (secondMove 2)) nf6 = p02 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e03 : Legal (play p2 (secondMove 3)) nf6 ∧
    play (play p2 (secondMove 3)) nf6 = p03 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e04 : Legal (play p2 (secondMove 4)) nf6 ∧
    play (play p2 (secondMove 4)) nf6 = p04 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e05 : Legal (play p2 (secondMove 5)) nf6 ∧
    play (play p2 (secondMove 5)) nf6 = p05 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e06 : Legal (play p2 (secondMove 6)) nf6 ∧
    play (play p2 (secondMove 6)) nf6 = p06 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e07 : Legal (play p2 (secondMove 7)) nf6 ∧
    play (play p2 (secondMove 7)) nf6 = p07 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e08 : Legal (play p2 (secondMove 8)) nf6 ∧
    play (play p2 (secondMove 8)) nf6 = p08 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e09 : Legal (play p2 (secondMove 9)) nf6 ∧
    play (play p2 (secondMove 9)) nf6 = p09 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e10 : Legal (play p2 (secondMove 10)) nf6 ∧
    play (play p2 (secondMove 10)) nf6 = p10 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e11 : Legal (play p2 (secondMove 11)) nf6 ∧
    play (play p2 (secondMove 11)) nf6 = p11 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e12 : Legal (play p2 (secondMove 12)) nf6 ∧
    play (play p2 (secondMove 12)) nf6 = p12 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e13 : Legal (play p2 (secondMove 13)) nf6 ∧
    play (play p2 (secondMove 13)) nf6 = p13 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e14 : Legal (play p2 (secondMove 14)) nf6 ∧
    play (play p2 (secondMove 14)) nf6 = p14 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e15 : Legal (play p2 (secondMove 15)) nf6 ∧
    play (play p2 (secondMove 15)) nf6 = p15 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e16 : Legal (play p2 (secondMove 16)) nf6 ∧
    play (play p2 (secondMove 16)) nf6 = p16 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e17 : Legal (play p2 (secondMove 17)) nf6 ∧
    play (play p2 (secondMove 17)) nf6 = p17 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e18 : Legal (play p2 (secondMove 18)) nf6 ∧
    play (play p2 (secondMove 18)) nf6 = p18 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e19 : Legal (play p2 (secondMove 19)) nf6 ∧
    play (play p2 (secondMove 19)) nf6 = p19 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e20 : Legal (play p2 (secondMove 20)) nf6 ∧
    play (play p2 (secondMove 20)) nf6 = p20 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem e21 : Legal (play p2 (secondMove 21)) nf6 ∧
    play (play p2 (secondMove 21)) nf6 = p21 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem covers {m : Move} (hm : Legal p2 m) : ∃ i, m = secondMove i := by
  have check : (ChessSparseCandidates.candidates p2).all (fun m => !decide (PseudoLegal p2 m) ||
    (List.finRange 22).any (fun i => sameMove m (secondMove i))) = true := by decide
  have passed := List.all_eq_true.mp check m (ChessSparseCandidates.covers hm)
  simp only [hm.1,decide_true,Bool.not_true,Bool.false_or,List.any_eq_true] at passed
  obtain ⟨i,_,hi⟩ := passed
  exact ⟨i,sameMove_eq hi⟩
theorem entry : Legal (play initial.pos (ChessBlackOpeningPolicy.opener 17)) ChessBlackOpeningPolicy.knightOut ∧
    play (play initial.pos (ChessBlackOpeningPolicy.opener 17)) ChessBlackOpeningPolicy.knightOut = p2 := by
  refine ⟨by decide,?_⟩
  apply ChessGuardedLine.eqPosition <;> decide
theorem after_second {m : Move} (hm : Legal p2 m) :
    Legal (play p2 m) nf6 ∧ third (play (play p2 m) nf6) = true := by
  obtain ⟨i,rfl⟩ := covers hm
  fin_cases i
  · exact ⟨e00.1,(congrArg third e00.2).trans c00⟩
  · exact ⟨e01.1,(congrArg third e01.2).trans c01⟩
  · exact ⟨e02.1,(congrArg third e02.2).trans c02⟩
  · exact ⟨e03.1,(congrArg third e03.2).trans c03⟩
  · exact ⟨e04.1,(congrArg third e04.2).trans c04⟩
  · exact ⟨e05.1,(congrArg third e05.2).trans c05⟩
  · exact ⟨e06.1,(congrArg third e06.2).trans c06⟩
  · exact ⟨e07.1,(congrArg third e07.2).trans c07⟩
  · exact ⟨e08.1,(congrArg third e08.2).trans c08⟩
  · exact ⟨e09.1,(congrArg third e09.2).trans c09⟩
  · exact ⟨e10.1,(congrArg third e10.2).trans c10⟩
  · exact ⟨e11.1,(congrArg third e11.2).trans c11⟩
  · exact ⟨e12.1,(congrArg third e12.2).trans c12⟩
  · exact ⟨e13.1,(congrArg third e13.2).trans c13⟩
  · exact ⟨e14.1,(congrArg third e14.2).trans c14⟩
  · exact ⟨e15.1,(congrArg third e15.2).trans c15⟩
  · exact ⟨e16.1,(congrArg third e16.2).trans c16⟩
  · exact ⟨e17.1,(congrArg third e17.2).trans c17⟩
  · exact ⟨e18.1,(congrArg third e18.2).trans c18⟩
  · exact ⟨e19.1,(congrArg third e19.2).trans c19⟩
  · exact ⟨e20.1,(congrArg third e20.2).trans c20⟩
  · exact ⟨e21.1,(congrArg third e21.2).trans c21⟩
theorem branch : Prefix 17 := by
  refine ⟨entry.1,?_⟩
  rw [entry.2]
  exact fun _ hm => after_second hm
#print axioms branch
end ChessDefenseAdvance17
