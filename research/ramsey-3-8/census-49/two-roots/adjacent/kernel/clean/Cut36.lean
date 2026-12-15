import FillPair
import NoRegular

/-! No 36-edge certificates are needed for RootCount.remaining. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

theorem no97 (small : Below36) (four : Four)
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (m : G.edgeFinset.card = 97) :
    False := by
  obtain ⟨u,w,l⟩ := extract_loss ht hi m
  have li := lights small ht hi (k:=12) m (Or.inl rfl)
  have ex := pivots four ht hi (.inl m) (fun h => by omega)
  obtain ⟨pair,none⟩ := separated ht hi l li ex
  obtain ⟨H,dec,tri,free,reg⟩ := fill ht hi l pair none
  exact no98 small four tri free reg

theorem restore (small : Below36) (four : Four) : Three := by
  intro V I fv dv fi di D dec y M n num tri free lb ub dy mn mx seed maximal sizes column
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  by_cases le : K.edgeFinset.card ≤ 35
  · exact small V I D y M n num tri free lb ub dy mn mx
      ⟨seed.1,seed.2.1,seed.2.2.1,le⟩ maximal sizes column
  have edge : K.edgeFinset.card ≤ 36 := seed.2.2.2.1
  have m := (seed.2.2.2.2 (show K.edgeFinset.card = 36 by omega)).1
  by_contra no
  have lim : TwoContacts.Limit D M := by
    intro J S st miss
    by_contra! h
    exact no ⟨J,S,st,miss,h⟩
  obtain ⟨H,inst,ht,hi,e⟩ := assemble D M n num tri free (fun i => (maximal i).1) lim
  apply no97 small four ht hi
  simpa [m,sizes m.ge,num] using e

theorem remaining (small : Below36) (four : Four) : classicalRamsey 3 8 = 28 :=
  RootCount.remaining (restore small four) four

theorem step (small : Below36) (four : Four) :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3.H1 :=
  RootCount.step (restore small four) four

#print axioms no97
#print axioms restore
#print axioms remaining
#print axioms step
end CleanRoot
