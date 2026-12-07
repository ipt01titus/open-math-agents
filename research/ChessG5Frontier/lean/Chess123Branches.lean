import ChessDecisiveWidth

namespace Chess123Branches
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRepairs ChessDecisivePrefixes ChessDecisiveWidth
open scoped BigOperators

/-- The first black moves label disjoint four-ply opening histories. -/
theorem label_injective : Function.Injective (fun f : File => blackMove (d f)) := by
  unfold Function.Injective
  decide +kernel

def Valid (f : File) (w : Opening × Move × List Move) : Prop :=
  Legal (cell w.1 (d f)).pos w.2.1 ∧ w.2.2.Nodup ∧
    (∀ r ∈ w.2.2, Legal ((cell w.1 (d f)).next w.2.1).pos r) ∧
    ∀ r, Legal ((cell w.1 (d f)).next w.2.1).pos r → WhiteWins (((cell w.1 (d f)).next w.2.1).next r)

/-- At least 123 distinct four-ply histories, in eight whole reply blocks,
    would be White wins if either player could force a win at the root. -/
theorem count (decisive : ¬ (type_of% @OMA.S_wp_first_move_advantage_in_chess.main)) :
    ∃ blocks : File → Opening × Move × List Move,
      (∀ f, Valid f (blocks f)) ∧ 123 ≤ ∑ f : File, (blocks f).2.2.length := by
  classical
  have each (f : File) : ∃ w : Opening × Move × List Move,
      Valid f w ∧ minimum f ≤ w.2.2.length := by
    obtain ⟨i,m,l,all⟩ := decisivePrefix decisive f
    obtain ⟨rs,len,unique,legal⟩ := width f i m l
    exact ⟨(i,m,rs),⟨l,unique,legal,all⟩,len⟩
  choose blocks valid len using each
  refine ⟨blocks,valid,?_⟩
  have total : (∑ f : File, minimum f) = 123 := by decide +kernel
  rw [← total]
  exact Finset.sum_le_sum (fun f _ => len f)

#print axioms label_injective
#print axioms count
end Chess123Branches
