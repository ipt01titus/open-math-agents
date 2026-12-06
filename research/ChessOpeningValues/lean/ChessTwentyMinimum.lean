import ChessOpeningValueTable

/-! Information required by a certificate built from individual opening values and the 160 proved pair inequalities. -/
namespace ChessTwentyMinimum
open ChessPawnScores ChessPawnRepairs ChessOpeningValueTable

def Compatible (a : Table) := (∀ u v, a u v ≤ 2) ∧
  ∀ (f : File) (u : Opening), 2 ≤ a u (d f) + a (s f) u

theorem actualCompatible : Compatible actual := by
  constructor
  · intro u v
    classical
    unfold actual points
    split <;> (try split) <;> decide
  · intro f u
    unfold actual
    rw [cell_eq,cell_eq]
    change 2 ≤ points (ChessPairIndex.start (20*u.val+(singleIndex f+1))) + points (slow f u)
    rw [← Nat.add_assoc]
    exact pairBound f u

def column (f : File) : Finset (Opening × Opening) := Finset.univ.image fun u => (u,d f)
theorem columnSize (f : File) : (column f).card = 20 := by
  unfold column
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]; decide

/-- The twenty required upper bounds can all come from one fixed pawn-double reply. -/
theorem twentySuffice {a : Table} (ok : Compatible a) (f : File)
    (known : ∀ p ∈ column f, a p.1 p.2 ≤ 1) : DrawTable a := by
  have black (u : Opening) : a u (d f) ≤ 1 := known (u,d f) (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)
  exact ⟨⟨s f, fun v => by have := ok.2 f v; have := black v; omega⟩,
    fun u => ⟨d f,black u⟩⟩

/-- Any consistent set of at most nineteen exact cell values admits a compatible table with a winning White first move. -/
theorem fewerCannotCertify (cells : Finset (Opening × Opening)) (small : cells.card < 20)
    (a : Table) (ok : Compatible a) : ∃ b : Table, Compatible b ∧
      (∀ p ∈ cells, b p.1 p.2 = a p.1 p.2) ∧ (∃ u, ∀ v, b u v = 2) ∧ ¬ DrawTable b := by
  classical
  have missing : ∃ u : Opening, u ∉ cells.image Prod.fst := by
    by_contra! h
    have eq : cells.image Prod.fst = Finset.univ := Finset.eq_univ_of_forall h
    have size := Finset.card_image_le (s := cells) (f := Prod.fst)
    rw [eq] at size
    change 20 ≤ cells.card at size
    omega
  obtain ⟨r,empty⟩ := missing
  let b : Table := fun u v => if u = r then 2 else a u v
  have above (u v : Opening) : a u v ≤ b u v := by dsimp [b]; split <;> first | exact ok.1 _ _ | exact le_rfl
  have win (v : Opening) : b r v = 2 := by simp [b]
  refine ⟨b,⟨?_,?_⟩,?_,⟨r,win⟩,?_⟩
  · intro u v; dsimp [b]; split <;> first | exact le_rfl | exact ok.1 _ _
  · intro f u; exact (ok.2 f u).trans (Nat.add_le_add (above ..) (above ..))
  · intro p hp
    have ne : p.1 ≠ r := fun eq => empty (Finset.mem_image.mpr ⟨p,hp,eq⟩)
    simp [b,ne]
  · intro draw
    obtain ⟨v,hv⟩ := draw.2 r
    rw [win] at hv; omega

/-- Instantiation on the official theorem, keeping the twenty concrete hypotheses explicit. -/
theorem actualRoot (f : File) (h : ∀ p ∈ column f, actual p.1 p.2 ≤ 1) :
    type_of% @OMA.S_wp_first_move_advantage_in_chess.main :=
  exactRoot.mpr (twentySuffice actualCompatible f h)

#print axioms actualCompatible
#print axioms columnSize
#print axioms twentySuffice
#print axioms fewerCannotCertify
#print axioms actualRoot
end ChessTwentyMinimum
