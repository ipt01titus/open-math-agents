import ChessClockBellmanSearch
import ChessClockBounded
import ChessClockSearchParity

/-! Opening controls and the exact asymmetric cut for the initial board's
finite scalar labels. An all-history safe board has canonical label zero. -/
namespace ChessRootLabelCuts
open OMA.S_wp_first_move_advantage_in_chess ChessClockBellmanSearch ChessClockThreshold
open ChessBoundedSearch ChessClockAttack

theorem zero_iff_test (c : Color) (n : Nat) (p : Position) :
    labels c n p = 0 ↔ ChessClockSearch.test c n p 0 = false := by
  simpa using cut c n p 0 (by decide)

theorem opening : labels .white 8 initial.pos = 0 ∧ labels .black 7 initial.pos = 0 :=
  ⟨(zero_iff_test .white 8 _).mpr ChessClockBounded.opening_controls.1,
   (zero_iff_test .black 7 _).mpr ChessClockBounded.opening_controls.2⟩

theorem exact_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    labels .white 11801 initial.pos = 0 ∧ labels .black 11800 initial.pos = 0 :=
  ChessClockSearchParity.root_iff.trans
    (and_congr (zero_iff_test .white 11801 _).symm (zero_iff_test .black 11800 _).symm)

/-- Thus each position-only non-loss certificate supplies a zero entry for
 the canonical table used in the reduction, independently of previous play. -/
theorem zero_iff_all_histories (c : Color) (p : Position) :
    lower c p = 0 ↔ ∀ g : Game, g.pos = p → Guarantees c (nonloss c) g := by
  have atZero : lower c p = 0 ↔ ¬ Attack c p 0 := by
    simpa using (lower_spec (c := c) (p := p) (k := 0) (by decide))
  rw [atZero]
  constructor
  · intro no g atP
    apply ChessClockDefense.safe_of_not_attack
    intro attacked
    exact no (atP ▸ attacked.mono 0 (Nat.zero_le _))
  · intro safe
    exact (ChessClockRoot.fresh c p 0).mp (safe ⟨p,0,[]⟩ rfl)

#print axioms opening
#print axioms exact_root
#print axioms zero_iff_all_histories
end ChessRootLabelCuts
