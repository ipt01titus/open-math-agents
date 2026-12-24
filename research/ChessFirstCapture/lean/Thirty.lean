import Frontier
import ChessBlockBudget

/-! A sequence of capture tests with a strict boundary and no cutoff on pawn moves.
The material and validity lemmas are the ones used by the reset calculation. -/
namespace FirstCapture
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch
open BlockCount.ChessCaptureHistory BlockCount.ChessKingsPersist

def Unmated (d : Color) (g : Game) := g.pos.turn = d → ¬ Checkmate g.pos

def stages (d : Color) : Nat → Game → Prop
  | 0 => Unmated d
  | n+1 => Through d (stages d n)

theorem transport {d : Color} {A B I : Game → Prop} {g : Game}
    (keep : ∀ g m, I g → Legal g.pos m → ¬ capture g.pos m → I (g.next m))
    (cross : ∀ g m, I g → Legal g.pos m → capture g.pos m → A (g.next m) → B (g.next m))
    (h : Through d A g) (i : I g) : Through d B g := by
  induction h with
  | ended e n => exact .ended e n
  | claim live t c => exact .claim live t c
  | move m live t l cap _ ih =>
    exact .move m live t l (fun c => cross _ m i l c (cap c))
      (fun q => ih q (keep _ m i l q))
  | reply live t cap _ ih =>
    exact .reply live t (fun m l c => cross _ m i l c (cap m l c))
      (fun m l q => ih m l q (keep _ m i l q))

theorem stage_one (d : Color) : stages d 1 initial := by
  rw [stages, stages]
  exact transport (I := fun _ => True) (fun _ _ h _ _ => h)
    (fun _ _ _ _ _ e => escape_safe e) (capture_frontier d) trivial

def within (n : Nat) (g : Game) :=
  Valid g.pos ∧ material g.pos.board ≤ (n : ℤ) + 2

theorem keep_count (n : Nat) (g : Game) (m : Move) (i : within n g)
    (l : Legal g.pos m) (_ : ¬ capture g.pos m) : within n (g.next m) := by
  refine ⟨next_valid i.1 l,?_⟩
  change material (play g.pos m).board ≤ _
  have := material_move l
  have := occ_nonnegative (g.pos.board m.dst)
  have := i.2
  omega

theorem drop_count (n : Nat) (g : Game) (m : Move) (i : within (n+1) g)
    (l : Legal g.pos m) (c : capture g.pos m) : within n (g.next m) := by
  refine ⟨next_valid i.1 l,?_⟩
  change material (play g.pos m).board ≤ _
  have b := i.2
  rcases c with h|⟨a,f⟩
  · have := material_move l
    have := occ_pos h
    omega
  · have := BlockCount.ChessPawnCaptureCost.diagonal_material i.1 l a f
    omega

theorem exact_at (d : Color) (n : Nat) (g : Game) (i : within n g) :
    stages d n g ↔ Guarantees d (nonloss d) g := by
  induction n generalizing g with
  | zero =>
    have dead := dead_of_material_le_two i.1 (by simpa using i.2)
    have safe : ¬ Checkmate g.pos := fun h => dead ⟨_,.refl,h⟩
    exact ⟨fun _ => .ended (.inr ⟨safe,rfl,.inr (.inl dead)⟩) (draw d),
      fun _ _ => safe⟩
  | succ n ih =>
    rw [stages, ← splice]
    constructor
    · exact fun h => transport (keep_count (n+1))
        (fun a m j l c => (ih _ (drop_count n a m j l c)).mp) h i
    · exact fun h => transport (keep_count (n+1))
        (fun a m j l c => (ih _ (drop_count n a m j l c)).mpr) h i

theorem exact_thirty : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    ∀ d, stages d 30 initial := by
  have i : within 30 initial := ⟨initial_valid,by decide +kernel⟩
  simp only [fun d => exact_at d 30 initial i]
  constructor
  · rintro ⟨w,b⟩ d
    cases d
    · exact w
    · exact b
  · intro h
    exact ⟨h .white,h .black⟩

#print axioms stage_one
#print axioms exact_at
#print axioms exact_thirty
end FirstCapture
