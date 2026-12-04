import ChessSealedPawns

/-! Three choices of ranks and nine file patterns give 27 sparse pawn barriers.
Each occupied file carries a blocked pair. Occupied files never adjoin, and every
empty file adjoins an occupied one. These two properties forbid pawn captures
and protect the empty gates against either king. -/
namespace ChessSparseWalls
open OMA.S_wp_first_move_advantage_in_chess ChessSealedPawns

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev Pattern := Fin 9
abbrev Level := Fin 3

def masks : Array (List Nat) := #[
  [0,3,6],[1,3,6],[1,4,6],[1,4,7],
  [0,2,4,6],[0,2,4,7],[0,2,5,7],[0,3,5,7],[1,3,5,7]]

def selected (pat : Pattern) (f : Fin 8) := masks[pat.val]!.contains f.val
def neighbour (pat : Pattern) (f : Fin 8) : Fin 8 :=
  if f.val > 0 && selected pat (f-1) then f-1 else f+1

private def adj (i j : Fin 8) : Prop := ((i.val : ℤ) - j.val).natAbs = 1
private instance (i j : Fin 8) : Decidable (adj i j) := by unfold adj; infer_instance

private theorem separated : ∀ pat i j, selected pat i = true → adj i j → selected pat j = false := by decide
private theorem guarding : ∀ pat i, selected pat i = false →
    selected pat (neighbour pat i) = true ∧ adj (neighbour pat i) i := by decide

def low (level : Level) := level.val + 2
private theorem bounds (l : Level) : 2 ≤ low l ∧ low l ≤ 4 := by unfold low; have := l.isLt; omega

def grid (pat : Pattern) (l : Level) (s : Square) : Option Piece :=
  if selected pat s.1 then
    if s.2.val = low l then some ⟨.white,.pawn⟩
    else if s.2.val = low l+1 then some ⟨.black,.pawn⟩ else none
  else none

def shape (pat : Pattern) (l : Level) : Shape where
  room := fun c s => match c with
    | .white => decide (s.2.val < low l)
    | .black => decide (low l+1 < s.2.val)
  pawn := grid pat l
  shield := fun c t => (neighbour pat t.1, ⟨if c = .white then low l+1 else low l,
    by have h := bounds l; split <;> omega⟩)

private theorem whiteAt (pat : Pattern) (l : Level) (s : Square) :
    (shape pat l).pawn s = some ⟨.white,.pawn⟩ ↔ selected pat s.1 = true ∧ s.2.val = low l := by
  by_cases f : selected pat s.1 = true <;> by_cases w : s.2.val = low l <;>
    by_cases b : s.2.val = low l+1 <;> simp [shape,grid,f,w,b]

private theorem blackAt (pat : Pattern) (l : Level) (s : Square) :
    (shape pat l).pawn s = some ⟨.black,.pawn⟩ ↔ selected pat s.1 = true ∧ s.2.val = low l+1 := by
  by_cases f : selected pat s.1 = true <;> by_cases w : s.2.val = low l <;>
    by_cases b : s.2.val = low l+1 <;> simp [shape,grid,f,w,b]

private theorem geometry : ∀ a t : Square, KingStep a t →
    t.2.val ≤ a.2.val+1 ∧ a.2.val ≤ t.2.val+1 := by unfold KingStep; decide

instance correct (pat : Pattern) (l : Level) : Correct (shape pat l) where
  terrain_pawn := by
    intro s pc h
    change grid pat l s = some pc at h
    unfold grid at h
    split at h
    · split at h
      · cases h; rfl
      · split at h <;> cases h; rfl
    · contradiction
  center := by
    intro c s h
    cases c with
    | white =>
      have z := ((whiteAt _ _ _).mp h).2
      simp only [shape,decide_eq_true_eq]; omega
    | black =>
      have z := ((blackAt _ _ _).mp h).2
      simp only [shape,decide_eq_true_eq]; omega
  remote := by
    intro c s t atT atS close
    have d := geometry _ _ close
    cases c <;> simp only [shape,Color.other,decide_eq_true_eq] at atT atS <;> omega
  pawn_far := by
    intro c s t atT pa diag
    have rank := diag.2
    cases c with
    | white =>
      have z := ((blackAt _ _ _).mp pa).2
      simp only [shape,decide_eq_true_eq] at atT
      simp only [Color.other,rankOf,forward] at rank
      omega
    | black =>
      have z := ((whiteAt _ _ _).mp pa).2
      simp only [shape,decide_eq_true_eq] at atT
      simp only [Color.other,rankOf,forward] at rank
      omega
  forward_block := by
    intro c a t h f rank
    have eq : t.1 = a.1 := by apply Fin.ext; unfold fileOf at f; omega
    cases c with
    | white =>
      obtain ⟨mask,z⟩ := (whiteAt _ _ _).mp h
      apply (blackAt _ _ _).mpr
      exact ⟨eq ▸ mask,by simp only [rankOf,forward] at rank; omega⟩
    | black =>
      obtain ⟨mask,z⟩ := (blackAt _ _ _).mp h
      apply (whiteAt _ _ _).mpr
      exact ⟨eq ▸ mask,by simp only [rankOf,forward] at rank; omega⟩
  off_start := by
    intro c a h bad
    have bound := bounds l
    cases c with
    | white =>
      have z := ((whiteAt _ _ _).mp h).2
      have e : a.2.val = 1 := congrArg Fin.val bad
      omega
    | black =>
      have z := ((blackAt _ _ _).mp h).2
      have e : a.2.val = 6 := congrArg Fin.val bad
      omega
  no_pawn_capture := by
    intro c a t pa diag
    have dist : adj a.1 t.1 := diag.1
    have rank := diag.2
    cases c with
    | white =>
      obtain ⟨mask,z⟩ := (whiteAt _ _ _).mp pa
      have gap := separated _ _ _ mask dist
      simp only [Color.other,shape,decide_eq_true_eq] at ⊢
      simp only [rankOf,forward] at rank
      exact ⟨by omega,by omega,fun h => by simp [grid,gap] at h⟩
    | black =>
      obtain ⟨mask,z⟩ := (blackAt _ _ _).mp pa
      have gap := separated _ _ _ mask dist
      simp only [Color.other,shape,decide_eq_true_eq] at ⊢
      simp only [rankOf,forward] at rank
      exact ⟨by omega,by omega,fun h => by simp [grid,gap] at h⟩
  barrier := by
    intro c a t inside step outside
    have dist := geometry _ _ step
    cases c with
    | white =>
      simp only [shape,decide_eq_true_eq] at inside outside
      have row : t.2.val = low l := by omega
      by_cases marked : selected pat t.1 = true
      · exact Or.inl ((whiteAt _ _ _).mpr ⟨marked,row⟩)
      · have guard' := guarding pat t.1 (Bool.eq_false_iff.mpr marked)
        apply Or.inr
        refine ⟨(blackAt _ _ _).mpr ⟨guard'.1,by rfl⟩,⟨guard'.2,?_⟩,?_⟩
        · simp only [shape,Color.other,rankOf,forward,if_true]; omega
        · intro eq
          have e := congrArg (fun s : Square => s.2.val) eq
          simp only [shape,if_true] at e
          omega
    | black =>
      simp only [shape,decide_eq_true_eq] at inside outside
      have row : t.2.val = low l+1 := by omega
      by_cases marked : selected pat t.1 = true
      · exact Or.inl ((blackAt _ _ _).mpr ⟨marked,row⟩)
      · have guard' := guarding pat t.1 (Bool.eq_false_iff.mpr marked)
        apply Or.inr
        refine ⟨(whiteAt _ _ _).mpr ⟨guard'.1,by rfl⟩,⟨guard'.2,?_⟩,?_⟩
        · simp only [shape,Color.other,rankOf,forward,reduceCtorEq,if_false]; omega
        · intro eq
          have e := congrArg (fun s : Square => s.2.val) eq
          simp only [shape,reduceCtorEq,if_false] at e
          omega
  disjoint := by intro s hb hw; simp only [shape,decide_eq_true_eq] at hb hw; omega

theorem dead (pat : Pattern) (l : Level) {p : Position} (h : Sealed (shape pat l) p) : Dead p :=
  ChessSealedPawns.dead h

def sample (pat : Pattern) (l : Level) : Position :=
  ⟨ChessSealedPawns.board (shape pat l) (4,0) (4,7),.white,fun _ => false,fun _ => false,none⟩

theorem sampled (pat : Pattern) (l : Level) : Sealed (shape pat l) (sample pat l) := by
  have b := bounds l
  exact ⟨(4,0),(4,7),by simp [shape]; omega,by simp [shape]; omega,rfl,rfl⟩

theorem eight_pieces : ChessCaptureHistory.material (sample 0 1).board = 8 := by decide
theorem ten_pieces : ChessCaptureHistory.material (sample 4 1).board = 10 := by decide
theorem eight_piece_draw : Dead (sample 0 1) := dead _ _ (sampled _ _)
theorem ten_piece_draw : Dead (sample 4 1) := dead _ _ (sampled _ _)

#print axioms correct
#print axioms dead
#print axioms eight_piece_draw
#print axioms ten_piece_draw
end ChessSparseWalls
