import ChessRestart

namespace ChessRootRestarts
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessHistoryDominance

/-- Play n plies under the full draw rules, testing P only at the frontier. -/
def Prefix (c : Color) (P : Game → Prop) : Nat → Game → Prop
  | 0,g => P g
  | n+1,g => Step c (Prefix c P n) g

private theorem from_safe {c P g} (n : Nat) (leaf : ∀ z, Safe c z → P z)
    (safe : Safe c g) : Prefix c P n g := by
  induction n generalizing g with
  | zero => exact leaf g safe
  | succ n ih => exact (unfold_safe safe).map (fun _ h => ih h)

private theorem embed {c P S k n g} (h : Prefix c P n g)
    (f : ∀ z, P z → To c S k z) : To c S (k+n) g := by
  induction n generalizing g with
  | zero => exact f _ h
  | succ n ih => exact .inr (h.map (fun _ p => ih p))

def Again (g : Game) := g = initial

theorem jump {c h} (same : h.pos = initial.pos) : Stop c Again h := by
  right
  refine ⟨initial,rfl,?_⟩
  have d := dominates_fresh h
  change Dominates h ⟨h.pos,0,[]⟩ at d
  rw [same] at d
  exact d

theorem root_equiv (c : Color) (n k : Nat) (P : Game → Prop)
    (accept : ∀ g, Safe c g → P g) (route : ∀ g, P g → To c (Stop c Again) k g) :
    Safe c initial ↔ Prefix c P (n+1) initial := by
  refine ⟨from_safe _ accept,fun tree => ?_⟩
  apply close (S := Again) (g := initial) _ rfl
  rintro b rfl
  exact ⟨k+n,tree.map (fun _ p => embed p route)⟩

def AtRoot (c : Color) (g : Game) := Safe c g ∨ g.pos = initial.pos

def OneBack (c : Color) (g : Game) := Safe c g ∨
    (g.pos.turn = c ∧ ∃ m, Legal g.pos m ∧ (g.next m).pos = initial.pos)

theorem exact_four (c : Color) : Safe c initial ↔ Prefix c (AtRoot c) 4 initial := by
  apply root_equiv c 3 0 _ (fun _ h => .inl h)
  rintro g (safe | root)
  · exact Or.inl safe
  · exact jump root

theorem exact_three (c : Color) : Safe c initial ↔ Prefix c (OneBack c) 3 initial := by
  apply root_equiv c 2 1 _ (fun _ h => .inl h)
  rintro g (safe | ⟨turn,m,legal,root⟩)
  · exact .inl (.inl safe)
  · exact .inr (Step.pick turn legal (jump root))

theorem main_iff : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    Prefix .white (AtRoot .white) 4 initial ∧ Prefix .black (OneBack .black) 3 initial :=
  and_congr (exact_four .white) (exact_three .black)

#print axioms exact_three
#print axioms main_iff
end ChessRootRestarts
