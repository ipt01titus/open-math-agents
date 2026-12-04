import ChessWallAvoidance

namespace ChessWallOpening
open OMA.S_wp_first_move_advantage_in_chess ChessWallAvoidance ChessCompactSearch
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

def a4 : Move := ⟨(0,1),(0,3),none⟩
def block : Move := ⟨(0,6),(0,4),none⟩
def advance : Move := ⟨(0,3),(0,4),none⟩
def b4 : Move := ⟨(1,1),(1,3),none⟩
def bxa5 : Move := ⟨(1,3),(0,4),none⟩
def afterA := play initial.pos a4
def afterBlock := play afterA block
def afterB := play afterBlock b4

private theorem eqMove {m n : Move} (s : m.src = n.src) (t : m.dst = n.dst)
    (p : m.promotion = n.promotion) : m = n := by cases m; cases n; congr
private instance (m n : Move) : Decidable (m = n) :=
  decidable_of_iff (m.src = n.src ∧ m.dst = n.dst ∧ m.promotion = n.promotion)
    ⟨fun ⟨s,t,p⟩ => eqMove s t p,fun h => h ▸ ⟨rfl,rfl,rfl⟩⟩

private def firstReply (m : Move) : Bool :=
  decide (m = block) || (decide (Legal (play afterA m) advance) &&
    decide (budget (play (play afterA m) advance).board < 8))

private def secondReply (m : Move) : Bool :=
  decide (budget (play afterB m).board < 8) ||
    (decide (Legal (play afterB m) bxa5) && decide (budget (play (play afterB m) bxa5).board < 8))

private theorem first_all : (moves afterA).all firstReply = true := by decide
private theorem second_all : (moves afterB).all secondReply = true := by decide

private theorem second_branch : ForcesExit .white 3 afterBlock := by
  apply ForcesExit.choose (p := afterBlock) (c := .white) (n := 2) b4 rfl (by decide)
  apply ForcesExit.all (p := afterB) (c := .white) (n := 1) (by decide) ⟨⟨(0,4),(1,3),none⟩,by decide⟩
  intro m hm
  have every := List.all_eq_true.mp second_all m ((mem_moves _ _).mpr hm)
  simp only [secondReply,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at every
  rcases every with low | ⟨legal,low⟩
  · exact .done (out low)
  · exact .choose bxa5 rfl legal (.done (out low))

/-- White can permanently exclude this specific pawn wall in at most five plies,
regardless of Black's replies. The same wall is reachable with cooperation. -/
theorem excludes_from_initial : ForcesExit .white 5 initial.pos := by
  apply ForcesExit.choose (p := initial.pos) (c := .white) (n := 4) a4 rfl (by decide)
  apply ForcesExit.all (p := afterA) (c := .white) (n := 3) (by decide) ⟨block,by decide⟩
  intro m hm
  have every := List.all_eq_true.mp first_all m ((mem_moves _ _).mpr hm)
  simp only [firstReply,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at every
  rcases every with eq | ⟨legal,low⟩
  · subst m
    exact second_branch
  · exact .choose advance rfl legal (.done (out low))

#print axioms excludes_from_initial


def blackAdvance : Move := ⟨(1,6),(1,4),none⟩
private theorem black_all : (moves initial.pos).all (fun m =>
    decide (Legal (play initial.pos m) blackAdvance) &&
    decide (remaining .black (play (play initial.pos m) blackAdvance).board < 8)) = true := by decide

/-- After every legal White opening, ...b5 takes a black pawn past its target. -/
theorem black_excludes : ForcesExit .black 2 initial.pos := by
  apply ForcesExit.all (p := initial.pos) (c := .black) (n := 1) (by decide) ⟨a4,by decide⟩
  intro m hm
  obtain ⟨legal,low⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp black_all m ((mem_moves _ _).mpr hm))
  exact .choose blackAdvance rfl (of_decide_eq_true legal) (.done (outside .black (of_decide_eq_true low)))

/-- Reachability game for this particular board family. A strategy may use
the entire play so far. The defending player is allowed every legal move. -/
inductive ForcesWall (c : Color) : Position → Prop where
  | hit {p} : ChessPawnWall.Sealed p → ForcesWall c p
  | choose {p} (m : Move) : p.turn = c → Legal p m → ForcesWall c (play p m) → ForcesWall c p
  | all {p} : p.turn ≠ c → (∃ m, Legal p m) →
      (∀ m, Legal p m → ForcesWall c (play p m)) → ForcesWall c p

private theorem wall_path {c : Color} {p : Position} (h : ForcesWall c p) :
    ∃ q, Relation.ReflTransGen Next p q ∧ ChessPawnWall.Sealed q := by
  induction h with
  | hit closed => exact ⟨_,.refl,closed⟩
  | choose m _ legal _ ih =>
    obtain ⟨q,path,closed⟩ := ih
    exact ⟨q,path.head ⟨m,legal,rfl⟩,closed⟩
  | all _ has _ ih =>
    obtain ⟨m,legal⟩ := has
    obtain ⟨q,path,closed⟩ := ih m legal
    exact ⟨q,path.head ⟨m,legal,rfl⟩,closed⟩

private theorem not_sealed {c : Color} {n : Nat} {p : Position} (e : ForcesExit c n p) :
    ¬ ChessPawnWall.Sealed p := by
  induction e with
  | done no => exact no _ .refl
  | choose _ _ legal _ ih => exact fun closed => ih (ChessPawnWall.sealed_next closed legal)
  | all _ has _ ih =>
    obtain ⟨m,legal⟩ := has
    exact fun closed => ih m legal (ChessPawnWall.sealed_next closed legal)

theorem incompatible {c : Color} {n : Nat} {p : Position} (e : ForcesExit c n p) :
    ¬ ForcesWall c.other p := by
  have diff : c ≠ c.other := by cases c <;> decide
  induction e with
  | done out =>
    intro force
    obtain ⟨q,path,closed⟩ := wall_path force
    exact out q path closed
  | choose m turn legal child ih =>
    intro force
    cases force with
    | hit closed => exact not_sealed child (ChessPawnWall.sealed_next closed legal)
    | choose _ turn' _ _ => exact diff (turn.symm.trans turn')
    | all _ _ every => exact ih (every m legal)
  | all turn has every ih =>
    intro force
    cases force with
    | hit closed =>
      obtain ⟨m,hm⟩ := has
      exact not_sealed (every m hm) (ChessPawnWall.sealed_next closed hm)
    | choose m _ hm child => exact ih m hm child
    | all turn' _ _ =>
      have other : ∀ a b : Color, a ≠ b → a = b.other := by intro a b; cases a <;> cases b <;> decide
      exact turn' (other _ _ turn)

theorem neither_can_force_wall : ¬ ForcesWall .white initial.pos ∧ ¬ ForcesWall .black initial.pos :=
  ⟨incompatible black_excludes,incompatible excludes_from_initial⟩

#print axioms black_excludes
#print axioms neither_can_force_wall
end ChessWallOpening
