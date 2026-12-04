import ChessWallAvoidance
import ChessReservedWall
namespace ChessReservedObstruction
open OMA.S_wp_first_move_advantage_in_chess ChessCaptureHistory ChessCompactSearch
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

def Chain (b : Board) := ∀ s : Square, ChessPawnWall.terrain s ≠ none → b s = ChessPawnWall.terrain s
private instance (b : Board) : Decidable (Chain b) := by unfold Chain; infer_instance

theorem closed_chain {c : Color} {b : Board} (closed : ChessReservedWall.Closed c b) : Chain b := by
  intro s present
  cases eq : ChessPawnWall.terrain s with
  | none => exact False.elim (present eq)
  | some pc => exact closed.1 s pc eq

theorem enough (side : Color) {b : Board} (chain : Chain b) : 8 ≤ ChessWallAvoidance.remaining side b := by
  have baseline : ChessWallAvoidance.remaining side ChessPawnWall.terrain = 8 := by cases side <;> decide
  rw [← baseline]
  unfold ChessWallAvoidance.remaining material
  apply Finset.sum_le_sum
  intro s _
  cases eq : ChessPawnWall.terrain s with
  | none =>
    simpa [eq,ChessWallAvoidance.keep,occupied] using occ_nonnegative (ChessWallAvoidance.keep side s (b s))
  | some pc =>
    have standing := chain s (by rw [eq]; intro h; cases h)
    change occupied (ChessWallAvoidance.keep side s (ChessPawnWall.terrain s)) ≤ occupied (ChessWallAvoidance.keep side s (b s))
    rw [standing]

def Out (p : Position) := ∀ q, Relation.ReflTransGen Next p q → ¬ Chain q.board

theorem outside (side : Color) {p : Position} (low : ChessWallAvoidance.remaining side p.board < 8) : Out p := by
  intro q path chain
  have bound : ChessWallAvoidance.remaining side q.board ≤ ChessWallAvoidance.remaining side p.board := by
    clear chain
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨m,hm,rfl⟩ := step
      exact (ChessWallAvoidance.decreases side hm).trans ih
  have := enough side chain
  omega

/-- The non-target guard prevents a later exit from overlooking an earlier hit. -/
inductive Avoid (c : Color) : Nat → Position → Prop where
  | done {p n} : Out p → Avoid c n p
  | choose {p n} (m : Move) : ¬ Chain p.board → p.turn = c → Legal p m → Avoid c n (play p m) → Avoid c (n+1) p
  | all {p n} : ¬ Chain p.board → p.turn ≠ c → (∃ m, Legal p m) →
      (∀ m, Legal p m → Avoid c n (play p m)) → Avoid c (n+1) p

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
  decide (¬ Chain (play afterA m).board) &&
  (decide (m = block) || (decide (Legal (play afterA m) advance) &&
    decide (ChessWallAvoidance.budget (play (play afterA m) advance).board < 8)))
private def secondReply (m : Move) : Bool :=
  decide (¬ Chain (play afterB m).board) &&
  (decide (ChessWallAvoidance.budget (play afterB m).board < 8) ||
    (decide (Legal (play afterB m) bxa5) && decide (ChessWallAvoidance.budget (play (play afterB m) bxa5).board < 8)))
private theorem first_all : (moves afterA).all firstReply = true := by decide
private theorem second_all : (moves afterB).all secondReply = true := by decide

private theorem second_branch : Avoid .white 3 afterBlock := by
  apply Avoid.choose (p := afterBlock) (c := .white) (n := 2) b4 (by decide) rfl (by decide)
  apply Avoid.all (p := afterB) (c := .white) (n := 1) (by decide) (by decide) ⟨⟨(0,4),(1,3),none⟩,by decide⟩
  intro m hm
  have every := List.all_eq_true.mp second_all m ((mem_moves _ _).mpr hm)
  simp only [secondReply,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at every
  obtain ⟨guard,low | ⟨legal,low⟩⟩ := every
  · exact .done (outside .white low)
  · exact .choose bxa5 guard rfl legal (.done (outside .white low))

theorem white_excludes : Avoid .white 5 initial.pos := by
  apply Avoid.choose (p := initial.pos) (c := .white) (n := 4) a4 (by decide) rfl (by decide)
  apply Avoid.all (p := afterA) (c := .white) (n := 3) (by decide) (by decide) ⟨block,by decide⟩
  intro m hm
  have every := List.all_eq_true.mp first_all m ((mem_moves _ _).mpr hm)
  simp only [firstReply,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at every
  obtain ⟨guard,eq | ⟨legal,low⟩⟩ := every
  · subst m; exact second_branch
  · exact .choose advance guard rfl legal (.done (outside .white low))

def blackAdvance : Move := ⟨(1,6),(1,4),none⟩
private theorem black_all : (moves initial.pos).all (fun m =>
    decide (¬ Chain (play initial.pos m).board) &&
    decide (Legal (play initial.pos m) blackAdvance) &&
    decide (ChessWallAvoidance.remaining .black (play (play initial.pos m) blackAdvance).board < 8)) = true := by decide

theorem black_excludes : Avoid .black 2 initial.pos := by
  apply Avoid.all (p := initial.pos) (c := .black) (n := 1) (by decide) (by decide) ⟨a4,by decide⟩
  intro m hm
  have every := List.all_eq_true.mp black_all m ((mem_moves _ _).mpr hm)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at every
  obtain ⟨⟨guard,legal⟩,low⟩ := every
  exact .choose blackAdvance guard rfl legal (.done (outside .black low))

inductive ForcesChain (c : Color) : Position → Prop where
  | hit {p} : Chain p.board → ForcesChain c p
  | choose {p} (m : Move) : p.turn = c → Legal p m → ForcesChain c (play p m) → ForcesChain c p
  | all {p} : p.turn ≠ c → (∃ m, Legal p m) → (∀ m, Legal p m → ForcesChain c (play p m)) → ForcesChain c p

private theorem chain_path {c : Color} {p : Position} (h : ForcesChain c p) :
    ∃ q, Relation.ReflTransGen Next p q ∧ Chain q.board := by
  induction h with
  | hit chain => exact ⟨_,.refl,chain⟩
  | choose m _ legal _ ih =>
    obtain ⟨q,path,chain⟩ := ih
    exact ⟨q,path.head ⟨m,legal,rfl⟩,chain⟩
  | all _ has _ ih =>
    obtain ⟨m,legal⟩ := has
    obtain ⟨q,path,chain⟩ := ih m legal
    exact ⟨q,path.head ⟨m,legal,rfl⟩,chain⟩

theorem incompatible {c : Color} {n : Nat} {p : Position} (avoid : Avoid c n p) : ¬ ForcesChain c.other p := by
  have diff : c ≠ c.other := by cases c <;> decide
  induction avoid with
  | done out =>
    intro force
    obtain ⟨q,path,chain⟩ := chain_path force
    exact out q path chain
  | choose m guard turn legal _ ih =>
    intro force
    cases force with
    | hit chain => exact guard chain
    | choose _ turn' _ _ => exact diff (turn.symm.trans turn')
    | all _ _ every => exact ih (every m legal)
  | all guard turn _ _ ih =>
    intro force
    cases force with
    | hit chain => exact guard chain
    | choose m _ hm child => exact ih m hm child
    | all turn' _ _ =>
      have other : ∀ a b : Color, a ≠ b → a = b.other := by intro a b; cases a <;> cases b <;> decide
      exact turn' (other _ _ turn)

theorem neither_can_force_chain : ¬ ForcesChain .white initial.pos ∧ ¬ ForcesChain .black initial.pos :=
  ⟨incompatible black_excludes,incompatible white_excludes⟩

/-- Even the board-only part of the enlarged strategy region cannot be forced. -/
inductive ForcesClosed (c : Color) : Position → Prop where
  | hit {p} : ChessReservedWall.Closed c p.board → ForcesClosed c p
  | choose {p} (m : Move) : p.turn = c → Legal p m → ForcesClosed c (play p m) → ForcesClosed c p
  | all {p} : p.turn ≠ c → (∃ m, Legal p m) → (∀ m, Legal p m → ForcesClosed c (play p m)) → ForcesClosed c p

theorem to_chain {c : Color} {p : Position} (h : ForcesClosed c p) : ForcesChain c p := by
  induction h with
  | hit closed => exact .hit (closed_chain closed)
  | choose m turn hm _ ih => exact .choose m turn hm ih
  | all turn has _ ih => exact .all turn has ih

theorem neither_can_force_reserved : ¬ ForcesClosed .white initial.pos ∧ ¬ ForcesClosed .black initial.pos :=
  ⟨fun h => neither_can_force_chain.1 (to_chain h),fun h => neither_can_force_chain.2 (to_chain h)⟩

#print axioms enough
#print axioms white_excludes
#print axioms black_excludes
#print axioms neither_can_force_chain
#print axioms neither_can_force_reserved
end ChessReservedObstruction
