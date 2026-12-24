import Arrival
import Shuttle
import Counter

/-!
A finite strategy up to the first capture by either side.
Pawn pushes do not stop the play. All end and draw rules are the upstream ones.
Credit: @ipt01titus.
-/
namespace FirstCapture
open OMA.S_wp_first_move_advantage_in_chess ChessFiniteHorizon ChessBoundedSearch

/-- Play the ordinary game, testing B on the actual game immediately
after the first capture. A claim ends the game before any announced move. -/
inductive Through (d : Color) (B : Game → Prop) : Game → Prop where
  | ended {g o} : Ended g o → nonloss d o → Through d B g
  | claim {g} : (∀ o, ¬ Ended g o) → g.pos.turn = d → CanClaimDraw g → Through d B g
  | move {g} (m : Move) : (∀ o, ¬ Ended g o) → g.pos.turn = d → Legal g.pos m →
      (capture g.pos m → B (g.next m)) →
      (¬ capture g.pos m → Through d B (g.next m)) → Through d B g
  | reply {g} : (∀ o, ¬ Ended g o) → g.pos.turn ≠ d →
      (∀ m, Legal g.pos m → capture g.pos m → B (g.next m)) →
      (∀ m, Legal g.pos m → ¬ capture g.pos m → Through d B (g.next m)) → Through d B g

theorem draw (d : Color) : nonloss d .draw := by cases d <;> simp [nonloss,winOf,Color.other]

/-- No approximation occurs if the exit test is non-loss in the remaining game. -/
theorem splice (d : Color) (g : Game) :
    Through d (Guarantees d (nonloss d)) g ↔ Guarantees d (nonloss d) g := by
  constructor
  · intro h
    induction h with
    | ended e n => exact .ended e n
    | claim a t c => exact .claim a t c (draw d)
    | @move g m live t l cap _ ih =>
      apply Guarantees.move m live t l
      by_cases c : capture g.pos m
      · exact cap c
      · exact ih c
    | @reply g live t cap _ ih =>
      apply Guarantees.reply live t (fun _ => draw d)
      intro m l
      by_cases c : capture g.pos m
      · exact cap m l c
      · exact ih m l c
  · intro h
    induction h with
    | ended e n => exact .ended e n
    | claim a t c _ => exact .claim a t c
    | move m live t l child ih => exact .move m live t l (fun _ => child) (fun _ => ih)
    | reply live t _ child ih =>
      exact .reply live t (fun m l _ => child m l) (fun m l _ => ih m l)

theorem exact_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    ∀ d, Through d (Guarantees d (nonloss d)) initial := by
  simp only [splice]
  constructor
  · rintro ⟨w,b⟩ d
    cases d
    · exact w
    · exact b
  · intro h
    exact ⟨h .white,h .black⟩

/-- After an enemy capture even a check can be met by a legal capture. -/
def Escape (d : Color) (p : Position) : Prop :=
  p.turn = d → InCheck p.board d → ∃ m, Legal p m ∧ capture p m

theorem escape_safe {d : Color} {p : Position} (e : Escape d p)
    (t : p.turn = d) : ¬ Checkmate p := by
  intro mat
  have check := mat.1
  rw [t] at check
  obtain ⟨m,l,_⟩ := e t check
  exact mat.2 ⟨m,l⟩

variable {d : Color} {i : Bool} {p : Position} {m : Move}

theorem shield_escape (w : Wall d i p) (l : Legal p m) : Escape d (play p m) := by
  intro t check
  have a := arrival w l
  by_cases c : critical d m.dst
  · exact counter t a.king a.back a.guards a.zone c (a.enemy c)
  have no : ¬ InCheck (play p m).board d := by
    refine protectedKing d _ a.king a.back ?_ ?_
    · intro f low hi
      have ne : (f,pawnRank d) ≠ m.dst := by
        intro e
        apply c; rw [← e]
        exact .inl ⟨rfl,by change 2 ≤ f.val; omega,by change f.val ≤ 6; omega⟩
      rw [a.guards _ .pawn (.inl ⟨rfl,rfl⟩) ne]
      simp
    · intro s pc e col crit
      exact c ((a.zone s pc e col crit) ▸ crit)
  exact (no check).elim

inductive Control (d : Color) : Position → Prop where
  | start : d = .black → Control d initial.pos
  | ready {p : Position} : Ready d p → Control d p
  | wait {i : Bool} {p : Position} : Wall d i p → Control d p
  | respond {i : Bool} {p : Position} {m : Move} : Wall d i p → Legal p m → ¬ capture p m → Control d (play p m)

def step (d : Color) (p : Position) (m : Move) :=
  (capture p m → Escape d (play p m)) ∧ (¬ capture p m → Control d (play p m))

theorem ownEscape (t : p.turn = d) (m : Move) : Escape d (play p m) := by
  intro turn
  change p.turn.other = d at turn
  rw [t] at turn
  exact (opp d turn).elim

theorem own (h : Control d p) (t : p.turn = d) : ∃ m, Legal p m ∧ step d p m := by
  cases h with
  | start b => subst d; cases t
  | ready r =>
    exact ⟨first d,r.2.1,fun _ => ownEscape t _,fun _ => .wait (beginWall r)⟩
  | wait w => exact (opp d (w.turn.symm.trans t)).elim
  | @respond i p m w l q =>
    by_cases c : critical d m.dst
    · have a := arrival w l
      obtain ⟨r,lr,cr⟩ := counter t a.king a.back a.guards a.zone c (a.enemy c)
      exact ⟨r,lr,fun _ => ownEscape t _,fun x => (x cr).elim⟩
    · obtain ⟨leg,rest⟩ := shuttle t (stable w l q c)
      exact ⟨_,leg,fun _ => ownEscape t _,fun _ => .wait rest⟩

theorem enemy (h : Control d p) (t : p.turn ≠ d) (l : Legal p m) : step d p m := by
  cases h with
  | start b =>
    subst d
    obtain ⟨q,r⟩ := black_ready m l
    exact ⟨fun x => (q x).elim,fun _ => .ready r⟩
  | ready r => exact (t r.1).elim
  | wait w => exact ⟨fun _ => shield_escape w l,fun q => .respond w l q⟩
  | respond w _ _ =>
    exact (t ((congrArg Color.other w.turn).trans (opp2 d))).elim

abbrev Frontier (d : Color) (g : Game) := Escape d g.pos

theorem strategy (d : Color) (g : Game) (h : Control d g.pos) :
    Through d (Frontier d) g := by
  induction heq : horizon g using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases live : ∀ o, ¬ Ended g o
    · have recurse (m : Move) (l : Legal g.pos m) (s : step d g.pos m)
          (q : ¬ capture g.pos m) : Through d (Frontier d) (g.next m) := by
        have lt := horizon_decreases live l
        exact ih (horizon (g.next m)) (by rw [← heq]; exact lt) _ (s.2 q) rfl
      by_cases t : g.pos.turn = d
      · obtain ⟨m,l,s⟩ := own h t
        exact .move m live t l s.1 (recurse m l s)
      · exact .reply live t (fun m l => (enemy h t l).1)
          (fun m l => recurse m l (enemy h t l))
    · push Not at live
      obtain ⟨o,e⟩ := live
      apply Through.ended e
      rcases e with ⟨mat,rfl⟩|⟨_,rfl,_⟩
      · have diff : g.pos.turn ≠ d := by
          intro t
          obtain ⟨m,l,_⟩ := own h t
          exact mat.2 ⟨m,l⟩
        rw [opposite diff,opp2]
        cases d <;> simp [nonloss,winOf,Color.other]
      · exact draw d

/-- Neither colour can force mate before or on the first capture.
Play may involve arbitrarily many quiet and pawn moves subject to the actual rules. -/
theorem capture_frontier (d : Color) : Through d (Frontier d) initial := by
  apply strategy
  cases d
  · exact .ready white_ready
  · exact .start rfl

#print axioms exact_root
#print axioms escape_safe
#print axioms shield_escape
#print axioms capture_frontier
end FirstCapture
