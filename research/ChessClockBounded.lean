import ChessClockSearch
import ChessClockSame
import ChessWhiteOpeningPolicy
import ChessBlackKnightHold

/-! At any finite horizon, a fresh official game has the same non-loss value
as the clock-only test. Along a shortest forced mate the same position cannot
recur: the horizon would be shorter, while the clock could only have grown
unless a capture or pawn move permanently decreased the board budget. -/
namespace ChessClockBounded
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessClockSearch ChessClockSame
open ChessMoveDecisions ChessExecutable ChessPrunedSearch ChessCompactSearch
open ChessFiniteHorizon ChessReachableHistory ChessBoundedSearch

theorem defender {c p k n} (turn : p.turn = c) :
    test c (n+1) p k = true ↔ Checkmate p ∨ ((k < 100 ∧ ∃ m, Legal p m) ∧
      ∀ m, Legal p m → nextClock p m k < 100 ∧ test c n (play p m) (nextClock p m k) = true) := by
  simp only [ChessClockSearch.test,if_pos turn,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    all_spec,List.all_eq_true,mem_moves,snapshot_eq]

theorem attacker {c p k n} (turn : p.turn ≠ c) :
    test c (n+1) p k = true ↔ k < 150 ∧
      ∃ m, Legal p m ∧ test c n (play p m) (nextClock p m k) = true := by
  simp only [ChessClockSearch.test,if_neg turn,Bool.and_eq_true,decide_eq_true_eq,
    some_spec,List.any_eq_true,mem_moves,snapshot_eq]

theorem monotone {c n N p k j} (fuel : n ≤ N) (early : j ≤ k) (win : test c n p k = true) :
    test c N p j = true := by
  induction n generalizing N p k j with
  | zero => contradiction
  | succ n ih =>
    cases N with
    | zero => omega
    | succ N =>
      have le : n ≤ N := by omega
      by_cases turn : p.turn = c
      · rcases (defender turn).mp win with mat | ⟨⟨lim,has⟩,child⟩
        · exact (defender turn).mpr (.inl mat)
        · apply (defender turn).mpr
          refine .inr ⟨⟨by omega,has⟩,?_⟩
          intro m hm
          exact ⟨lt_of_le_of_lt (next_mono _ _ early) (child m hm).1,
            ih le (next_mono _ _ early) (child m hm).2⟩
      · obtain ⟨lim,m,hm,ch⟩ := (attacker turn).mp win
        exact (attacker turn).mpr ⟨by omega,m,hm,ih le (next_mono _ _ early) ch⟩

theorem respects {c n p q k} (same : Same p q) : test c n p k = true ↔ test c n q k = true := by
  cases n with
  | zero => rfl
  | succ n =>
    have leg (m : Move) := (ChessSameMoves.moves same m).1
    by_cases turn : p.turn = c
    · rw [defender turn,defender (same.2.1.symm.trans turn)]
      simp_rw [checkmate_iff same,leg,ChessSameMoves.play_eq same,clock_eq same]
    · have off : q.turn ≠ c := fun ht => turn (same.2.1.trans ht)
      rw [attacker turn,attacker off]
      simp_rw [leg,ChessSameMoves.play_eq same,clock_eq same]

private theorem budget_same {p q : Position} (same : Same p q) : budget p = budget q := by
  have header : {p with enPassant := q.enPassant} = q := by
    obtain ⟨board,turn,short,long,_⟩ := same
    cases p; cases q; congr
  calc budget p = budget {p with enPassant := q.enPassant} := rfl
       _ = budget q := congrArg budget header

/-- At each earlier board of equal irreversible budget, a win was impossible
with the present or shorter horizon at the current clock. -/
def Prior (c : Color) (n : Nat) (g : Game) : Prop :=
  ∀ q ∈ g.earlier, budget g.pos ≤ budget q ∧
    (budget g.pos = budget q → test c n q g.clock ≠ true)

theorem Prior.shorten {c n N g} (prior : Prior c N g) (le : n ≤ N) : Prior c n g := by
  intro q hq
  have old := prior q hq
  exact ⟨old.1,fun eq win => old.2 eq (monotone le (Nat.le_refl _) win)⟩

theorem Prior.extend {c n g m} (prior : Prior c (n+1) g) (hm : Legal g.pos m)
    (earliest : test c n g.pos g.clock ≠ true) : Prior c n (g.next m) := by
  have small : budget (g.next m).pos ≤ budget g.pos := budget_le hm
  have still (eq : budget (g.next m).pos = budget g.pos) : g.clock ≤ (g.next m).clock := by
    change g.clock ≤ nextClock g.pos m g.clock
    unfold nextClock
    split
    · rename_i reset
      have impossible : budget (g.next m).pos < budget g.pos := reset_strict hm reset
      omega
    · omega
  intro q hq
  rcases List.mem_cons.mp hq with rfl | past
  · exact ⟨small,fun eq win => earliest (monotone (Nat.le_refl _) (still eq) win)⟩
  · obtain ⟨old,fail⟩ := prior q past
    exact ⟨small.trans old,fun eq win => fail (by omega)
      (monotone (by omega) (still (by omega)) win)⟩

theorem Prior.no_repeat {c n g} (prior : Prior c n g) (win : test c n g.pos g.clock = true)
    {s : Nat} (two : 1 < s) : ¬ Repeated s g := by
  classical
  have empty : visits g.pos g.earlier = 0 := by
    unfold visits
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    have ne : ¬ Same g.pos q := by
      intro eq
      exact (prior q hq).2 (budget_same eq) ((respects eq).mp win)
    simp [ne]
  rw [repeated_count,visits_cons,empty]
  split <;> omega

theorem defeats {c n g} (win : test c n g.pos g.clock = true) (prior : Prior c n g)
    {N : Nat} (enough : n ≤ N) : ¬ Held c N g := by
  induction n generalizing g N with
  | zero => contradiction
  | succ n ih =>
    by_cases shorter : test c n g.pos g.clock = true
    · exact ih shorter (prior.shorten (by omega)) (by omega)
    cases N with
    | zero => omega
    | succ N =>
      intro held
      have live (has : ∃ m,Legal g.pos m) (small : g.clock < 150) : Active g :=
        ⟨fun mat => mat.2 has, fun stale => stale.2 has,prior.no_repeat win (by decide),small⟩
      by_cases turn : g.pos.turn = c
      · rcases (defender turn).mp win with mat | ⟨⟨limit,has⟩,all⟩
        · exact held.1 mat turn
        · have hold := held.2 (live has (by omega))
          rw [if_pos turn] at hold
          rcases hold with claim | ⟨m,hm,safe⟩
          · rcases claim with now | clock | ⟨m,hm,later | clock⟩
            · exact prior.no_repeat win (by decide) now
            · omega
            · exact (prior.extend hm shorter).no_repeat (all m hm).2 (by decide) later
            · have bound := (all m hm).1
              change 100 ≤ nextClock g.pos m g.clock at clock
              omega
          · exact ih (all m hm).2 (prior.extend hm shorter) (by omega) safe
      · obtain ⟨limit,m,hm,ch⟩ := (attacker turn).mp win
        have hold := held.2 (live ⟨m,hm⟩ limit)
        rw [if_neg turn] at hold
        exact ih ch (prior.extend hm shorter) (by omega) (hold m hm)

theorem holds {c n g} (no : test c n g.pos g.clock ≠ true) : Held c n g := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun mat turn => no ((defender turn).mpr (.inl mat)),?_⟩
    intro active
    by_cases turn : g.pos.turn = c
    · rw [if_pos turn]
      by_cases claim : CanClaimDraw g
      · exact .inl claim
      · have early : g.clock < 100 := Nat.lt_of_not_ge (fun late => claim (.inr (.inl late)))
        have soon (m : Move) (hm : Legal g.pos m) : nextClock g.pos m g.clock < 100 :=
          Nat.lt_of_not_ge (fun late => claim (.inr (.inr ⟨m,hm,.inr late⟩)))
        have has : ∃ m, Legal g.pos m := by
          by_contra absent
          by_cases check : InCheck g.pos.board g.pos.turn
          · exact active.1 ⟨check,absent⟩
          · exact active.2.1 ⟨check,absent⟩
        apply Or.inr
        by_contra failed
        apply no ((defender turn).mpr (.inr ⟨⟨early,has⟩,?_⟩))
        intro m hm
        exact ⟨soon m hm, Classical.byContradiction (fun h => failed ⟨m,hm,ih h⟩)⟩
    · rw [if_neg turn]
      intro m hm
      exact ih (fun ch => no ((attacker turn).mpr ⟨active.2.2.2,m,hm,ch⟩))

theorem fresh (c : Color) (n : Nat) (p : Position) (k : Nat) :
    Held c n (⟨p,k,[]⟩ : Game) ↔ test c n p k = false := by
  refine ⟨fun safe => Bool.eq_false_iff.mpr (fun bad => ?_),fun no => holds (Bool.eq_false_iff.mp no)⟩
  exact defeats (g := (⟨p,k,[]⟩ : Game)) bad (by intro q mem; cases mem) (Nat.le_refl _) safe

/-- The certified opening policies refute a clock-only attack through seven plies
against White and six plies against Black. -/
theorem opening_controls :
    test .white 8 initial.pos 0 = false ∧ test .black 7 initial.pos 0 = false :=
  ⟨(fresh .white 8 _ _).mp ChessWhiteOpeningPolicy.white_seven_plies,
   (fresh .black 7 _ _).mp ChessBlackKnightHold.black_six⟩

#print axioms fresh
#print axioms opening_controls
end ChessClockBounded
