import ChessHistorySearch

/-! A finite opening policy plus continuation certificates at every surviving leaf.
The game, including its complete history, indexes both the policy and the frontier. -/
namespace ChessPolicyFrontier
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch

abbrev Live (g : Game) := ∀ o, ¬ Ended g o
abbrev NonlossAt (c : Color) (g : Game) := Guarantees c (nonloss c) g

/-- The argument counts plies remaining after the current move. None means a draw claim. -/
abbrev Policy := Nat → Game → Option Move

def Permitted (action : Option Move) (g : Game) : Prop :=
  match action with
  | none => CanClaimDraw g
  | some m => Legal g.pos m

/-- An edge on which play continues. A claim ends its branch immediately.
An opposing draw claim already satisfies the non-loss objective. -/
structure Edge (c : Color) (π : Policy) (n : Nat) (g : Game) (m : Move) : Prop where
  live : Live g
  legal : Legal g.pos m
  follows : g.pos.turn = c → π n g = some m

/-- The opening policy covers every active branch, including every legal opposing move. -/
def Prefix (c : Color) (π : Policy) : Nat → Game → Prop
  | 0, _ => True
  | n+1, g => (Checkmate g.pos → g.pos.turn ≠ c) ∧
      (Live g → g.pos.turn = c → Permitted (π n g) g) ∧
      ∀ m, Edge c π n g m → Prefix c π n (g.next m)

/-- Full histories at the cut, after precisely the chosen number of plies. -/
inductive Boundary (c : Color) (π : Policy) : Nat → Game → Game → Prop where
  | zero (g : Game) : Boundary c π 0 g g
  | next {n g h m} : Edge c π n g m → Boundary c π n (g.next m) h →
      Boundary c π (n+1) g h

def Covers (c : Color) (π : Policy) (n : Nat) (g : Game) (Q : Game → Prop) : Prop :=
  Prefix c π n g ∧ ∀ h, Boundary c π n g h → Q h

private theorem draw_ok (c : Color) : nonloss c .draw := by cases c <;> simp [nonloss,winOf,Color.other]

private theorem ended_ok {c : Color} {g : Game} (safe : Checkmate g.pos → g.pos.turn ≠ c)
    {o : Outcome} (he : Ended g o) : nonloss c o := by
  rcases he with ⟨hm,rfl⟩ | ⟨_,rfl,_⟩
  · have ne := safe hm
    cases t : g.pos.turn <;> cases c <;> simp_all [nonloss,winOf,Color.other]
  · exact draw_ok _

private theorem active {g : Game} (live : Live g) : Active g := by
  have nm : ¬ Checkmate g.pos := fun h => live _ (Or.inl ⟨h,rfl⟩)
  have noDraw : ¬ (Stalemate g.pos ∨ Dead g.pos ∨ Repeated 5 g ∨ 150 ≤ g.clock) :=
    fun h => live .draw (Or.inr ⟨nm,rfl,h⟩)
  exact ⟨nm,fun h => noDraw (.inl h),fun h => noDraw (.inr (.inr (.inl h))),
    Nat.lt_of_not_ge (fun h => noDraw (.inr (.inr (.inr h))))⟩

private def Step (c : Color) (T : Game → Prop) (g : Game) : Prop :=
  (Checkmate g.pos → g.pos.turn ≠ c) ∧ (Live g →
    (if g.pos.turn = c then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ T (g.next m)
      else ∀ m, Legal g.pos m → T (g.next m)))

private theorem bounded_step (c : Color) (n : Nat) (g : Game) :
    Held c (n+1) g ↔ Step c (Held c n) g := by
  constructor
  · rintro ⟨safe,cont⟩
    exact ⟨safe,fun live => cont (active live)⟩
  · rintro ⟨safe,cont⟩
    by_cases done : ∃ o, Ended g o
    · obtain ⟨o,he⟩ := done
      exact ended_held c _ he (ended_ok safe he)
    · exact ⟨safe,fun _ => cont (fun o he => done ⟨o,he⟩)⟩

private theorem complete_step (c : Color) (g : Game) :
    NonlossAt c g ↔ Step c (NonlossAt c) g := by
  constructor
  · intro h
    refine ⟨(necessary c 1 h).1,fun live => ?_⟩
    cases h with
    | ended he _ => exact (live _ he).elim
    | claim _ ht hc _ => rw [if_pos ht]; exact .inl hc
    | move m _ ht hm h => rw [if_pos ht]; exact .inr ⟨m,hm,h⟩
    | reply _ ht _ h => rwa [if_neg ht]
  · rintro ⟨safe,cont⟩
    by_cases done : ∃ o, Ended g o
    · obtain ⟨o,he⟩ := done
      exact .ended he (ended_ok safe he)
    · have live : Live g := fun o he => done ⟨o,he⟩
      have step := cont live
      by_cases ht : g.pos.turn = c
      · rw [if_pos ht] at step
        rcases step with hc | ⟨m,hm,child⟩
        · exact .claim live ht hc (draw_ok c)
        · exact .move m live ht hm child
      · rw [if_neg ht] at step
        exact .reply live ht (fun _ => draw_ok c) step

private noncomputable def select (T : Nat → Game → Prop) : Policy := by
  classical
  exact fun n g => if CanClaimDraw g then none
    else if h : ∃ m, Legal g.pos m ∧ T n (g.next m) then some h.choose else none

private theorem selected {c : Color} {T : Nat → Game → Prop} {n : Nat} {g : Game}
    (st : Step c (T n) g) :
    (Live g → g.pos.turn = c → Permitted (select T n g) g) ∧
    ∀ m, Edge c (select T) n g m → T n (g.next m) := by
  classical
  constructor
  · intro live ht
    have act := st.2 live
    rw [if_pos ht] at act
    by_cases claim : CanClaimDraw g
    · simp [select,claim,Permitted]
    · have h := act.resolve_left claim
      simpa [select,claim,h,Permitted] using h.choose_spec.1
  · intro m edge
    have act := st.2 edge.live
    by_cases ht : g.pos.turn = c
    · rw [if_pos ht] at act
      have eq := edge.follows ht
      by_cases claim : CanClaimDraw g
      · simp [select,claim] at eq
      · have h := act.resolve_left claim
        have chosen : h.choose = m := by simpa [select,claim,h] using eq
        exact chosen ▸ h.choose_spec.2
    · rw [if_neg ht] at act
      exact act m edge.legal

private theorem extractWith {c : Color} {T : Nat → Game → Prop} {π : Policy}
    (step : ∀ n g, T (n+1) g → Step c (T n) g)
    (choose : ∀ n g, Step c (T n) g →
      (Live g → g.pos.turn = c → Permitted (π n g) g) ∧
        ∀ m, Edge c π n g m → T n (g.next m)) {n g} (start : T n g) :
    Covers c π n g (T 0) := by
  induction n generalizing g with
  | zero => exact ⟨trivial,fun _ path => by cases path; exact start⟩
  | succ n ih =>
    have st := step n g start
    obtain ⟨valid,children⟩ := choose n g st
    exact ⟨⟨st.1,valid,fun m edge => (ih (children m edge)).1⟩,
      fun h path => by
        cases path with
        | next edge rest => exact (ih (children _ edge)).2 h rest⟩

private theorem assemble {c : Color} {T : Nat → Game → Prop} {π : Policy}
    (step : ∀ n g, Step c (T n) g → T (n+1) g) {n g}
    (cover : Covers c π n g (T 0)) : T n g := by
  induction n generalizing g with
  | zero => exact cover.2 g (.zero g)
  | succ n ih =>
    obtain ⟨⟨safe,valid,children⟩,leaves⟩ := cover
    have child (m : Move) (e : Edge c π n g m) : T n (g.next m) :=
      ih ⟨children m e,fun h path => leaves h (.next e path)⟩
    apply step n g
    refine ⟨safe,fun live => ?_⟩
    by_cases ht : g.pos.turn = c
    · rw [if_pos ht]
      have permitted := valid live ht
      cases eq : π n g with
      | none => exact .inl (by simpa [eq,Permitted] using permitted)
      | some m =>
        have hm : Legal g.pos m := by simpa [eq,Permitted] using permitted
        exact .inr ⟨m,hm,child m ⟨live,hm,fun _ => eq⟩⟩
    · rw [if_neg ht]
      exact fun m hm => child m ⟨live,hm,fun h => (ht h).elim⟩

/-- Split any bounded adversarial search at depth n, leaving k tests at each leaf.
The policy chosen to cover the longer search may depend on k. -/
theorem split_bounded (c : Color) (n k : Nat) (g : Game) :
    Held c (k+n) g ↔ ∃ π, Covers c π n g (Held c k) := by
  let T (i : Nat) := Held c (k+i)
  have step (i : Nat) (h : Game) : T (i+1) h ↔ Step c (T i) h := bounded_step c _ h
  exact ⟨fun h => ⟨_,extractWith (fun i p => (step i p).mp) (fun _ _ => selected) h⟩,
    fun ⟨_,h⟩ => assemble (fun i p => (step i p).mpr) h⟩

/-- Recover a definite opening choice from a bounded search. Prefer a legal draw claim,
then take the first legal move passing the remaining k+n levels of the exact test. -/
def computed (c : Color) (k : Nat) : Policy := fun n g =>
  if ChessPrunedSearch.fastClaim g then none else
    (ChessCompactSearch.moves g.pos).find? (fun m => ChessExecutable.test c (k+n) (g.next m))

private theorem computed_own {c : Color} {n k : Nat} {g : Game}
    (act : CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ Held c (k+n) (g.next m)) :
    Permitted (computed c k n g) g ∧
    ∀ m, computed c k n g = some m → Held c (k+n) (g.next m) := by
  have claim_iff : ChessPrunedSearch.fastClaim g = true ↔ CanClaimDraw g := by
    rw [ChessPrunedSearch.fastClaim_eq,ChessCompactSearch.claim_spec]
  by_cases claim : CanClaimDraw g
  · have eq := claim_iff.mpr claim
    simp [computed,eq,Permitted,claim]
  · have hnot : ¬ ChessPrunedSearch.fastClaim g = true := fun h => claim (claim_iff.mp h)
    obtain ⟨w,hw,pass⟩ := act.resolve_left claim
    let pred := fun m => ChessExecutable.test c (k+n) (g.next m)
    have accepted : pred w = true := (ChessExecutable.specification _ _ _).mpr pass
    have mem := (ChessCompactSearch.mem_moves _ _).mpr hw
    have exists_move : (ChessCompactSearch.moves g.pos).find? pred ≠ none :=
      fun h => List.find?_eq_none.mp h w mem accepted
    have eq : computed c k n g = (ChessCompactSearch.moves g.pos).find? pred := by
      simp [computed,hnot,pred]
    rw [eq]
    cases found : (ChessCompactSearch.moves g.pos).find? pred with
    | none => exact (exists_move found).elim
    | some m =>
      exact ⟨(ChessCompactSearch.mem_moves _ _).mp (List.mem_of_find?_eq_some found),
        fun t ht => by
          cases ht
          have hpass : pred m = true := List.find?_some found
          exact (ChessExecutable.specification _ _ _).mp hpass⟩

/-- This particular computable policy recovers an exact bounded certificate.
With k = 0 it yields a fixed prefix from every proved opening survival bound. -/
theorem computed_correct (c : Color) (n k : Nat) (g : Game) :
    Held c (k+n) g ↔ Covers c (computed c k) n g (Held c k) := by
  let T (i : Nat) := Held c (k+i)
  have st (i : Nat) (p : Game) : T (i+1) p ↔ Step c (T i) p := bounded_step c _ p
  constructor
  · apply extractWith (fun i p => (st i p).mp)
    intro i p s
    constructor
    · intro live ht
      have act := s.2 live
      rw [if_pos ht] at act
      exact (computed_own act).1
    · intro m edge
      have act := s.2 edge.live
      by_cases ht : p.pos.turn = c
      · rw [if_pos ht] at act
        exact (computed_own act).2 m (edge.follows ht)
      · rw [if_neg ht] at act
        exact act m edge.legal
  · exact assemble (fun i p => (st i p).mpr)

theorem prefix_of_held (c : Color) (n : Nat) (g : Game) (held : Held c n g) :
    Prefix c (computed c 0) n g :=
  ((computed_correct c n 0 g).mp (by simpa using held)).1

/-- An explicit finite policy is sufficient once all of its boundary games are solved. -/
theorem fixed_suffices {c : Color} {π : Policy} {n : Nat} {g : Game}
    (verified : Prefix c π n g) (leaves : ∀ h, Boundary c π n g h → NonlossAt c h) : NonlossAt c g :=
  assemble (T := fun _ => NonlossAt c) (fun _ p => (complete_step c p).mpr) ⟨verified,leaves⟩

/-- Existence of a prefix with full continuation strategies is also necessary at every cut. -/
theorem exact_cut (c : Color) (n : Nat) (g : Game) :
    NonlossAt c g ↔ ∃ π, Covers c π n g (NonlossAt c) := by
  constructor
  · intro h
    exact ⟨_,extractWith (T := fun _ => NonlossAt c) (n := n) (fun _ p => (complete_step c p).mp)
      (fun i p => selected (T := fun _ => NonlossAt c) (n := i) (g := p)) h⟩
  · rintro ⟨π,pre,leaves⟩
    exact fixed_suffices pre leaves

theorem exact_root (whiteDepth blackDepth : Nat) :
    (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
      (∃ π, Covers .white π whiteDepth initial (NonlossAt .white)) ∧
      (∃ π, Covers .black π blackDepth initial (NonlossAt .black)) :=
  and_congr (exact_cut .white _ _) (exact_cut .black _ _)

/-- Each edge consumes at least one unit of the existing proven game horizon. -/
theorem boundary_horizon {c : Color} {π : Policy} {n : Nat} {g h : Game}
    (path : Boundary c π n g h) :
    ChessFiniteHorizon.horizon h + n ≤ ChessFiniteHorizon.horizon g := by
  induction path with
  | zero => omega
  | next e _ ih =>
    have dec := ChessFiniteHorizon.horizon_decreases e.live e.legal
    omega

/-- Sufficient remaining search depth makes the explicit selected policy exact for the
full game. Each legal branch ending at the cut has consumed at least n units of horizon. -/
theorem exact_computed (c : Color) (n : Nat) (g : Game) :
    NonlossAt c g ↔ Covers c (computed c (ChessFiniteHorizon.horizon g + 1 - n)) n g (NonlossAt c) := by
  let k := ChessFiniteHorizon.horizon g + 1 - n
  constructor
  · intro h
    obtain ⟨pre,leaves⟩ := (computed_correct c n k g).mp (necessary c _ h)
    refine ⟨pre,fun leaf path => ?_⟩
    have budget := boundary_horizon path
    exact sufficient c k (by dsimp [k]; omega) (leaves leaf path)
  · rintro ⟨pre,leaves⟩
    exact fixed_suffices pre leaves

/-- A one-ply prefix exists for Black in the KQK example. Its cut still contains
the terminal Qg7# history, so a full continuation certificate is impossible. -/
theorem shallow_control :
    Prefix .black (computed .black 0) 1 ChessSearchControls.start ∧
    ¬ ∃ π, Covers .black π 1 ChessSearchControls.start (NonlossAt .black) := by
  constructor
  · apply prefix_of_held
    refine ⟨fun _ => by decide, fun _ => ?_⟩
    rw [if_neg (show ChessSearchControls.start.pos.turn ≠ .black by decide)]
    exact fun _ _ => trivial
  · intro h
    have win := (exact_cut .black 1 _).mpr h
    have accepted := (ChessCompactSearch.search_spec .black 2 ChessSearchControls.start
      (by simp [ChessIrreversible.Past,ChessSearchControls.start])).mpr (necessary .black 2 win)
    rw [← ChessPrunedSearch.solve_eq,ChessSearchControls.rejects_black] at accepted
    contradiction

#print axioms exact_computed
#print axioms computed_correct
#print axioms shallow_control
#print axioms split_bounded
#print axioms fixed_suffices
#print axioms exact_root
end ChessPolicyFrontier
