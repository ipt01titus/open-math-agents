import ClosedGraphs
import Bellman
import StaticEquivalence

/-! Completeness of the concrete checker, conditional on the accepted
H3 termination bound. This uses a mathematical enumeration of all
positions; it is not intended to materialize the enormous enumeration.
Verification of a supplied covering graph needs no H3. -/
namespace ChessStaticThreshold
open ChessB7Rules ChessB7Decisions

def optPieces : List (Option Piece) :=
  [none,
   some ⟨.white,.pawn⟩,some ⟨.white,.knight⟩,some ⟨.white,.bishop⟩,
   some ⟨.white,.rook⟩,some ⟨.white,.queen⟩,some ⟨.white,.king⟩,
   some ⟨.black,.pawn⟩,some ⟨.black,.knight⟩,some ⟨.black,.bishop⟩,
   some ⟨.black,.rook⟩,some ⟨.black,.queen⟩,some ⟨.black,.king⟩]

theorem optPieces_all (pc : Option Piece) : pc ∈ optPieces := by
  rcases pc with _ | ⟨col,k⟩
  · simp [optPieces]
  · cases col <;> cases k <;> simp [optPieces]

def boardsOn : List Square → List Board
  | [] => [fun _ => none]
  | s::ss => (boardsOn ss).flatMap fun b =>
    optPieces.map fun v => boardUpdate b s v

theorem boardsOn_cover (ss : List Square) (b : Board) :
    ∃ c ∈ boardsOn ss, ∀ s ∈ ss, c s = b s := by
  induction ss with
  | nil => exact ⟨fun _ => none,by simp [boardsOn],by simp⟩
  | cons s ss ih =>
    obtain ⟨c,hc,eq⟩ := ih
    refine ⟨boardUpdate c s (b s),?_,?_⟩
    · exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨b s,optPieces_all _,rfl⟩⟩
    · intro t ht
      by_cases h : s = t
      · subst t
        simp [boardUpdate]
      · have ht' : t ∈ ss := by
          rcases List.mem_cons.mp ht with rfl | m
          · exact (h rfl).elim
          · exact m
        simp [boardUpdate,Ne.symm h,eq t ht']

theorem boards_all (b : Board) : b ∈ boardsOn allSq22 := by
  obtain ⟨c,hc,eq⟩ := boardsOn_cover allSq22 b
  have e : c=b := funext fun s => eq s (mem_sq22 s)
  rwa [e] at hc

def colors22 : List Color := [.white,.black]
theorem colors22_all (c : Color) : c ∈ colors22 := by cases c <;> simp [colors22]

def bools22 : List Bool := [false,true]
theorem bools22_all (b : Bool) : b ∈ bools22 := by cases b <;> simp [bools22]

def flags22 : List (Color → Bool) :=
  bools22.flatMap fun w => bools22.map fun b => fun col => if col = .white then w else b

theorem flags22_all (f : Color → Bool) : f ∈ flags22 := by
  apply List.mem_flatMap.mpr
  refine ⟨f .white,bools22_all _,List.mem_map.mpr ⟨f .black,bools22_all _,?_⟩⟩
  funext col
  cases col <;> simp

def ep22 : List (Option Square) := none :: allSq22.map some
theorem ep22_all (x : Option Square) : x ∈ ep22 := by
  cases x with
  | none => simp [ep22]
  | some s => exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨s,mem_sq22 s,rfl⟩))

def allPositions22 : List Position :=
  (boardsOn allSq22).flatMap fun b =>
  colors22.flatMap fun c =>
  flags22.flatMap fun sh =>
  flags22.flatMap fun lo =>
  ep22.map fun ep => ⟨b,c,sh,lo,ep⟩

theorem positions22_all (p : Position) : p ∈ allPositions22 := by
  exact List.mem_flatMap.mpr ⟨p.board,boards_all _,List.mem_flatMap.mpr
    ⟨p.turn,colors22_all _,List.mem_flatMap.mpr
      ⟨p.castleShort,flags22_all _,List.mem_flatMap.mpr
        ⟨p.castleLong,flags22_all _,List.mem_map.mpr
          ⟨p.enPassant,ep22_all _,by cases p; rfl⟩⟩⟩⟩⟩

def exactRows22 (T : Position → Nat) : List ClockRow :=
  allPositions22.filterMap fun p => if T p ≤ 100 then some ⟨p,T p⟩ else none

theorem exactRow_mem (T : Position → Nat) (p : Position) (h : T p ≤ 100) :
    (⟨p,T p⟩ : ClockRow) ∈ exactRows22 T := by
  exact List.mem_filterMap.mpr ⟨p,positions22_all p,by simp [h]⟩

theorem exactRow_spec (T : Position → Nat) (a : ClockRow) (h : a ∈ exactRows22 T) :
    a.c = T a.p ∧ a.c ≤ 100 := by
  obtain ⟨p,_,eq⟩ := List.mem_filterMap.mp h
  by_cases hp : T p ≤ 100
  · simp only [if_pos hp,Option.some.injEq] at eq
    subst a
    exact ⟨rfl,hp⟩
  · simp [hp] at eq

theorem exactRows_cover (T : Position → Nat)
    (character : ∀ p c, c ≤ 100 → (T p ≤ c ↔ Safe p c))
    (p : Position) (c : Nat) (cap : c ≤ 100) (safe : Safe p c) :
    ClockCovers (exactRows22 T) p c := by
  have le := (character p c cap).mpr safe
  exact ⟨⟨p,T p⟩,exactRow_mem T p (Nat.le_trans le cap),rfl,le⟩

theorem clock_after_cap (p : Position) (c : Nat) (m : Move) (small : c < 100) :
    afterClock p c m ≤ 100 := by
  simp only [afterClock,Game.next]
  split <;> omega

theorem exactRows_good (T : Position → Nat)
    (character : ∀ p c, c ≤ 100 → (T p ≤ c ↔ Safe p c)) :
    clockGraphB (exactRows22 T) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨eq,cap⟩ := exactRow_spec T a ha
  have safe : Safe a.p a.c := (character _ _ cap).mp (by omega)
  obtain ⟨nm,rule⟩ := (safe_iff _ _).mp safe
  apply (clockRowB_iff _ _).mpr
  refine ⟨nm,fun small => ?_⟩
  specialize rule small
  by_cases turn : a.p.turn = .black <;> simp only [turn,↓reduceIte] at rule ⊢
  · intro has
    obtain ⟨m,hm,ok⟩ := rule has
    exact ⟨m,hm,exactRows_cover T character _ _ (clock_after_cap _ _ _ small) ok⟩
  · intro m hm
    exact exactRows_cover T character _ _ (clock_after_cap _ _ _ small) (rule m hm)

theorem concrete_graph_iff (bounds : H3) :
    H2 ↔ ∃ rows : List ClockRow, clockGraphB rows = true ∧
      clockCoverB rows initial.pos 0 = true := by
  constructor
  · intro h
    obtain ⟨T,_,character⟩ := exact_spec_exists
    have root := safe_of_guarantee (guarantee_of_H2 bounds h)
    exact ⟨exactRows22 T,exactRows_good T character,
      (clockCoverB_iff _ _ _).mpr (exactRows_cover T character _ _ (by decide) root)⟩
  · rintro ⟨rows,good,root⟩
    exact concrete_graph_H2 rows good root

#print axioms positions22_all
#print axioms exactRows_good
#print axioms concrete_graph_iff
end ChessStaticThreshold
