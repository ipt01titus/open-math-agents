import LandingBudget
import Decisions

/-! A finite enumeration of the *actual* legal moves, rather than a C++
abstraction. The source and promotion pruning is proved complete. -/
namespace ChessStaticThreshold
open ChessB7Rules ChessB7Decisions

deriving instance DecidableEq for Move

def allSq22 : List Square :=
  (List.finRange 8).flatMap fun f => (List.finRange 8).map fun r => (f,r)

theorem mem_sq22 (s : Square) : s ∈ allSq22 := by
  rcases s with ⟨f,r⟩
  exact List.mem_flatMap.mpr ⟨f, by simp, List.mem_map.mpr ⟨r, by simp, rfl⟩⟩

def promoOptions (p : Position) (pc : Piece) (dst : Square) : List (Option Kind) :=
  if pc.kind = .pawn ∧ dst.2 = lastRank p.turn then
    [some .queen, some .rook, some .bishop, some .knight]
  else [none]

def candidates (p : Position) : List Move :=
  allSq22.flatMap fun s =>
    match p.board s with
    | none => []
    | some pc => if pc.color = p.turn then
        allSq22.flatMap fun t =>
          (promoOptions p pc t).map fun k => ⟨s,t,k⟩
      else []

theorem legal_candidate (p : Position) (m : Move) (h : Legal p m) :
    m ∈ candidates p := by
  obtain ⟨pc,hs,hc,_,hm⟩ := h.1
  have pr : m.promotion ∈ promoOptions p pc m.dst := by
    by_cases hp : pc.kind = .pawn
    · simp only [hp, if_pos] at hm
      by_cases last : m.dst.2 = lastRank p.turn
      · have hr := hm.2
        rw [if_pos last] at hr
        simpa [promoOptions,hp,last] using hr
      · have hr := hm.2
        rw [if_neg last] at hr
        simpa [promoOptions,hp,last] using hr
    · rw [if_neg hp] at hm
      simpa [promoOptions,hp] using hm.1
  unfold candidates
  apply List.mem_flatMap.mpr
  refine ⟨m.src,mem_sq22 _,?_⟩
  rw [hs]
  simp only [if_pos hc]
  apply List.mem_flatMap.mpr
  exact ⟨m.dst,mem_sq22 _,List.mem_map.mpr ⟨m.promotion,pr,by cases m; rfl⟩⟩

def legalMoves (p : Position) : List Move :=
  (candidates p).filter fun m => decide (Legal p m)

theorem mem_legalMoves (p : Position) (m : Move) :
    m ∈ legalMoves p ↔ Legal p m := by
  simp only [legalMoves,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨legal_candidate p m h,h⟩⟩

theorem legal_empty (p : Position) :
    (legalMoves p).isEmpty = true ↔ ¬ ∃ m, Legal p m := by
  constructor
  · intro h ⟨m,hm⟩
    have mem := (mem_legalMoves p m).mpr hm
    cases e : legalMoves p with
    | nil => simp [e] at mem
    | cons hd tl => simp [e] at h
  · intro h
    cases e : legalMoves p with
    | nil => rfl
    | cons hd tl =>
      exfalso
      exact h ⟨hd,(mem_legalMoves p hd).mp (by simp [e])⟩

def blackMateB (p : Position) : Bool :=
  decide (p.turn = .black) && decide (InCheck p.board p.turn) && (legalMoves p).isEmpty

theorem blackMateB_iff (p : Position) :
    blackMateB p = true ↔ Checkmate p ∧ p.turn = .black := by
  simp only [blackMateB,Bool.and_eq_true,decide_eq_true_eq,legal_empty,Checkmate]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨b,c⟩,a⟩,fun ⟨⟨b,c⟩,a⟩ => ⟨⟨a,b⟩,c⟩⟩

def notLostB (p : Position) : Bool := !blackMateB p

theorem notLostB_iff (p : Position) : notLostB p = true ↔ NotLost p := by
  rw [notLostB,Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ (blackMateB p = true)) ↔ NotLost p
  rw [blackMateB_iff]
  unfold NotLost
  exact ⟨fun h a b => h ⟨a,b⟩,fun h ⟨a,b⟩ => h a b⟩

#print axioms legal_candidate
#print axioms mem_legalMoves
#print axioms notLostB_iff
end ChessStaticThreshold
