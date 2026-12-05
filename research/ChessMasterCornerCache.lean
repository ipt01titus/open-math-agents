import ChessMasterRookPawn
import ChessCachedSearch

namespace ChessMasterCornerCache
open OMA.S_wp_first_move_advantage_in_chess ChessMasterRookPawn ChessExecutable ChessMoveDecisions
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private instance (f : Frame) (s : Square) : Decidable (f.zone s) := by unfold Frame.zone; infer_instance
private instance (f : Frame) (s : Square) : Decidable (f.pawn s) := by unfold Frame.pawn; infer_instance
private instance (f : Frame) (s : Square) (pc : Piece) : Decidable (f.normal s pc) := by unfold Frame.normal; infer_instance
private instance (f : Frame) (c : Color) (s : Square) (pc : Piece) : Decidable (f.attackerAt c s pc) := by unfold Frame.attackerAt; infer_instance

def squareOK (f : Frame) (p : Position) (k s : Square) : Bool :=
  match p.board s with
  | none => true
  | some pc => if pc.color = f.strong.other then decide (s = k ∧ pc.kind = .king) else decide (f.attackerAt p.turn s pc)

def check (f : Frame) (p : Position) (k : Square) : Bool :=
  decide (p.board k = some ⟨f.strong.other,.king⟩) && decide (f.zone k) &&
  decide (p.castleShort f.strong = false ∧ p.castleLong f.strong = false ∧ (p.turn = f.strong → p.enPassant = none)) &&
  squares.all (squareOK f p k) && !decide (InCheck p.board p.turn.other)

theorem sound {f : Frame} {p : Position} {k} (pass : check f p k = true) : f.Shelter p k := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at pass
  obtain ⟨⟨⟨⟨king,zone⟩,sh,lo,ep⟩,all⟩,safe⟩ := pass
  have sq : ∀ s : Square, s ∈ squares := by decide
  refine ⟨zone,king,?_,?_,sh,lo,ep,safe⟩
  · intro s pc on col
    simpa [squareOK,on,col] using List.all_eq_true.mp all s (sq s)
  · intro s pc on col
    have ne : f.strong ≠ f.strong.other := by cases f <;> decide
    simpa [squareOK,on,col,ne] using List.all_eq_true.mp all s (sq s)

def area : Frame → List Square
  | .whiteA => [(0,7),(0,6),(1,7),(1,6)]
  | .whiteH => [(7,7),(7,6),(6,7),(6,6)]
  | .blackA => [(0,0),(0,1),(1,0),(1,1)]
  | .blackH => [(7,0),(7,1),(6,0),(6,1)]

def hit (p : Position) := ([.whiteA,.whiteH,.blackA,.blackH] : List Frame).any
  (fun f => (area f).any (check f p))
theorem nonloss {g : Game} (yes : hit g.pos = true) :
    ChessRestart.Safe .white g ∧ ChessRestart.Safe .black g := by
  obtain ⟨f,_,yes⟩ := List.any_eq_true.mp yes
  obtain ⟨_,_,pass⟩ := List.any_eq_true.mp yes
  have both := fortress (g := g) (sound pass)
  cases f <;> first | exact both | exact ⟨both.2,both.1⟩

def cache : ChessCachedSearch.Cache where
  hit _ p := hit p
  sound c p h := by
    have both := nonloss (g := ChessHistoryDominance.fresh p) h
    cases c with
    | white => exact both.1
    | black => exact both.2

#print axioms nonloss
end ChessMasterCornerCache
