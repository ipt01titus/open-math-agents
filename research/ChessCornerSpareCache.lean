import ChessCornerReserve
import ChessMasterTabResult

namespace ChessCornerSpareCache
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMasterRookPawn
open ChessCornerReserve ChessRestart ChessBareKing

private abbrev f := Frame.whiteA
private instance (s : Square) : Decidable (far s) := by unfold far; infer_instance
private instance (s : Square) : Decidable (cone s) := by unfold cone; infer_instance
private instance (s : Square) (pc : Piece) : Decidable (Spare s pc) := by unfold Spare; infer_instance
private instance (s : Square) : Decidable (f.zone s) := by unfold Frame.zone; infer_instance
private instance (s : Square) : Decidable (f.pawn s) := by unfold Frame.pawn; infer_instance
private instance (s : Square) (pc : Piece) : Decidable (f.normal s pc) := by unfold Frame.normal; infer_instance
private instance (s : Square) (pc : Piece) (c : Color) : Decidable (f.attackerAt c s pc) := by unfold Frame.attackerAt; infer_instance

def pieceOK (p : Position) (k x y z s : Square) : Bool :=
  match p.board s with
  | none => true
  | some pc => if pc.color = .black then
        decide ((s = k ∧ pc.kind = .king) ∨ (Spare s pc ∧ (s = x ∨ s = y ∨ s = z)))
      else decide (f.attackerAt p.turn s pc)

def check (p : Position) (k x y z : Square) :=
  decide (p.board k = some ⟨.black,.king⟩ ∧ f.zone k) &&
  decide (p.castleShort .white = false ∧ p.castleLong .white = false ∧ (p.turn = .white → p.enPassant = none)) &&
  (match p.enPassant with | none => true | some t => decide (t.1 = 0)) &&
  squares.all (pieceOK p k x y z) && !decide (InCheck p.board p.turn.other)

theorem sound {p : Position} {k x y z} (yes : check p k x y z = true) : Shelter p k := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at yes
  obtain ⟨⟨⟨⟨⟨king,zone⟩,sh,lo,ep⟩,token⟩,all⟩,safe⟩ := yes
  have every : ∀ s : Square, s ∈ squares := by decide
  have black {s pc} (on : p.board s = some pc) (col : pc.color = .black) :
      (s = k ∧ pc.kind = .king) ∨ (Spare s pc ∧ (s = x ∨ s = y ∨ s = z)) := by
    simpa [pieceOK,on,col] using List.all_eq_true.mp all s (every s)
  refine ⟨zone,king,fun _ _ a c => (black a c).imp id And.left,?_,sh,lo,ep,safe,?_,?_⟩
  · intro s pc on white
    have wh : pc.color = .white := white
    simpa [pieceOK,on,wh] using List.all_eq_true.mp all s (every s)
  · refine ⟨x,y,z,fun _ _ on col nk => ?_⟩
    exact ((black on col).resolve_left (fun h => nk h.2)).2
  · intro t h
    simpa [h] using token

def hit (p : Position) : Bool :=
  if p.castleShort .white || p.castleLong .white then false else
  let extras := squares.filter (fun s => match p.board s with
    | some pc => decide (pc.color = .black ∧ pc.kind ≠ .king) | none => false)
  (ChessMasterCornerCache.area f).any (fun k => check p k (extras[0]?.getD k) (extras[1]?.getD k) (extras[2]?.getD k))

theorem safe {g : Game} (yes : hit g.pos = true) : Safe .black g := by
  unfold hit at yes
  split at yes
  · contradiction
  · obtain ⟨_,_,pass⟩ := List.any_eq_true.mp yes
    exact nonloss (sound pass)

def cache : ChessCachedSearch.Cache where
  hit c p := match c with
    | .black => hit p || ChessMasterCornerCache.hit p
    | .white => ChessMasterCornerCache.hit p
  sound c p h := by
    cases c with
    | white => exact (ChessMasterCornerCache.nonloss h).1
    | black =>
      rcases Bool.or_eq_true_iff.mp h with e | e
      · exact safe e
      · exact (ChessMasterCornerCache.nonloss e).2

open ChessMasterTab
theorem historicalBlack {g : Game} (pos : g.pos ∈ [p140,p141,p142,p143,p144]) : Safe .black g := by
  apply safe
  exact List.all_eq_true.mp (show [p140,p141,p142,p143,p144].all hit = true from by decide +kernel) _ pos

theorem black139 {g : Game} (pos : g.pos = p139) : Safe .black g := by
  let m : Move := ⟨(5,4),(7,3),none⟩
  apply ChessMasterRoot.fold (Step.pick (g := g) (m := m) (by rw [pos]; decide) (pos ▸ (show Legal p139 m by decide)) ?_)
  apply historicalBlack
  change play g.pos m ∈ _
  rw [pos,show play p139 m = p140 from ChessSafetyGraph.posEq_sound (by decide)]
  simp

theorem drawBeforeCapture {g : Game} (pos : g.pos = p144) : Safe .white g ∧ Safe .black g := by
  refine ⟨?_,historicalBlack (by simp [pos])⟩
  let m : Move := ⟨(5,1),(7,3),none⟩
  have legal : Legal p144 m := by decide
  apply ChessMasterRoot.fold (Step.pick (g := g) (m := m) (by rw [pos]; decide) (pos ▸ legal) ?_)
  apply (ChessMasterTabResult.result_from_board (g := g.next m) ?_).1
  have eq : play p144 m = p145 := ChessSafetyGraph.posEq_sound (by decide)
  change play g.pos m ∈ _
  rw [pos,eq]
  simp [ChessMasterTabResult.boards]

#print axioms historicalBlack
#print axioms drawBeforeCapture
end ChessCornerSpareCache
