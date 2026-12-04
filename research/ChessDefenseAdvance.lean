import ChessBlackThreatsF6
import ChessBlackOpeningPolicy
import ChessSparseCandidates
import ChessGuardedLine
import ChessBareBoard

namespace ChessDefenseAdvance
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessBlackOpeningPolicy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def nf6 : Move := ⟨(6,7),(5,5),none⟩
def packed (word : Nat) (c : Color) (ws bs wl bl : Bool) (ep : Option Square) : Position :=
  ⟨fun s => ChessBareStrategy.unpackPiece ((word >>> (4*(s.2.val*8+s.1.val))) % 16), c,
    (fun t => if t = .white then ws else bs), (fun t => if t = .white then wl else bl), ep⟩
def response (p : Position) : Move :=
  if p.board (2,6) = some ⟨.white,.knight⟩ then ⟨(3,7),(2,6),none⟩ else
  if p.board (3,5) = some ⟨.white,.knight⟩ then ⟨(4,6),(3,5),none⟩ else
  if p.board (5,5) = some ⟨.white,.knight⟩ then ⟨(6,6),(5,5),none⟩ else
  if (p.board (3,6)).map Piece.color = some .white then ⟨(4,7),(3,6),none⟩ else
  if (p.board (5,6)).map Piece.color = some .white then ⟨(4,7),(5,6),none⟩ else
  if p.board (7,4) = some ⟨.white,.queen⟩ ∧ p.board (2,3) = some ⟨.white,.bishop⟩
    then ⟨(5,5),(7,4),none⟩ else ⟨(7,7),(6,7),none⟩

def escapes (p : Position) : Bool :=
  (ChessSparseCandidates.candidates p).any (fun m => decide (Legal p m))

def exactOne (p : Position) : Bool :=
  (ChessSparseCandidates.candidates p).all fun m =>
    !decide (PseudoLegal p m) ||
    !decide (InCheck (play p m).board (play p m).turn) || escapes (play p m)

def leaf (p : Position) : Bool :=
  decide (p.turn = .white ∧ p.enPassant = none) &&
    (ChessBlackThreatsF6.check p || exactOne p)

theorem leaf_sound {p : Position} (yes : leaf p = true) {m : Move} (hm : Legal p m) :
    ¬ Checkmate (play p m) := by
  obtain ⟨header,checked⟩ := Bool.and_eq_true_iff.mp yes
  rcases Bool.or_eq_true_iff.mp checked with fast | slow
  · obtain ⟨turn,ep⟩ := of_decide_eq_true header
    exact ChessBlackThreatsF6.check_sound turn ep fast hm
  · have one := List.all_eq_true.mp slow m (ChessSparseCandidates.covers hm)
    simp only [hm.1,decide_true,Bool.not_true,Bool.false_or,Bool.or_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not] at one
    rintro ⟨check,noMove⟩
    rcases one with notCheck | escape
    · exact notCheck check
    · obtain ⟨r,_,valid⟩ := List.any_eq_true.mp escape
      exact noMove ⟨r,of_decide_eq_true valid⟩

def third (p : Position) : Bool :=
  (ChessSparseCandidates.candidates p).all fun m =>
    !decide (PseudoLegal p m) ||
      (let q := play p m
       decide (Legal q (response q)) && leaf (play q (response q)))

def cachedThird (p : Position) : Bool :=
  (ChessSparseCandidates.candidates p).all fun m =>
    !decide (PseudoLegal p m) ||
      (let q := ChessPrunedSearch.snapshot (play p m)
       decide (Legal q (response q)) &&
         leaf (ChessPrunedSearch.snapshot (play q (response q))))

theorem cachedThird_eq (p : Position) : cachedThird p = third p := by
  simp only [cachedThird,third,ChessPrunedSearch.snapshot_eq]

theorem third_sound {p : Position} (yes : third p = true) {m : Move} (hm : Legal p m) :
    Legal (play p m) (response (play p m)) ∧
    ∀ w, Legal (play (play p m) (response (play p m))) w →
      ¬ Checkmate (play (play (play p m) (response (play p m))) w) := by
  have passed := List.all_eq_true.mp yes m (ChessSparseCandidates.covers hm)
  simp only [hm.1,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true] at passed
  exact ⟨of_decide_eq_true passed.1, fun _ hw => leaf_sound passed.2 hw⟩

def sameMove (a b : Move) : Bool :=
  decide (a.src = b.src ∧ a.dst = b.dst ∧ a.promotion = b.promotion)

theorem sameMove_eq {a b : Move} (yes : sameMove a b = true) : a = b := by
  obtain ⟨src,dst,prom⟩ := of_decide_eq_true yes
  cases a; cases b; congr

def Prefix (i : Fin 20) : Prop :=
  let p := play initial.pos (opener i)
  Legal p knightOut ∧ ∀ b, Legal (play p knightOut) b →
    Legal (play (play p knightOut) b) nf6 ∧
      third (play (play (play p knightOut) b) nf6) = true

private theorem mate_free {g : Game} (turn : g.pos.turn = .black) (safe : ¬ Checkmate g.pos) :
    ChessBoundedSearch.Held .black 2 g := by
  apply (ChessHorizonParity.skip_last .black 1 g
    (by simp [ChessHorizonParity.turnAfter,turn,Color.other])).mpr
  refine ⟨fun hm => (safe hm).elim, fun active => ?_⟩
  rw [if_pos turn]
  have existsMove : ∃ m, Legal g.pos m := by
    by_contra absent
    by_cases check : InCheck g.pos.board g.pos.turn
    · exact safe ⟨check,absent⟩
    · exact active.2.1 ⟨check,absent⟩
  obtain ⟨m,hm⟩ := existsMove
  exact Or.inr ⟨m,hm,True.intro⟩

theorem root_of_prefix (all : ∀ i, Prefix i) : ChessBoundedSearch.Held .black 9 initial := by
  apply white_all rfl
  intro a ha
  obtain ⟨i,rfl⟩ := every_opener ha
  obtain ⟨out,next⟩ := all i
  apply black_pick rfl out
  apply white_all rfl
  intro b hb
  obtain ⟨nf,th⟩ := next b hb
  apply black_pick rfl nf
  apply white_all rfl
  intro c hc
  obtain ⟨reply,noMate⟩ := third_sound th hc
  apply black_pick rfl reply
  apply white_all rfl
  intro w hw
  exact mate_free rfl (noMate w hw)

#print axioms leaf_sound
#print axioms third_sound
#print axioms root_of_prefix
end ChessDefenseAdvance
