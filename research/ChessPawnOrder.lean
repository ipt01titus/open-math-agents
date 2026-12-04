import ChessRestart
import ChessOpeningReturns
import ChessClockRoot
import ChessClockSame

/-! Interchange two White pawn pushes on distinct files around one Black
opening move. The official notion of Same handles a useless en-passant field. -/
namespace ChessPawnOrder
open OMA.S_wp_first_move_advantage_in_chess ChessBlackOpeningPolicy ChessOpeningReturns
open ChessBareKing ChessMoveDecisions ChessExecutable ChessIrreversible
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

def pawn (i : Fin 16) := opener ⟨i.val,by omega⟩
def middle (i : Fin 16) (b : Fin 20) := (initial.next (pawn i)).next (answer b)
def line (i : Fin 16) (b : Fin 20) (j : Fin 16) := (middle i b).next (pawn j)

def Inert (p : Position) := p.turn = .black ∧
  (∀ s : Square, p.enPassant = some s → s.2.val = 2) ∧
  (∀ s : Square, p.board s = some ⟨.black,.pawn⟩ → 4 ≤ s.2.val)

theorem no_ep {p : Position} (h : Inert p) (s : Square) : ¬ EnPassantPossible p s := by
  rintro ⟨marker,m,legal,rfl,own⟩
  obtain ⟨turn,low,high⟩ := h
  rw [turn] at own
  have above := high _ own
  have below := low _ marker
  obtain ⟨pc,src,_,_,how⟩ := legal.1
  rw [own] at src
  cases Option.some.inj src
  simp only [if_true] at how
  obtain ⟨simple,_⟩ := how
  rcases simple with one | two | diag
  · have eq := one.2.1
    simp only [rankOf,turn,forward] at eq
    omega
  · have eq := two.2.2.1
    have row := congrArg Fin.val two.2.1
    simp only [rankOf,turn,forward] at eq
    rw [turn] at row
    change m.src.2.val = 6 at row
    omega
  · have eq := diag.1.2
    simp only [rankOf,turn,forward] at eq
    omega

def strip (p : Position) : Position := {p with enPassant := none}

def inertTest (p : Position) : Bool :=
  decide (p.turn = .black) &&
    (match p.enPassant with | none => true | some s => decide (s.2.val = 2)) &&
    squares.all (fun s => decide (4 ≤ s.2.val) || decide (p.board s ≠ some ⟨.black,.pawn⟩))

theorem inert_sound {p : Position} (yes : inertTest p = true) : Inert p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨t,ep⟩ := Bool.and_eq_true_iff.mp a
  refine ⟨of_decide_eq_true t,?_,?_⟩
  · intro s hs
    simpa only [hs,decide_eq_true_eq] using ep
  · intro s hs
    have covers : ∀ z : Square, z ∈ squares := by decide
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp b _ (covers s)) with high | no
    · exact of_decide_eq_true high
    · exact ((of_decide_eq_true no) hs).elim

theorem same {p q : Position} (eq : strip p = strip q) (a : Inert p) (b : Inert q) : Same p q :=
  ⟨(congrArg Position.board eq : (strip p).board = (strip q).board),(congrArg Position.turn eq : (strip p).turn = (strip q).turn),(congrArg Position.castleShort eq : (strip p).castleShort = (strip q).castleShort),
    (congrArg Position.castleLong eq : (strip p).castleLong = (strip q).castleLong), fun s => iff_of_false (no_ep a s) (no_ep b s)⟩

def certificate (i : Fin 16) (b : Fin 20) (j : Fin 16) : Bool :=
  if (pawn i).src.1 = (pawn j).src.1 then true else
    decide (Legal (middle i b).pos (pawn j)) &&
      decide ((line i b j).clock = 0) && inertTest (line i b j).pos &&
      ChessSafetyGraph.posEq (strip (line i b j).pos) (strip (line j b i).pos)

theorem from_cert (i j : Fin 16) (b : Fin 20) (diff : (pawn i).src.1 ≠ (pawn j).src.1)
    (yes : certificate i b j = true) (rev : certificate j b i = true) (c : Color) :
    ChessRestart.Safe c (line i b j) ↔ ChessRestart.Safe c (line j b i) := by
  simp only [certificate,if_neg diff,Bool.and_eq_true,decide_eq_true_eq] at yes
  simp only [certificate,if_neg (Ne.symm diff),Bool.and_eq_true,decide_eq_true_eq] at rev
  have past (a : Fin 16) : Past (middle a b) := by
    obtain ⟨w,k⟩ := indexed (⟨a.val,by omega⟩ : Fin 20) b
    exact past_next (past_next initial_past w) k
  have eq := same (ChessSafetyGraph.posEq_sound yes.2) (inert_sound yes.1.2) (inert_sound rev.1.2)
  exact (ChessClockRoot.after_reset (past i) yes.1.1.1 yes.1.1.2 c).trans
    ((not_congr (ChessClockSame.attack_iff (c := c) (k := 0) eq)).trans
    (ChessClockRoot.after_reset (past j) rev.1.1.1 rev.1.1.2 c).symm)

#print axioms from_cert
end ChessPawnOrder
