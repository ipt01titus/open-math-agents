import Geometry2

/-! Local boards for a defence until the second capture. The a-file's
third square and everything farther away may contain arbitrary enemies. -/
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess FirstCapture

-- 0 initial knight formation, 1 same after Rxb1, 2..5 early pawn captures,
-- 6 ...e3 formation, 7 same after Rxb1, 8..11 pawn captures, 12 Nxe2, 13 dxe3,
-- 14 dxe3 followed by Qd2.
abbrev Mode := Fin 15
def early (v : Mode) : Bool := decide (v.val < 6)
def firstPhase (v : Mode) : Bool := v == 0 || v == 6
def exposed (v : Mode) : Bool := v == 3 || v == 4
def double (d : Color) (s : Square) :=
  s = (3,passedRank d) ∨ s = (5,passedRank d)
instance (d : Color) (s : Square) : Decidable (double d s) := by unfold double; infer_instance

abbrev home (d : Color) (f : Fin 8) : Square := (f,homeRank d)
abbrev row (d : Color) (f : Fin 8) : Square := (f,pawnRank d)
abbrev third (d : Color) (f : Fin 8) : Square := (f,passedRank d)
def put (b : Board) (a s : Square) (pc : Piece) : Board :=
  Function.update (Function.update b a none) s (some pc)

def shell (d : Color) (v : Mode) (i : Bool) : Board :=
  let b := if i then put (opening d) (home d 0) (home d 1) ⟨d,.rook⟩ else opening d
  let c := if early v || v == 13 || v == 14 then b else put b (row d 4) (third d 4) ⟨d,.pawn⟩
  match v.val with
  | 2 | 8 => put c (row d 0) (third d 1) ⟨d,.pawn⟩
  | 3 | 9 => put c (row d 2) (third d 3) ⟨d,.pawn⟩
  | 4 | 10 => put c (row d 6) (third d 5) ⟨d,.pawn⟩
  | 5 | 11 => put c (row d 7) (third d 6) ⟨d,.pawn⟩
  | 12 => put c (third d 2) (row d 4) ⟨d,.knight⟩
  | 13 => put c (row d 3) (third d 4) ⟨d,.pawn⟩
  | 14 => put (put c (row d 3) (third d 4) ⟨d,.pawn⟩) (home d 3) (row d 3) ⟨d,.queen⟩
  | _ => c

def localEq (d : Color) (b c : Board) := ∀ x, inside d x → b x = c x
instance (d : Color) (b c : Board) : Decidable (localEq d b c) := by unfold localEq; infer_instance
def away (d : Color) (b : Board) := ∀ x, ¬ inside d x → (b x).map Piece.color ≠ some d
def ok (d : Color) (b : Board) :=
  (∀ x, inside d x → (b x).map Piece.color ≠ some d.other) ∧
  (∀ x, b x = some ⟨d,.king⟩ → x = ksq d) ∧ blocked d b

instance (d : Color) (b : Board) : Decidable (ok d b) := by unfold ok; infer_instance

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536
theorem shell_ok (d : Color) : ∀ (v : Mode) (i : Bool), ok d (shell d v i) := by
  cases d <;> decide +kernel

structure Fits (d : Color) (b c : Board) : Prop where
  eq : localEq d b c
  remote : away d c

structure State (d : Color) (v : Mode) (i : Bool) (p : Position) : Prop where
  turn : p.turn = d.other
  ep : p.enPassant = none
  fit : Fits d (shell d v i) p.board
  sparse : v = 0 → Sparse d p.board
  clear : exposed v = true → ∀ a, strike d a → p.board a ≠ some ⟨d.other,.knight⟩

theorem init {d : Color} {p : Position} (h : StartPos d p) : State d 0 false p := by
  obtain ⟨t,e,b,s⟩ := h
  refine ⟨t,e,⟨?_,?_⟩,fun _ => s,by intro eq; contradiction⟩
  · intro x hn
    have := b x
    rw [if_pos hn] at this
    exact this.symm
  · intro x hn
    have := b x
    rwa [if_neg hn] at this

theorem near_of {d : Color} {x : Square} (h : inside d x) : near d x := by
  rcases h with a|a|a
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr a.1)

theorem zone {d : Color} {b c : Board} (o : ok d b) (e : localEq d b c) :
    ∀ x pc, c x = some pc → pc.color = d.other → ¬ inside d x := by
  intro x pc eq col h
  exact o.1 x h (by rw [e x h,eq,Option.map_some,col])

theorem one {d : Color} {b c : Board} (o : ok d b) (h : Fits d b c) : lone d c := by
  intro x e
  by_cases a : inside d x
  · exact o.2.1 x ((h.eq _ a).trans e)
  exact (h.remote x a (by rw [e]; rfl)).elim

end TwoCapture
