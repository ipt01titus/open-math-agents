import Geometry
/-! An opponent-turn invariant and a finite check of the first knight move. -/
namespace FirstCapture
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions

def capture (p : Position) (m : Move) : Prop :=
  p.board m.dst ≠ none ∨ (p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1)
instance (p : Position) (m : Move) : Decidable (capture p m) := by unfold capture; infer_instance

instance decCrit (d : Color) (s : Square) : Decidable (critical d s) := by
  unfold critical; infer_instance

def post (d : Color) (s : Square) (k : Kind) : Prop :=
  (s.2 = pawnRank d ∧ k = .pawn) ∨
  (s = (3, homeRank d) ∧ k = .queen) ∨
  (s = (5, homeRank d) ∧ k = .bishop) ∨
  (s = (7, passedRank d) ∧ k = .knight)
def spot (d : Color) (i : Bool) : Square :=
  if i then (0,passedRank d) else (1,homeRank d)
def free (d : Color) (v : Option Piece) := ∀ pc, v = some pc → pc.color ≠ d
def knightOnly (d : Color) (b : Board) :=
  ∀ s pc, b s = some pc → pc.color = d.other → s.2 = homeRank d → pc.kind = .knight
def lone (d : Color) (b : Board) := ∀ s, b s = some ⟨d,.king⟩ → s = ksq d
def clearZone (d : Color) (b : Board) :=
  ∀ s pc, b s = some pc → pc.color = d.other → ¬ critical d s

structure Rest (d : Color) (i : Bool) (b : Board) : Prop where
  king : lone d b
  back : knightOnly d b
  guards : ∀ s k, post d s k → b s = some ⟨d,k⟩
  zone : clearZone d b
  knight : b (spot d i) = some ⟨d,.knight⟩
  vacant : free d (b (spot d (!i)))

structure Wall (d : Color) (i : Bool) (p : Position) : Prop where
  turn : p.turn = d.other
  ep : p.enPassant = none
  rest : Rest d i p.board

theorem opp (d : Color) : d.other ≠ d := by cases d <;> decide
theorem opp2 (d : Color) : d.other.other = d := by cases d <;> rfl
theorem opposite {c d : Color} (h : c ≠ d) : c = d.other := by
  revert h; cases c <;> cases d <;> decide

def first (d : Color) : Move := ⟨(6,homeRank d), (7,passedRank d), none⟩
def Ready (d : Color) (p : Position) : Prop :=
  p.turn = d ∧ Legal p (first d) ∧ ¬ capture p (first d) ∧
  let q := play p (first d)
  q.enPassant = none ∧ lone d q.board ∧
  (∀ f, q.board (f,homeRank d) ≠ none → (q.board (f,homeRank d)).map Piece.color = some d) ∧
  (∀ f, q.board (f,pawnRank d) = some ⟨d,.pawn⟩) ∧
  q.board (3,homeRank d) = some ⟨d,.queen⟩ ∧
  q.board (5,homeRank d) = some ⟨d,.bishop⟩ ∧
  q.board (7,passedRank d) = some ⟨d,.knight⟩ ∧
  q.board (3,passedRank d) = none ∧ q.board (5,passedRank d) = none ∧
  q.board (spot d false) = some ⟨d,.knight⟩ ∧ q.board (spot d true) = none

instance (d : Color) (p : Position) : Decidable (Ready d p) := by
  unfold Ready lone; dsimp only; infer_instance

set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
theorem white_ready : Ready .white initial.pos := by decide +kernel
theorem black_ready : ∀ m, Legal initial.pos m →
    ¬ capture initial.pos m ∧ Ready .black (play initial.pos m) := by decide +kernel

theorem beginWall {d : Color} {p : Position} (h : Ready d p) :
    Wall d false (play p (first d)) := by
  obtain ⟨t,_,_,ep,k,b,pawns,q,bis,n,d3,f3,kn,v⟩ := h
  refine ⟨congrArg Color.other t,ep,k,?_,?_,?_,kn,?_⟩
  · rintro ⟨f,r⟩ pc e col hr
    change r = homeRank d at hr
    subst r
    have hc := b f (by rw [e]; simp)
    rw [e,Option.map_some,col] at hc
    exact (opp d (Option.some.inj hc)).elim
  · rintro ⟨f,r⟩ x (⟨hh,rfl⟩|⟨hh,rfl⟩|⟨hh,rfl⟩|⟨hh,rfl⟩)
    · change r = _ at hh
      subst r; exact pawns f
    · rw [hh]; exact q
    · rw [hh]; exact bis
    · rw [hh]; exact n
  · rintro ⟨f,r⟩ pc e col (⟨hr,_⟩|⟨hr,hf|hf⟩)
    · change r = _ at hr
      subst r; rw [pawns] at e
      exact opp d (col.symm.trans (congrArg Piece.color (Option.some.inj e).symm))
    · change r = _ at hr; change f = _ at hf
      subst r f; rw [d3] at e; cases e
    · change r = _ at hr; change f = _ at hf
      subst r f; rw [f3] at e; cases e
  · change free d ((play p (first d)).board (spot d true))
    rw [v]; intro pc e; cases e
end FirstCapture
