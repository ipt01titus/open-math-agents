import OwnOpening

/-! A capture-free route to the two-knight shell. Every opposing
landing before the double-knight combination is outside the protected
area. Both orders of the two knight captures work. -/
namespace OwnCaptures.Twin
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessBoundedSearch
open ChessExecutable ChessMoveDecisions TwoCapture

abbrev mv (f r g s : Fin 8) : Move := ⟨(f,r),(g,s),none⟩

def buildup : Color → List Move
  | .black =>
    [mv 3 1 3 2,mv 6 7 7 5,mv 2 0 6 4,mv 1 7 2 5,
     mv 1 0 2 2,mv 4 6 4 5,mv 2 2 3 4,mv 0 7 1 7,
     mv 6 0 5 2,mv 1 7 0 7,mv 5 2 3 3,mv 0 7 1 7,
     mv 3 3 1 4,mv 1 7 0 7]
  | .white =>
    [mv 6 0 7 2,mv 3 6 3 5,mv 1 0 2 2,mv 2 7 6 3,
     mv 4 1 4 2,mv 1 7 2 5,mv 0 0 1 0,mv 2 5 3 3,
     mv 1 0 0 0,mv 6 7 5 5,mv 0 0 1 0,mv 5 5 3 4,
     mv 1 0 0 0,mv 3 4 1 3,mv 0 0 1 0]

def waitMove (d : Color) (n : Nat) : Move :=
  match n with
  | 0 => FirstCapture.first d
  | 1 => toC d
  | 2 => ⟨row d 4,third d 4,none⟩
  | _ => if n % 2 = 1 then ⟨home d 0,home d 1,none⟩
         else ⟨home d 1,home d 0,none⟩

def sameMove (a b : Move) : Prop :=
  a.src = b.src ∧ a.dst = b.dst ∧ a.promotion = b.promotion

instance (a b : Move) : Decidable (sameMove a b) := by unfold sameMove; infer_instance

theorem sameMove.eq {a b : Move} (s : sameMove a b) : a = b := by
  obtain ⟨x,y,z⟩ := s
  cases a; cases b
  simp only at x y z
  rw [x,y,z]

def Follows (d : Color) (g : Game) (n : Nat) : List Move → Prop
  | [] => True
  | m::ms => Legal g.pos m ∧ ¬ capture g.pos m ∧
      (if g.pos.turn = d then sameMove m (waitMove d n) else ¬ TwoCapture.inside d m.dst) ∧
      Follows d (g.next m) (if g.pos.turn = d then n+1 else n) ms

instance decideFollows (d : Color) (g : Game) (n : Nat) :
    (l : List Move) → Decidable (Follows d g n l)
  | [] => by rw [Follows]; infer_instance
  | m::ms => by
    rw [Follows]
    letI := decideFollows d (g.next m) (if g.pos.turn = d then n+1 else n) ms
    infer_instance

def before (d : Color) := (buildup d).foldl Game.next initial

def jump (d : Color) (i : Bool) : Move :=
  ⟨(if i then 3 else 1, if d = .black then 4 else 3),row d 2,none⟩

def forced (d : Color) : Move := ⟨home d 3,row d 2,none⟩

def checkTrap (d : Color) (i : Bool) (p : Position) : Prop :=
  let q := play p (jump d i)
  let r := play q (forced d)
  p.turn = d.other ∧ Legal p (jump d i) ∧ capture p (jump d i) ∧
  InCheck q.board d ∧ Legal q (forced d) ∧ capture q (forced d) ∧
  (∀ m, Legal q m → sameMove m (forced d)) ∧
  Legal r (jump d (!i)) ∧ capture r (jump d (!i)) ∧ Checkmate (play r (jump d (!i)))

instance (d : Color) (i : Bool) (p : Position) : Decidable (checkTrap d i p) := by
  unfold checkTrap
  dsimp only
  infer_instance

def atRook (d : Color) := decide (d = .white)

set_option maxHeartbeats 20000000
set_option maxRecDepth 65536

theorem checked (d : Color) (i : Bool) : checkTrap d i (before d).pos := by
  cases d <;> cases i <;> decide +kernel

theorem approach (d : Color) : Follows d initial 0 (buildup d) := by
  cases d <;> decide +kernel

theorem atShell (d : Color) : State d 6 (atRook d) (before d).pos := by
  refine ⟨?_,?_,⟨?_,?_⟩,fun e => ?_,fun e => ?_⟩
  · cases d <;> decide +kernel
  · cases d <;> decide +kernel
  · cases d <;> decide +kernel
  · unfold away; cases d <;> decide +kernel
  · contradiction
  · contradiction

def key (d : Color) (p : Position) : Color × List (Option Piece) :=
  (p.turn, ([(3,1),(2,0),(1,0),(2,2),(6,0),(5,2),(3,3),(2,6)] : List Square).map
    (fun s => p.board (s.1, if d = .black then s.2 else 7-s.2)))

theorem key_same (d : Color) {p q : Position} (h : Same p q) : key d p = key d q := by
  simp only [key,h.1,h.2.1]

def middle (d : Color) (i : Bool) := ((before d).next (jump d i)).next (forced d)

theorem distinct (d : Color) (i : Bool) :
    (((middle d i).pos :: (middle d i).earlier).map (key d)).Nodup := by
  cases d <;> cases i <;> decide +kernel

#print axioms approach
#print axioms checked
#print axioms atShell
#print axioms distinct
end OwnCaptures.Twin
