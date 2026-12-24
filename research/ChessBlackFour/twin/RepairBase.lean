import TwinTrapBase
namespace OwnCaptures.Twin
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessBoundedSearch
open ChessExecutable ChessMoveDecisions

def earlier (d : Color) := ((buildup d).dropLast).foldl Game.next initial

def orient (d : Color) (a b c e : Fin 8) : Move :=
  mv a (if d = .black then b else 7-b) c (if d = .black then e else 7-e)

def strike (d : Color) := orient d 3 7 6 4
def sidestep (d : Color) := orient d 4 7 3 7

def can (p : Position) (m : Move) := capture p m ∧ Legal p m
instance (p m) : Decidable (can p m) := by unfold can; infer_instance

def takes (d : Color) (p : Position) : Prop :=
  can p (orient d 6 4 6 1) ∨ can p (orient d 6 4 3 4) ∨
  can p (orient d 5 7 3 5) ∨ can p (orient d 6 4 5 5) ∨
  can p (orient d 5 6 4 5) ∨ can p (orient d 6 4 1 4)
instance (d p) : Decidable (takes d p) := by unfold takes; infer_instance

def stretch (d : Color) (p : Position) : Prop :=
  ∀ m, Legal p m → takes d (play p m)
instance (d p) : Decidable (stretch d p) := by unfold stretch; infer_instance

def firstStep (d : Color) (p : Position) : Prop :=
  p.turn = d ∧ can p (strike d) ∧
  ∀ m, Legal (play p (strike d)) m →
    takes d (play (play p (strike d)) m) ∨ sameMove m (jump d false) ∨ sameMove m (jump d true)
instance (d p) : Decidable (firstStep d p) := by unfold firstStep; infer_instance

def afterFork (d : Color) (i : Bool) :=
  play (play (earlier d).pos (strike d)) (jump d i)

set_option maxHeartbeats 48000000
set_option maxRecDepth 65536



theorem strike_works (d : Color) : firstStep d (earlier d).pos := by
  cases d <;> decide +kernel

theorem sidestep_works (d : Color) (i : Bool) :
    Legal (afterFork d i) (sidestep d) ∧ ¬ capture (afterFork d i) (sidestep d) ∧
    stretch d (play (afterFork d i) (sidestep d)) := by
  cases d <;> cases i <;> decide +kernel

#print axioms strike_works
#print axioms sidestep_works
end OwnCaptures.Twin
