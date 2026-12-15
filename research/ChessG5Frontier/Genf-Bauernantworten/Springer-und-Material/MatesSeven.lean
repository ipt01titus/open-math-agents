import Rochaderecht

/-! Seven concrete histories after the queen exchange. Each starts at the initial game.
    For each history we verify every step, the complete list of White mates in one,
    and White's winning guarantee. No enumeration of other histories is assumed. -/

namespace ChessSevenMates
open OMA.S_wp_first_move_advantage_in_chess ChessSingleVisits ChessCastleTrade
open ChessSparseCandidates ChessMoveDecisions

set_option maxHeartbeats 180000000
set_option maxRecDepth 24000

local instance : DecidableEq Move := fun m n => by
  cases m; cases n
  exact decidable_of_iff _ (iff_of_eq (Move.mk.injEq ..)).symm

/-- All played moves are legal and no automatic ending precedes them. -/
def Played : Game → List Move → Prop
  | _, [] => True
  | g, m :: ms => (∀ o, ¬ Ended g o) ∧ Legal g.pos m ∧ Played (g.next m) ms

def walk : Game → List Move → Bool
  | _, [] => true
  | g, m :: ms => short g && decide (Legal g.pos m) && walk (g.next m) ms

private theorem live {g : Game} (s : short g = true) {m : Move} (l : Legal g.pos m)
    (d : ¬ Dead g.pos) : ∀ o, ¬ Ended g o := by
  obtain ⟨dist,early⟩ := of_decide_eq_true s
  rintro o (⟨mate,_⟩ | ⟨_,_,st|dead|five|lim⟩)
  · exact mate.2 ⟨m,l⟩
  · exact st.2 ⟨m,l⟩
  · exact d dead
  · exact (of_distinct .black dist).no_repeat (by decide) five
  · omega

theorem walk_sound {g : Game} {ms : List Move} (ok : walk g ms = true)
    (d : ¬ Dead (ms.foldl Game.next g).pos) : Played g ms ∧ ¬ Dead g.pos := by
  induction ms generalizing g with
  | nil => exact ⟨trivial,d⟩
  | cons m ms ih =>
    obtain ⟨pre,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨s,a⟩ := Bool.and_eq_true_iff.mp pre
    have l := of_decide_eq_true a
    obtain ⟨played,n⟩ := ih tail d
    have alive : ¬ Dead g.pos := by
      intro dead
      apply n
      rintro ⟨q,path,mate⟩
      exact dead ⟨q,path.head ⟨m,l,rfl⟩,mate⟩
    exact ⟨⟨live s l alive,l,played⟩,alive⟩

def direct (p : Position) (m : Move) : Bool :=
  let q := play p m
  decide (Legal p m ∧ InCheck q.board q.turn) && allLegal q (fun _ => false)

def complete (p : Position) (xs : List Move) : Bool :=
  allLegal p fun m =>
    let q := play p m
    !decide (Legal p m) || decide (m ∈ xs) || !decide (InCheck q.board q.turn) ||
      (ChessSparseCandidates.candidates q).any (fun n => decide (Legal q n))

theorem exact_mates {p : Position} {xs : List Move} (a : xs.all (direct p) = true)
    (b : complete p xs = true) (m : Move) :
    m ∈ xs ↔ Legal p m ∧ Checkmate (play p m) := by
  constructor
  · intro hm
    obtain ⟨first,no⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp a m hm)
    obtain ⟨l,c⟩ := of_decide_eq_true first
    refine ⟨l,c,?_⟩
    rintro ⟨n,ln⟩
    exact Bool.false_ne_true ((allLegal_spec ..).mp no n ln)
  · rintro ⟨lm,c,no⟩
    have h := (allLegal_spec ..).mp b m lm
    simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
      decide_eq_false_iff_not,List.any_eq_true] at h
    rcases h with ((notLegal|inList)|notCheck)|⟨n,_,ln⟩
    · exact (notLegal lm).elim
    · exact inList
    · exact (notCheck c).elim
    · exact (no ⟨n,ln⟩).elim

structure Line where
  moves : List Move
  mates : List Move

def Line.path (r : Line) := opening ++ r.moves
def Line.game (r : Line) := r.path.foldl Game.next initial

def verify (r : Line) : Bool :=
  walk initial r.path && short r.game &&
  decide (r.game.pos.turn = .white ∧ r.mates ≠ [] ∧ r.mates.Nodup) &&
  r.mates.all (direct r.game.pos) && complete r.game.pos r.mates

theorem sound {r : Line} (ok : verify r = true) :
    Played initial r.path ∧ (∀ o, ¬ Ended r.game o) ∧ WhiteWins r.game ∧
    (∀ m, m ∈ r.mates ↔ Legal r.game.pos m ∧ Checkmate (r.game.next m).pos) ∧
    (∀ m ∈ r.mates, Ended (r.game.next m) .whiteWins) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨path,s⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨turn,nonempty,_⟩ := of_decide_eq_true f
  have mates := exact_mates d b
  obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨leg,mat⟩ := (mates m).mp hm
  have alive : ¬ Dead r.game.pos := fun dead =>
    dead ⟨_,Relation.ReflTransGen.single ⟨m,leg,rfl⟩,mat⟩
  have here := live s leg alive
  have finish : ∀ z ∈ r.mates, Ended (r.game.next z) .whiteWins := by
    intro z hz
    refine .inl ⟨((mates z).mp hz).2,?_⟩
    change Outcome.whiteWins = winOf r.game.pos.turn.other.other
    rw [turn]
    rfl
  exact ⟨(walk_sound path alive).1,here,
    .move m here turn leg (.ended (finish m hm) rfl),mates,finish⟩

/- Coordinates are zero-based, with a1 = (0,0). -/
def d2d4 : Move := ⟨(3,1),(3,3),none⟩
def e7d6 : Move := ⟨(4,6),(3,5),none⟩
def d4d5 : Move := ⟨(3,3),(3,4),none⟩
def c1f4 : Move := ⟨(2,0),(5,3),none⟩
def e7e6 : Move := ⟨(4,6),(4,5),none⟩
def c1g5 : Move := ⟨(2,0),(6,4),none⟩
def f8d6 : Move := ⟨(5,7),(3,5),none⟩
def f1c4 : Move := ⟨(5,0),(2,3),none⟩
def b1a3 : Move := ⟨(1,0),(0,2),none⟩
def b1c3 : Move := ⟨(1,0),(2,2),none⟩
def b8c6 : Move := ⟨(1,7),(2,5),none⟩
def a3c4 : Move := ⟨(0,2),(2,3),none⟩
def a3b5 : Move := ⟨(0,2),(1,4),none⟩
def c3b5 : Move := ⟨(2,2),(1,4),none⟩
def c3d5 : Move := ⟨(2,2),(3,4),none⟩
def c6d8 : Move := ⟨(2,5),(3,7),none⟩
def c4d6 : Move := ⟨(2,3),(3,5),none⟩
def b5c7 : Move := ⟨(1,4),(2,6),none⟩
def b5d6 : Move := ⟨(1,4),(3,5),none⟩
def d5c7 : Move := ⟨(3,4),(2,6),none⟩

def examples : List Line := [
  ⟨[king,d2d4,e7d6,d4d5,knight], [c1f4]⟩,
  ⟨[king,d2d4,e7d6,d4d5,bishop], [c1f4]⟩,
  ⟨[king,d2d4,e7e6,c1g5,f8d6], [f1c4]⟩,
  ⟨[knight,b1a3,b8c6,a3c4,c6d8], [c4d6]⟩,
  ⟨[knight,b1a3,b8c6,a3b5,c6d8], [b5c7,b5d6]⟩,
  ⟨[knight,b1c3,b8c6,c3b5,c6d8], [b5c7,b5d6]⟩,
  ⟨[knight,b1c3,b8c6,c3d5,c6d8], [d5c7]⟩]

theorem counts : examples.length = 7 ∧ (examples.map Line.path).Nodup ∧
    (examples.flatMap Line.mates).length = 9 ∧
    examples.all (fun r => decide (r.path.length = 12 ∧ r.mates.Nodup)) = true := by
  decide +kernel

theorem checked : examples.all verify = true := by decide +kernel

theorem seven_wins (r : Line) (hr : r ∈ examples) :
    Played initial r.path ∧ (∀ o, ¬ Ended r.game o) ∧ WhiteWins r.game ∧
    (∀ m, m ∈ r.mates ↔ Legal r.game.pos m ∧ Checkmate (r.game.next m).pos) ∧
    (∀ m ∈ r.mates, Ended (r.game.next m) .whiteWins) :=
  sound (List.all_eq_true.mp checked r hr)

open ChessExecutable

/-- Two histories transpose, so seven histories yield six distinct piece placements. -/
theorem six_boards :
    (examples.map (fun r => squares.map r.game.pos.board)).eraseDups.length = 6 := by
  decide +kernel

#print axioms six_boards
#print axioms counts
#print axioms checked
#print axioms seven_wins
end ChessSevenMates
