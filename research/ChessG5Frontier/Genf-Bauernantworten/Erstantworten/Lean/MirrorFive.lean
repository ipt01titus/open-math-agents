import MatesSeven
import ReturnPairs

/-! White can punish five consecutive reflected moves from each single-pawn
    opening. At most five such moves are used. The six f-file paths finish
    against *unrestricted* play, not an additional reflection. -/
namespace ChessMirrorFive
open OMA.S_wp_first_move_advantage_in_chess ChessSingleVisits ChessCastleTrade
open ChessSparseCandidates ChessMoveDecisions ChessClockAttack ChessRankSwap ChessReturnTempo
open ChessSevenMates

set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

local instance : DecidableEq Move := fun m n => by
  cases m; cases n
  exact decidable_of_iff _ (iff_of_eq (Move.mk.injEq ..)).symm

structure Trap where
  file : Fin 8
  second : Move
  more : List Move
  check : Move
  replies : List Move

def Trap.moves (r : Trap) : List Move :=
  (single r.file :: r.second :: r.more).flatMap fun x => [x, mv x]

def Trap.game (r : Trap) : Game := r.moves.foldl Game.next initial
def qd5 : Move := ⟨(2,3),(3,4),none⟩
def qc4 : Move := ⟨(4,1),(2,3),none⟩
def escapes : List Move := [⟨(4,5),(3,5),none⟩,⟨(3,6),(3,4),none⟩]

def Test (r : Trap) : Bool :=
  let p := r.game.pos
  let q := play p r.check
  walk initial r.moves && short r.game &&
    decide (r.moves.length ≤ 10 ∧ r.second ≠ finishPawn r.file ∧ r.game.clock ≤ 96 ∧ p.turn = .white ∧
      Legal p r.check ∧ InCheck q.board q.turn) &&
    exactList q r.replies &&
    r.replies.all (fun y => direct (play q y) qd5)

def Valid (r : Trap) : Prop :=
  r.moves.length ≤ 10 ∧ r.second ≠ finishPawn r.file ∧
  Played initial r.moves ∧ WhiteWins r.game ∧ Legal r.game.pos r.check ∧
  InCheck (play r.game.pos r.check).board (play r.game.pos r.check).turn ∧
  (∀ y, Legal (play r.game.pos r.check) y ↔ y ∈ r.replies) ∧
  (∀ y ∈ r.replies, Legal (play (play r.game.pos r.check) y) qd5 ∧
    Checkmate (play (play (play r.game.pos r.check) y) qd5))

private theorem direct_ok {p : Position} {x : Move} (t : direct p x = true) :
    Legal p x ∧ Checkmate (play p x) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨l,c⟩ := of_decide_eq_true a
  exact ⟨l,c,fun ⟨y,ly⟩ => Bool.false_ne_true ((allLegal_spec ..).mp b y ly)⟩

private theorem plus (p : Position) (m : Move) (k : ℕ) : nextClock p m k ≤ k + 1 := by
  unfold nextClock; split <;> omega

theorem valid_of_test {r : Trap} (ok : Test r = true) : Valid r := by
  obtain ⟨t,d⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨t,e⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨t,v⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨w,s⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨len,ne,small,turn,l,check⟩ := of_decide_eq_true v
  obtain ⟨sparse,clock⟩ := of_decide_eq_true s
  have es := exactList_spec e
  have finish := fun y hy => direct_ok (List.all_eq_true.mp d y hy)
  have hit : Attack .black r.game.pos r.game.clock := by
    refine .own r.check (by rw [turn]; decide) (by omega) l ?_
    have t : (play r.game.pos r.check).turn = .black := by
      change r.game.pos.turn.other = .black
      rw [turn]; rfl
    by_cases h : ∃ y, Legal (play r.game.pos r.check) y
    · have k : nextClock r.game.pos r.check r.game.clock ≤ 97 := by
        unfold nextClock; split <;> omega
      refine .reply t h (by omega) (fun z _ => lt_of_le_of_lt (plus _ z _) (by omega)) ?_
      intro y ly
      obtain ⟨legal,mate⟩ := finish y ((es y).mp ly)
      exact .own qd5 (by change (play r.game.pos r.check).turn.other ≠ .black; rw [t]; decide)
        (lt_of_le_of_lt (plus _ y _) (by omega)) legal
        (.mate (by change (play r.game.pos r.check).turn.other.other = .black; rw [t]; rfl) mate)
    · exact .mate t ⟨check,h⟩
  have win : WhiteWins r.game :=
    white_win.mpr (fun safe => (outcome .black _ (of_distinct .black sparse)).mp safe hit)
  exact ⟨len,ne,(walk_sound w hit.canMate).1,win,l,check,es,finish⟩

def examples : List Trap := [
  ⟨0,⟨(2,1),(2,3),none⟩,[⟨(3,0),(0,3),none⟩,⟨(0,3),(2,5),none⟩],⟨(2,5),(2,7),none⟩,[]⟩,
  ⟨1,⟨(3,1),(3,3),none⟩,[⟨(3,0),(3,2),none⟩,⟨(3,2),(7,2),none⟩],⟨(7,2),(2,7),none⟩,[]⟩,
  ⟨2,⟨(3,1),(3,2),none⟩,[⟨(3,0),(1,2),none⟩,⟨(1,2),(4,5),none⟩],⟨(4,5),(2,7),none⟩,[]⟩,
  ⟨3,⟨(2,1),(2,2),none⟩,[⟨(3,0),(1,2),none⟩,⟨(1,2),(4,5),none⟩],⟨(4,5),(2,7),none⟩,[]⟩,
  ⟨4,⟨(3,0),(6,3),none⟩,[⟨(4,0),(3,0),none⟩,⟨(6,3),(1,3),none⟩],⟨(1,3),(5,7),none⟩,[]⟩,
  ⟨5,⟨(4,0),(5,1),none⟩,[⟨(4,1),(4,3),none⟩,⟨(3,0),(4,1),none⟩,⟨(5,1),(4,2),none⟩],⟨(4,1),(2,3),none⟩,[⟨(4,5),(3,5),none⟩,⟨(3,6),(3,4),none⟩]⟩,
  ⟨5,⟨(4,0),(5,1),none⟩,[⟨(4,1),(4,3),none⟩,⟨(5,1),(4,2),none⟩,⟨(3,0),(4,1),none⟩],⟨(4,1),(2,3),none⟩,[⟨(4,5),(3,5),none⟩,⟨(3,6),(3,4),none⟩]⟩,
  ⟨5,⟨(4,1),(4,3),none⟩,[⟨(3,0),(4,1),none⟩,⟨(4,0),(5,1),none⟩,⟨(5,1),(4,2),none⟩],⟨(4,1),(2,3),none⟩,[⟨(4,5),(3,5),none⟩,⟨(3,6),(3,4),none⟩]⟩,
  ⟨5,⟨(4,1),(4,3),none⟩,[⟨(4,0),(4,1),none⟩,⟨(4,1),(4,2),none⟩,⟨(3,0),(4,1),none⟩],⟨(4,1),(2,3),none⟩,[⟨(4,5),(3,5),none⟩,⟨(3,6),(3,4),none⟩]⟩,
  ⟨5,⟨(4,1),(4,3),none⟩,[⟨(4,0),(5,1),none⟩,⟨(3,0),(4,1),none⟩,⟨(5,1),(4,2),none⟩],⟨(4,1),(2,3),none⟩,[⟨(4,5),(3,5),none⟩,⟨(3,6),(3,4),none⟩]⟩,
  ⟨5,⟨(4,1),(4,3),none⟩,[⟨(4,0),(5,1),none⟩,⟨(5,1),(4,2),none⟩,⟨(3,0),(4,1),none⟩],⟨(4,1),(2,3),none⟩,[⟨(4,5),(3,5),none⟩,⟨(3,6),(3,4),none⟩]⟩,
  ⟨6,⟨(2,1),(2,3),none⟩,[⟨(3,0),(0,3),none⟩,⟨(0,3),(2,5),none⟩],⟨(2,5),(2,7),none⟩,[]⟩,
  ⟨7,⟨(2,1),(2,3),none⟩,[⟨(3,0),(0,3),none⟩,⟨(0,3),(2,5),none⟩],⟨(2,5),(2,7),none⟩,[]⟩]

theorem all_test : examples.all Test = true := by decide +kernel
theorem every {r : Trap} (h : r ∈ examples) : Valid r :=
  valid_of_test (List.all_eq_true.mp all_test r h)

def fRows := examples.filter fun r => decide (r.file = 5)

theorem six_f : fRows.length = 6 ∧ (fRows.map Trap.moves).Nodup ∧
    fRows.all (fun r => decide (r.check = qc4 ∧ r.replies = escapes ∧
      r.moves.length = 10)) = true := by decide +kernel

theorem eight : ∀ i : Fin 8, ∃ r, r.file = i ∧ Valid r := by
  intro i
  have all : ∀ f : Fin 8, examples.any (fun r => decide (r.file = f)) = true := by decide +kernel
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp (all i)
  exact ⟨r,of_decide_eq_true h,every hr⟩

#print axioms every
#print axioms six_f
#print axioms eight
end ChessMirrorFive
