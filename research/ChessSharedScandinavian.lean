import ChessOrderProof

namespace ChessSharedScandinavian
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMasterOpeningPolicy
open ChessMasterOpeningHistory ChessMasterOpening ChessHistoryDominance ChessReachableHistory ChessIrreversible
open ChessRestart
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def shared : List Move := [⟨(0,6),(0,4),none⟩, ⟨(0,6),(0,5),none⟩, ⟨(1,6),(1,4),none⟩, ⟨(1,6),(1,5),none⟩, ⟨(1,7),(0,5),none⟩, ⟨(1,7),(2,5),none⟩, ⟨(2,6),(2,4),none⟩, ⟨(2,6),(2,5),none⟩, ⟨(4,6),(4,4),none⟩, ⟨(4,6),(4,5),none⟩, ⟨(5,6),(5,4),none⟩, ⟨(5,6),(5,5),none⟩, ⟨(6,6),(6,4),none⟩, ⟨(6,6),(6,5),none⟩, ⟨(6,7),(5,5),none⟩, ⟨(6,7),(7,5),none⟩, ⟨(7,6),(7,4),none⟩, ⟨(7,6),(7,5),none⟩]
def knightFirst (x : Move) := (s1.next x).next a5
def front (x : Move) := (knightFirst x).next a2
def early (x : Move) := (front x).next a3
def late (x : Move) := (s3.next x).next a5

def test (x : Move) := decide (Legal s1.pos x ∧ Legal (s1.next x).pos a5 ∧
  Legal (knightFirst x).pos a2 ∧ Legal (front x).pos a3 ∧ Legal s3.pos x ∧ Legal (s3.next x).pos a5 ∧
  (early x).clock = 0) && ChessSafetyGraph.posEq (early x).pos (late x).pos

theorem allEdges : shared.all test = true := by decide +kernel

theorem facts {x} (mem : x ∈ shared) : Legal s1.pos x ∧ Legal (s1.next x).pos a5 ∧
    Legal (knightFirst x).pos a2 ∧ Legal (front x).pos a3 ∧ Legal s3.pos x ∧ Legal (s3.next x).pos a5 ∧
    (early x).clock = 0 ∧ (early x).pos = (late x).pos := by
  obtain ⟨le,eq⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allEdges x mem)
  obtain ⟨a,b,c,d,e,f,r⟩ := of_decide_eq_true le
  exact ⟨a,b,c,d,e,f,r,ChessSafetyGraph.posEq_sound eq⟩

private theorem past1 : Past s1 := edge1 ▸ past_next initial_past (m := a1) (by decide)
private theorem past3 : Past s3 := by
  have p := edge2 ▸ past_next past1 (m := a2) (by decide)
  exact edge3 ▸ past_next p (m := a3) (by decide)

private theorem restart {g : Game} {m : Move} (p : Past g) (l : Legal g.pos m)
    (reset : (g.next m).clock = 0) : Agrees (g.next m) (fresh (g.next m).pos) := by
  have a := ChessCompactSearch.next_agrees p l
  have e : ChessCompactSearch.next g m = fresh (g.next m).pos := by
    simp only [ChessCompactSearch.next,if_pos reset,fresh]
    exact ChessGuardedLine.eqGame rfl reset rfl
  rwa [e] at a

private theorem pastFront {x} (mem : x ∈ shared) : Past (front x) := by
  obtain ⟨a,b,c,_⟩ := facts mem
  exact past_next (past_next (past_next past1 a) b) c

theorem transfers {x} (mem : x ∈ shared) (c : Color) (safe : Safe c (early x)) : Safe c (late x) := by
  obtain ⟨_,_,_,l,_,_,reset,pos⟩ := facts mem
  have freshSafe := ((restart (pastFront mem) l reset).guarantees c _).mp safe
  change Safe c (fresh (early x).pos) at freshSafe
  rw [pos] at freshSafe
  exact (dominates_fresh _).nonloss c freshSafe

def zeroing (p : Position) (m : Move) :=
  decide (p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none)

private theorem zeroClock {g : Game} {m : Move}
    (rst : g.pos.board m.src = some ⟨g.pos.turn,.pawn⟩ ∨ g.pos.board m.dst ≠ none) :
    (g.next m).clock = 0 := by simp only [Game.next,if_pos rst]

theorem identical_after_reset {x m} (mem : x ∈ shared) (legal : Legal (early x).pos m)
    (irreversible : zeroing (early x).pos m = true) (c : Color) (P : Outcome → Prop) :
    Guarantees c P ((early x).next m) ↔ Guarantees c P ((late x).next m) := by
  obtain ⟨_,_,_,l,lo,lk,_,pos⟩ := facts mem
  have rst := of_decide_eq_true irreversible
  have a := restart (past_next (pastFront mem) l) legal (zeroClock rst)
  have legal' : Legal (late x).pos m := pos ▸ legal
  rw [pos] at rst
  have b := restart (past_next (past_next past3 lo) lk) legal' (zeroClock rst)
  have eq : ((early x).next m).pos = ((late x).next m).pos := by simp only [Game.next,pos]
  have aa := a.guarantees c P
  change Guarantees c P ((early x).next m) ↔ Guarantees c P (fresh ((early x).next m).pos) at aa
  rw [eq] at aa
  exact aa.trans (b.guarantees c P).symm

def firstRest := off1.filter (fun m => !shared.contains m)
def secondRest := off3.filter (fun m => !shared.contains m)

theorem counts : shared.length = 18 ∧ shared.Nodup ∧ firstRest.length = 1 ∧ secondRest.length = 9 := by decide

/-- Under this White policy, the 18 common fifth-ply obligations also cover 18 second-move deviations. -/
theorem root
    (first : ∀ m ∈ firstRest, Safe .white (s1.next m))
    (second : ∀ m ∈ secondRest, Safe .white (s3.next m))
    (common : ∀ x ∈ shared, Safe .white (early x))
    (other : ∀ x ∈ shared, ∀ b, Legal (knightFirst x).pos b → b ≠ a2 → Safe .white ((knightFirst x).next b))
    (tails : ∀ r ∈ rows, Safe .white (representative r)) : Safe .white initial := by
  apply sufficient _ _ tails
  · intro x mem
    by_cases inside : x ∈ shared
    · obtain ⟨_,knight,d5,exd5,_⟩ := facts inside
      apply ChessMasterRoot.fold (Step.pick (m := a5) (by rfl) knight ?_)
      apply ChessMasterRoot.fold (Step.cover (c := .white) (m := a2) (by change Color.black ≠ Color.white; decide) d5 ?_)
      intro m legal
      by_cases eq : m = a2
      · subst m
        exact ChessMasterRoot.fold (Step.pick (c := .white) (m := a3) rfl exd5 (common x inside))
      · exact other x inside m legal eq
    · exact first x (by simp [firstRest,mem,inside])
  · intro x mem
    by_cases inside : x ∈ shared
    · have l := (facts inside).2.2.2.2.2.1
      exact ChessMasterRoot.fold (Step.pick (c := .white) (m := a5) rfl l (transfers inside _ (common x inside)))
    · exact second x (by simp [secondRest,mem,inside])

def replies (p : Position) := ((ChessSparseCandidates.candidates p).filter (fun m => decide (Legal p m))).eraseDups

def replyCounts (x : Move) :=
  let p := (early x).pos
  let ms := replies p
  (ms.length,(ms.filter (zeroing p)).length)

theorem replyTotals : ((shared.map fun x => (replyCounts x).1).sum = 528) ∧
    ((shared.map fun x => (replyCounts x).2).sum = 251) ∧
    ((shared.map fun x => (replies (knightFirst x).pos).length - 1).sum = 372) := by decide +kernel

#print axioms transfers
#print axioms identical_after_reset
#print axioms root
#print axioms replyTotals
end ChessSharedScandinavian
