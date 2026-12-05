import ChessMasterNakaGame
import ChessMasterOpening
import ChessMasterRoot

namespace ChessMasterOpeningPolicy
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessMasterNaka ChessMasterOpening ChessMasterRoot ChessRestart
def a1 : Move := ⟨(4,1),(4,3),none⟩
def s1 : Game := ⟨ChessMasterNaka.p1,0,[ChessMasterNaka.p0]⟩
theorem edge1 : initial.next a1 = s1 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
def a2 : Move := ⟨(3,6),(3,4),none⟩
def s2 : Game := ⟨ChessMasterNaka.p2,0,[ChessMasterNaka.p1,ChessMasterNaka.p0]⟩
theorem edge2 : s1.next a2 = s2 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
def a3 : Move := ⟨(4,3),(3,4),none⟩
def s3 : Game := ⟨ChessMasterNaka.p3,0,[ChessMasterNaka.p2,ChessMasterNaka.p1,ChessMasterNaka.p0]⟩
theorem edge3 : s2.next a3 = s3 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
def a4 : Move := ⟨(3,7),(3,4),none⟩
def s4 : Game := ⟨ChessMasterNaka.p4,0,[ChessMasterNaka.p3,ChessMasterNaka.p2,ChessMasterNaka.p1,ChessMasterNaka.p0]⟩
theorem edge4 : s3.next a4 = s4 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
def a5 : Move := ⟨(1,0),(2,2),none⟩
def s5 : Game := ⟨ChessMasterNaka.p5,1,[ChessMasterNaka.p4,ChessMasterNaka.p3,ChessMasterNaka.p2,ChessMasterNaka.p1,ChessMasterNaka.p0]⟩
theorem edge5 : s4.next a5 = s5 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
theorem reached5 : ChessPawnRoomLine.Played initial 5 s5 := by
  have mid := ChessMasterReplay.replay (g := s5) (ss := [⟨⟨(3,4),(0,4),none⟩,ChessMasterNaka.p6,2,(0,0),(0,0)⟩,⟨⟨(1,1),(1,3),none⟩,ChessMasterNaka.p7,0,(0,0),(0,0)⟩,⟨⟨(0,4),(1,3),none⟩,ChessMasterNaka.p8,0,(0,0),(0,0)⟩,⟨⟨(0,0),(1,0),none⟩,ChessMasterNaka.p9,1,(0,0),(1,0)⟩,⟨⟨(1,3),(3,5),none⟩,ChessMasterNaka.p10,2,(0,0),(0,0)⟩,⟨⟨(3,1),(3,3),none⟩,ChessMasterNaka.p11,0,(0,0),(0,0)⟩,⟨⟨(3,5),(3,7),none⟩,ChessMasterNaka.p12,1,(0,0),(0,0)⟩]) (by decide +kernel) ChessMasterNaka.can12
  exact (ChessMasterReplay.replay (g := initial) (ss := [⟨⟨(4,1),(4,3),none⟩,ChessMasterNaka.p1,0,(0,0),(0,0)⟩,⟨⟨(3,6),(3,4),none⟩,ChessMasterNaka.p2,0,(0,0),(0,0)⟩,⟨⟨(4,3),(3,4),none⟩,ChessMasterNaka.p3,0,(0,0),(0,0)⟩,⟨⟨(3,7),(3,4),none⟩,ChessMasterNaka.p4,0,(0,0),(0,0)⟩,⟨⟨(1,0),(2,2),none⟩,ChessMasterNaka.p5,1,(0,0),(0,0)⟩]) (by decide +kernel) mid.1).2

theorem book_matches : rows.all (fun r => decide (selected [r.black,a5,a4,a3,a2,a1] = some r.white)) = true := by decide +kernel

theorem after_knight (tails : ∀ r ∈ rows, Safe .white ((s5.next r.black).next r.white)) : Safe .white s5 := by
  apply fold (Step.cover (g := s5) (c := .white) (m := row0.black) (by decide) (by decide) ?_)
  intro m hm
  obtain ⟨r,mem,rfl⟩ := complete hm
  obtain ⟨_,pos,legal,_⟩ := classification mem
  apply fold (Step.pick (g := s5.next r.black) (c := .white) (m := r.white) rfl ?_ (tails r mem))
  change Legal (play start r.black) r.white
  rw [pos]
  exact legal

theorem root_cut
    (first : ∀ m, Legal s1.pos m → m ≠ a2 → Safe .white (s1.next m))
    (second : ∀ m, Legal s3.pos m → m ≠ a4 → Safe .white (s3.next m))
    (tails : ∀ r ∈ rows, Safe .white ((s5.next r.black).next r.white)) : Safe .white initial := by
  apply fold (Step.pick (g := initial) (c := .white) (m := a1) rfl (by decide) ?_)
  rw [edge1]
  apply fold (Step.cover (g := s1) (c := .white) (m := a2) (by decide) (by decide) ?_)
  intro m hm
  by_cases eq : m = a2
  · subst m
    rw [edge2]
    apply fold (Step.pick (g := s2) (c := .white) (m := a3) rfl (by decide) ?_)
    rw [edge3]
    apply fold (Step.cover (g := s3) (c := .white) (m := a4) (by decide) (by decide) ?_)
    intro r hr
    by_cases same : r = a4
    · subst r
      rw [edge4]
      apply fold (Step.pick (g := s4) (c := .white) (m := a5) rfl (by decide) ?_)
      rw [edge5]
      exact after_knight tails
    · exact second r hr same
  · exact first m hm eq
#print axioms reached5
#print axioms root_cut
def off1 : List Move := [⟨(6,7),(7,5),none⟩,⟨(6,7),(5,5),none⟩,⟨(1,7),(2,5),none⟩,⟨(1,7),(0,5),none⟩,⟨(7,6),(7,5),none⟩,⟨(6,6),(6,5),none⟩,⟨(5,6),(5,5),none⟩,⟨(4,6),(4,5),none⟩,⟨(3,6),(3,5),none⟩,⟨(2,6),(2,5),none⟩,⟨(1,6),(1,5),none⟩,⟨(0,6),(0,5),none⟩,⟨(7,6),(7,4),none⟩,⟨(6,6),(6,4),none⟩,⟨(5,6),(5,4),none⟩,⟨(4,6),(4,4),none⟩,⟨(2,6),(2,4),none⟩,⟨(1,6),(1,4),none⟩,⟨(0,6),(0,4),none⟩]
theorem count1 : off1.length = 19 ∧ off1.Nodup := by decide
theorem complete1 {m : Move} (legal : Legal s1.pos m) (diff : m ≠ a2) : m ∈ off1 :=
  (List.mem_cons.mp (ChessFifthMoveBranches.covers (ms := a2 :: off1) (by decide) legal)).resolve_left diff
def off3 : List Move := [⟨(6,7),(7,5),none⟩,⟨(6,7),(5,5),none⟩,⟨(4,7),(3,6),none⟩,⟨(3,7),(3,6),none⟩,⟨(3,7),(3,5),none⟩,⟨(2,7),(3,6),none⟩,⟨(2,7),(4,5),none⟩,⟨(2,7),(5,4),none⟩,⟨(2,7),(6,3),none⟩,⟨(2,7),(7,2),none⟩,⟨(1,7),(3,6),none⟩,⟨(1,7),(2,5),none⟩,⟨(1,7),(0,5),none⟩,⟨(7,6),(7,5),none⟩,⟨(6,6),(6,5),none⟩,⟨(5,6),(5,5),none⟩,⟨(4,6),(4,5),none⟩,⟨(2,6),(2,5),none⟩,⟨(1,6),(1,5),none⟩,⟨(0,6),(0,5),none⟩,⟨(7,6),(7,4),none⟩,⟨(6,6),(6,4),none⟩,⟨(5,6),(5,4),none⟩,⟨(4,6),(4,4),none⟩,⟨(2,6),(2,4),none⟩,⟨(1,6),(1,4),none⟩,⟨(0,6),(0,4),none⟩]
theorem count3 : off3.length = 27 ∧ off3.Nodup := by decide
theorem complete3 {m : Move} (legal : Legal s3.pos m) (diff : m ≠ a4) : m ∈ off3 :=
  (List.mem_cons.mp (ChessFifthMoveBranches.covers (ms := a4 :: off3) (by decide) legal)).resolve_left diff

theorem finite_root_cut
    (first : ∀ m ∈ off1, Safe .white (s1.next m))
    (second : ∀ m ∈ off3, Safe .white (s3.next m))
    (tails : ∀ r ∈ rows, Safe .white ((s5.next r.black).next r.white)) : Safe .white initial :=
  root_cut (fun m l d => first m (complete1 l d)) (fun m l d => second m (complete3 l d)) tails
#print axioms finite_root_cut
end ChessMasterOpeningPolicy
