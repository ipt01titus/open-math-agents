import Thirty

/-! Legal continuations mating exactly on capture four. Live-route
certification adapts ChessFirstCapture/lean/LineLive.lean. Correspondence
to the fixed policy is checked separately by experiment/fourth.py. -/
namespace ThreeCapture.Fourth
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessReachableHistory FirstCapture

abbrev mv (f r g s : Fin 8) : Move := ⟨(f,r),(g,s),none⟩

def moves : Color → List Move
  | .white =>
    [mv 1 0 2 2, mv 6 7 5 5, mv 3 1 3 2, mv 5 5 7 4,
     mv 3 0 3 1, mv 7 4 5 3, mv 4 1 4 2, mv 5 3 7 2,
     mv 6 0 5 2, mv 4 6 4 4, mv 7 0 6 0, mv 3 7 6 4,
     mv 6 0 7 0, mv 6 4 5 3, mv 7 0 6 0, mv 0 6 0 4,
     mv 6 0 7 0, mv 0 7 0 5, mv 7 0 6 0, mv 0 5 5 5,
     mv 6 0 7 0, mv 6 6 6 4, mv 7 0 6 0, mv 6 4 6 3,
     mv 6 0 7 0, mv 1 6 1 5, mv 7 0 6 0, mv 6 3 6 2,
     mv 5 1 6 2, mv 7 2 6 0, mv 5 2 6 0, mv 5 3 5 0]
  | .black =>
    [mv 7 1 7 2, mv 1 7 2 5, mv 6 0 5 2, mv 3 6 3 5,
     mv 5 2 7 3, mv 3 7 3 6, mv 7 3 5 4, mv 4 6 4 5,
     mv 5 4 7 5, mv 6 7 5 5, mv 4 1 4 3, mv 7 7 6 7,
     mv 3 0 6 3, mv 6 7 7 7, mv 6 3 5 4, mv 7 7 6 7,
     mv 0 1 0 3, mv 6 7 7 7, mv 0 0 0 2, mv 7 7 6 7,
     mv 0 2 5 2, mv 6 7 7 7, mv 6 1 6 3, mv 7 7 6 7,
     mv 6 3 6 4, mv 6 7 7 7, mv 7 2 7 3, mv 7 7 6 7,
     mv 6 4 6 5, mv 5 6 6 5, mv 7 5 6 7, mv 5 5 6 7,
     mv 5 4 5 7]

def finish (d : Color) := (moves d).foldl Game.next initial

def key (d : Color) (p : Position) : Color × List (Option Piece) :=
  (p.turn, ([(6,0),(5,5),(5,3),(6,3),(3,1),(6,2),(0,4),(4,4),(1,0)] : List Square).map
    (fun s => p.board (s.1, if d = .white then s.2 else 7-s.2)))

theorem key_same (d : Color) {p q : Position} (h : Same p q) : key d p = key d q := by
  simp only [key,h.1,h.2.1]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 65536 in
theorem distinct (d : Color) : ((finish d).earlier.map (key d)).Nodup := by
  cases d <;> decide +kernel

private theorem once {d : Color} {l : List Position} (u : (l.map (key d)).Nodup)
    (p : Position) : visits p l ≤ 1 := by
  classical
  unfold visits
  let f := fun q => @decide (Same p q) (Classical.propDecidable _)
  have sub : (l.filter f).Sublist l := List.filter_sublist
  have uniq := u.sublist (sub.map (key d))
  have agree : ∀ q ∈ l.filter f, key d p = key d q := by
    intro q hq
    exact key_same d (@of_decide_eq_true (Same p q) (Classical.propDecidable _) (List.mem_filter.mp hq).2)
  change (l.filter f).length ≤ 1
  generalize l.filter f = z at *
  match z with
  | [] => decide
  | [_] => exact Nat.le_refl 1
  | x::y::xs =>
    have eq := (agree x (by simp)).symm.trans (agree y (by simp))
    exact False.elim ((List.nodup_cons.mp uniq).1 (by simp [eq]))

private theorem noClaims {d : Color} {g : Game}
    (u : ((g.pos :: g.earlier).map (key d)).Nodup) (early : g.clock < 99) :
    ¬ CanClaimDraw g := by
  classical
  rintro (repeatNow | now | ⟨m,_,repeatNext|late⟩)
  · have := once u g.pos
    rw [repeated_count] at repeatNow
    omega
  · omega
  · have := once u (g.next m).pos
    rw [repeated_count,visits_cons] at repeatNext
    change 3 ≤ _ + visits (g.next m).pos (g.pos :: g.earlier) at repeatNext
    split at repeatNext <;> omega
  · simp only [Game.next] at late
    split at late <;> omega

def Route (g : Game) : List Move → Prop
  | [] => Checkmate g.pos
  | m::ms => Legal g.pos m ∧ Route (g.next m) ms

def LiveRoute (g : Game) : List Move → Prop
  | [] => Checkmate g.pos
  | m::ms => (∀ o, ¬ Ended g o) ∧ ¬ CanClaimDraw g ∧ Legal g.pos m ∧ LiveRoute (g.next m) ms

private theorem certify {d : Color} {g : Game} {ms : List Move}
    (r : Route g ms) (u : ((ms.foldl Game.next g).earlier.map (key d)).Nodup)
    (small : g.clock + ms.length ≤ 99) :
    LiveRoute g ms ∧ (g.earlier.map (key d)).Nodup ∧ ∃ q, Reach g.pos q ∧ Checkmate q := by
  induction ms generalizing g with
  | nil => exact ⟨r,u,g.pos,.refl,r⟩
  | cons m ms ih =>
    rw [Route] at r
    simp only [List.length_cons] at small
    have le : (g.next m).clock ≤ g.clock + 1 := by
      simp only [Game.next]
      split <;> omega
    obtain ⟨rest,unique,q,path,mate⟩ := ih r.2 u (by omega)
    change ((g.pos :: g.earlier).map (key d)).Nodup at unique
    have line : Reach g.pos q := path.head ⟨m,r.1,rfl⟩
    refine ⟨?_,(List.nodup_cons.mp unique).2,q,line,mate⟩
    rw [LiveRoute]
    refine ⟨?_,noClaims unique (by omega),r.1,rest⟩
    rintro o (⟨cm,_⟩ | ⟨_,_,st|dead|five|late⟩)
    · exact cm.2 ⟨_,r.1⟩
    · exact st.2 ⟨_,r.1⟩
    · exact dead ⟨q,line,mate⟩
    · have := once unique g.pos
      rw [repeated_count] at five
      omega
    · omega


def replay (d : Color) (g : Game) : List Move → Prop
  | [] => g.pos.turn = d ∧ Checkmate g.pos
  | m::ms => Legal g.pos m ∧ (capture g.pos m ↔ ms.length < 4) ∧ replay d (g.next m) ms

def test (d : Color) (g : Game) : (l : List Move) → Decidable (replay d g l)
  | [] => by rw [replay]; infer_instance
  | m::ms => by
    rw [replay]
    letI := test d (g.next m) ms
    infer_instance

instance (d : Color) : Decidable (replay d initial (moves d)) := test d initial (moves d)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 65536 in
theorem fourth (d : Color) : 4 ≤ (moves d).length ∧ replay d initial (moves d) := by
  cases d <;> decide +kernel

theorem live (d : Color) : LiveRoute initial (moves d) := by
  have route (g : Game) (l : List Move) (a : replay d g l) : Route g l := by
    induction l generalizing g with
    | nil => exact a.2
    | cons m ms ih =>
      rw [replay] at a
      rw [Route]
      exact ⟨a.1,ih _ a.2.2⟩
  apply And.left (certify (d := d) (route _ _ (fourth d).2) (distinct d) _)
  cases d <;> decide

#print axioms fourth
#print axioms live
end ThreeCapture.Fourth
