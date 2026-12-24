import Prologue

/-!
The eight-move candidate does not survive all first contacts.
In both lines the very first capture gives mate. The live-history
argument adapts ChessThreeCaptures/lean/Fourth.lean.
-/
namespace FourCapture.Refutation
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessReachableHistory FirstCapture ChessBoundedSearch

abbrev mv (f r g s : Fin 8) : Move := ⟨(f,r),(g,s),none⟩

def moves : Color → List Move
  -- Nc3 e5 e3 Qh4 Nf3 Nf6 Rg1 Ng4 Bd3 Qxf2#
  | .white =>
    [mv 1 0 2 2, mv 4 6 4 4, mv 4 1 4 2, mv 3 7 7 3,
     mv 6 0 5 2, mv 6 7 5 5, mv 7 0 6 0, mv 5 5 6 3,
     mv 5 0 3 2, mv 7 3 5 1]
  -- e4 Nc6 Qh5 e6 Nf3 Nf6 Ng5 Rg8 Qxf7#
  | .black =>
    [mv 4 1 4 3, mv 1 7 2 5, mv 3 0 7 4, mv 4 6 4 5,
     mv 6 0 5 2, mv 6 7 5 5, mv 5 2 6 4, mv 7 7 6 7,
     mv 7 4 5 6]
def finish (d : Color) := (moves d).foldl Game.next initial

def key (d : Color) (p : Position) : Color × List (Option Piece) :=
  (p.turn, ([(6,0),(5,2),(5,5),(6,3),(3,2),(4,2),(4,4),(1,0),(7,3)] : List Square).map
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
  | m::ms => Legal g.pos m ∧ (capture g.pos m ↔ ms.length < 1) ∧ replay d (g.next m) ms

def test (d : Color) (g : Game) : (l : List Move) → Decidable (replay d g l)
  | [] => by rw [replay]; infer_instance
  | m::ms => by
    rw [replay]
    letI := test d (g.next m) ms
    infer_instance

instance (d : Color) : Decidable (replay d initial (moves d)) := test d initial (moves d)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 65536 in
theorem firstCaptureMate (d : Color) : 1 ≤ (moves d).length ∧ replay d initial (moves d) := by
  cases d <;> decide +kernel

theorem live (d : Color) : LiveRoute initial (moves d) := by
  have route (g : Game) (l : List Move) (a : replay d g l) : Route g l := by
    induction l generalizing g with
    | nil => exact a.2
    | cons m ms ih =>
      rw [replay] at a
      rw [Route]
      exact ⟨a.1,ih _ a.2.2⟩
  apply And.left (certify (d := d) (route _ _ (firstCaptureMate d).2) (distinct d) _)
  cases d <;> decide


theorem noStage {d : Color} {g : Game} (turn : g.pos.turn = d)
    (mate : Checkmate g.pos) (n : Nat) : ¬ stages d n g := by
  intro h
  have e : Ended g (winOf g.pos.turn.other) := .inl ⟨mate,rfl⟩
  cases n with
  | zero => exact h turn mate
  | succ n =>
    rw [stages] at h
    cases h with
    | ended ended safe =>
      rcases ended with ⟨_,rfl⟩|⟨bad,_⟩
      · exact safe (by rw [turn])
      · exact bad mate
    | claim live _ _ => exact live _ e
    | move _ live _ _ _ _ => exact live _ e
    | reply live _ _ _ => exact live _ e

theorem not_contacts (d : Color) : ¬ Contacts d := by
  intro h
  cases d with
  | white =>
    have v := live .white
    rw [moves,LiveRoute, LiveRoute, LiveRoute, LiveRoute, LiveRoute, LiveRoute, LiveRoute, LiveRoute, LiveRoute, LiveRoute, LiveRoute] at v
    obtain ⟨q0,_,l0, q1,_,l1, q2,_,l2, q3,_,l3, q4,_,l4, q5,_,l5, q6,_,l6, q7,_,l7, q8,_,l8, q9,_,l9, mat⟩ := v
    have v0 : Visit .white 0 initial := .white rfl
    have v1 := Visit.next (mv 4 6 4 4) v0 (by decide) q0 l0 q1 l1
      (by unfold near; decide)
    have v2 := Visit.next (mv 3 7 7 3) v1 (by decide) q2 l2 q3 l3
      (by unfold near; decide)
    have v3 := Visit.next (mv 6 7 5 5) v2 (by decide) q4 l4 q5 l5
      (by unfold near; decide)
    have v4 := Visit.next (mv 5 5 6 3) v3 (by decide) q6 l6 q7 l7
      (by unfold near; decide)
    have fail := h 4 _ v4 (by decide) (fun _ => by decide) q8 l8 q9
      (mv 7 3 5 1) l9 (by unfold near; decide)
    exact noStage (d := .white) (g := finish .white) rfl mat _ fail
  | black =>
    have v := live .black
    rw [moves,LiveRoute, LiveRoute, LiveRoute, LiveRoute, LiveRoute, LiveRoute, LiveRoute, LiveRoute, LiveRoute, LiveRoute] at v
    obtain ⟨q0,_,l0, q1,_,l1, q2,_,l2, q3,_,l3, q4,_,l4, q5,_,l5, q6,_,l6, q7,_,l7, q8,_,l8, mat⟩ := v
    have v0 : Visit .black 0 (initial.next (mv 4 1 4 3)) := .black _ rfl q0 l0
    have v1 := Visit.next (mv 3 0 7 4) v0 (by decide) q1 l1 q2 l2
      (by unfold near; decide)
    have v2 := Visit.next (mv 6 0 5 2) v1 (by decide) q3 l3 q4 l4
      (by unfold near; decide)
    have v3 := Visit.next (mv 5 2 6 4) v2 (by decide) q5 l5 q6 l6
      (by unfold near; decide)
    have fail := h 3 _ v3 (by decide) (fun _ => by decide) q7 l7 q8
      (mv 7 4 5 6) l8 (by unfold near; decide)
    exact noStage (d := .black) (g := finish .black) rfl mat _ fail

#print axioms firstCaptureMate
#print axioms live
#print axioms not_contacts
end FourCapture.Refutation
