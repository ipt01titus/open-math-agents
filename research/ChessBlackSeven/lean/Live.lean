import Thirty
import Boundary

/-! Legal continuation to mate rules out dead positions throughout the
boundary example. History argument adapted from ChessBlackFive/FifthExample. -/
namespace BlackBishop.Live
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessReachableHistory FirstCapture BlackBishop.Examples

def line : List Move := moves ++ [mv 3 6 6 3,mv 5 1 5 2,mv 6 3 6 2]

def key (_d : Color) (p : Position) : Color × List (Option Piece) :=
  (p.turn, ([(7,1),(7,0),(7,2),(4,2),(4,5),(7,4),(6,5),(6,6),(6,7),(2,3),(3,6),(5,1)] : List Square).map
    (fun s => p.board s))

theorem key_same (d : Color) {p q : Position} (h : Same p q) : key d p = key d q := by
  simp only [key,h.1,h.2.1]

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



def scan (g : Game) : (l : List Move) → Decidable (Route g l)
  | [] => by rw [Route]; infer_instance
  | m::ms => by
    rw [Route]
    letI := scan (g.next m) ms
    infer_instance

instance : Decidable (Route initial line) := scan initial line
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536

theorem distinct : (((line.foldl Game.next initial).earlier).map (key .black)).Nodup :=
  by decide +kernel

theorem legal_to_mate : Route initial line := by decide +kernel

theorem live : LiveRoute initial line := by
  apply And.left (certify (d := .black) legal_to_mate distinct _)
  decide

#print axioms live
end BlackBishop.Live
