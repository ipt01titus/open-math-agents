import Thirty

/-! A legal mate exactly on landing six when Black continues the shuttle.
The history argument is adapted from ChessBlackFive/lean/FifthExample.lean. -/
namespace BlackSixth.Sample
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessReachableHistory FirstCapture

abbrev mv (f r g s : Fin 8) : Move := ⟨(f,r),(g,s),none⟩

def moves (_d : Color) : List Move :=
    [mv 7 1 7 3, mv 1 7 2 5, mv 7 0 7 2, mv 3 6 3 5,
     mv 4 1 4 3, mv 2 7 4 5, mv 5 0 2 3, mv 6 7 5 5,
     mv 2 3 1 2, mv 3 7 3 6, mv 1 2 0 3, mv 0 7 2 7,
     mv 3 0 5 2, mv 2 7 0 7, mv 5 2 7 4, mv 0 7 2 7,
     mv 7 4 1 4, mv 2 7 0 7, mv 1 4 1 5, mv 0 7 2 7,
     mv 7 2 1 2, mv 2 7 0 7, mv 1 5 1 6, mv 0 7 1 7,
     mv 1 6 1 7, mv 2 5 1 7, mv 1 2 1 7]

def finish (d : Color) := (moves d).foldl Game.next initial

def key (_d : Color) (p : Position) : Color × List (Option Piece) :=
  (p.turn, ([(7,1),(7,0),(4,1),(2,3),(1,2),(0,3),(5,2),(7,4),(1,4),(1,5),(1,6),(1,7),(2,5),(3,6),(2,7),(0,7)] : List Square).map
    (fun s => p.board s))

theorem key_same (d : Color) {p q : Position} (h : Same p q) : key d p = key d q := by
  simp only [key,h.1,h.2.1]

def replay (d : Color) (g : Game) : List Move → Prop
  | [] => True
  | m::ms => Legal g.pos m ∧ (g.pos.turn = .white ∧ 4 ≤ m.dst.2.val ↔ ms.length ∈ [12,10,8,4,2,0]) ∧ replay d (g.next m) ms

def test (d : Color) (g : Game) : (l : List Move) → Decidable (replay d g l)
  | [] => by rw [replay]; infer_instance
  | m::ms => by
    rw [replay]
    letI := test d (g.next m) ms
    infer_instance

instance (d : Color) : Decidable (replay d initial (moves d)) := test d initial (moves d)



set_option maxHeartbeats 48000000
set_option maxRecDepth 65536

theorem distinct : ((finish .black).earlier.map (key .black)).Nodup := by decide +kernel

theorem sixth : (moves .black).length = 27 ∧ replay .black initial (moves .black) :=
  by decide +kernel

theorem final_mate : (finish .black).pos.turn = .black ∧ Checkmate (finish .black).pos :=
  by decide +kernel

theorem alternative : Legal (((moves .black).take 15).foldl Game.next initial).pos (mv 5 5 7 4) ∧
    ¬ Checkmate ((((moves .black).take 15).foldl Game.next initial).next (mv 5 5 7 4)).pos :=
  by decide +kernel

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


theorem live : LiveRoute initial (moves .black) := by
  have route (g : Game) (l : List Move) (a : replay .black g l) (mated : Checkmate (l.foldl Game.next g).pos) : Route g l := by
    induction l generalizing g with
    | nil => exact mated
    | cons m ms ih =>
      rw [replay] at a
      rw [Route]
      exact ⟨a.1,ih _ a.2.2 mated⟩
  apply And.left (certify (d := .black) (route _ _ sixth.2 final_mate.2) distinct _)
  decide

#print axioms alternative
#print axioms sixth
#print axioms final_mate
#print axioms live
end BlackSixth.Sample
