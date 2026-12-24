import Sharpness
namespace ChessShuttle
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessReachableHistory

def key (d : Color) (p : Position) : Color × List (Option Piece) :=
  (p.turn, ([(3,2),(4,4),(3,6),(4,2),(4,5),(7,5),(7,4),(0,3),
    (3,5),(1,2),(1,3),(0,4),(2,4)] : List Square).map
    (fun s => p.board (s.1, if d = .white then s.2 else 7-s.2)))

theorem key_same (d : Color) {p q : Position} (h : Same p q) : key d p = key d q := by
  simp only [key,h.1,h.2.1]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 65536 in
theorem distinct (d : Color) : ((atMate d).earlier.map (key d)).Nodup := by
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

def gameMoves (d : Color) : List Move := path d ++ [reply d, finish d]

private theorem append_route {d : Color} {g : Game} {ms tail : List Move}
    (h : Quiet d g ms) (j : Route (ms.foldl Game.next g) tail) :
    Route g (ms ++ tail) := by
  induction ms generalizing g with
  | nil => exact j
  | cons m ms ih =>
    rw [Quiet] at h
    rw [List.cons_append,Route]
    exact ⟨h.1,ih h.2.2.2 j⟩

theorem live (d : Color) : LiveRoute initial (gameMoves d) := by
  apply And.left (certify (d := d) _ _ _)
  · apply append_route (prefix_ok d)
    obtain ⟨_,_,a,_,_,b,_,_,mate⟩ := forced d
    rw [Route,Route,Route]
    exact ⟨a,b,mate⟩
  · rw [gameMoves,List.foldl_append]
    exact distinct d
  · cases d <;> decide

theorem live_suffix {g : Game} {ms tail : List Move}
    (h : LiveRoute g (ms ++ tail)) : LiveRoute (ms.foldl Game.next g) tail := by
  induction ms generalizing g with
  | nil => exact h
  | cons m ms ih =>
    rw [List.cons_append,LiveRoute] at h
    exact ih h.2.2.2

/-- Starting at the knight check in either game, the opponent wins by force
even with all draw rights available under the official project rules. -/
theorem lost_at_check (d : Color) :
    Guarantees d.other (fun o => o = winOf d.other) (atCheck d) := by
  have v : LiveRoute (atCheck d) [reply d, finish d] :=
    live_suffix (ms := path d) (live d)
  rw [LiveRoute,LiveRoute,LiveRoute] at v
  obtain ⟨v1,noClaim,_,v2,_,legal,mate⟩ := v
  have t := (forced d).1
  apply Guarantees.reply v1 (by rw [t]; cases d <;> decide) (fun can => (noClaim can).elim)
  intro m hm
  rw [(unique d m).mp hm]
  apply Guarantees.move (finish d) v2 (congrArg Color.other t) legal
  exact Guarantees.ended (.inl ⟨mate, rfl⟩) (by
    change winOf (atMate d).pos.turn.other = winOf d.other
    rw [(forced d).2.2.2.2.2.2.2.1])

#print axioms live
#print axioms lost_at_check
end ChessShuttle
