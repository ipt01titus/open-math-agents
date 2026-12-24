import SharpKeys
import SharpWhiteKeys
import SharpWhite
namespace OwnCaptures.Sharp
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessReachableHistory FirstCapture ChessBoundedSearch
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem checked (d : Color) : trace d initial 0 (prefixMoves d) := by
  cases d
  · exact checkedWhite
  · exact checkedBlack

theorem distinct (d : Color) :
    (((endpoint d).pos :: (endpoint d).earlier).map (key d)).Nodup := by
  cases d
  · exact distinctWhite
  · exact distinctBlack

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

def Live (g : Game) : List Move → Prop
  | [] => ∀ o, ¬ Ended g o
  | m::ms => (∀ o, ¬ Ended g o) ∧ ¬ CanClaimDraw g ∧ Legal g.pos m ∧ Live (g.next m) ms

private theorem toLive {d : Color} {g : Game} {m : Move}
    (l : Legal g.pos m) (u : ((g.pos :: g.earlier).map (key d)).Nodup)
    (small : g.clock < 99) (path : ∃ q, Reach (g.next m).pos q ∧ Checkmate q) :
    ∀ o, ¬ Ended g o := by
  rintro o (⟨cm,_⟩ | ⟨_,_,st|dead|five|late⟩)
  · exact cm.2 ⟨_,l⟩
  · exact st.2 ⟨_,l⟩
  · obtain ⟨q,line,mate⟩ := path
    exact dead ⟨q,line.head ⟨m,l,rfl⟩,mate⟩
  · have := once u g.pos
    rw [repeated_count] at five
    omega
  · omega

def WinInOne (d : Color) (g : Game) :=
  (∀ o, ¬ Ended g o) ∧ g.pos.turn = d.other ∧
  Legal g.pos (finish d) ∧ Checkmate (g.next (finish d)).pos

private theorem certify {d : Color} {g : Game} {ms : List Move} {n : Nat}
    (r : trace d g n ms) (v : Route d n g)
    (u : let z := ms.foldl Game.next g; ((z.pos :: z.earlier).map (key d)).Nodup)
    (small : g.clock + ms.length < 99) :
    Live g ms ∧ Route d 14 (ms.foldl Game.next g) ∧ WinInOne d (ms.foldl Game.next g) ∧
      (g.earlier.map (key d)).Nodup ∧ ∃ q, Reach g.pos q ∧ Checkmate q := by
  induction ms generalizing g n with
  | nil =>
    rw [trace] at r
    obtain ⟨rfl,t,l,mate⟩ := r
    have e := toLive (d := d) l u (by simpa using small) ⟨_,.refl,mate⟩
    exact ⟨e,v,⟨e,t,l,mate⟩,(List.nodup_cons.mp u).2,(g.next (finish d)).pos,Relation.ReflTransGen.single ⟨_,l,rfl⟩,mate⟩
  | cons m ms ih =>
    rw [trace] at r
    simp only [List.length_cons] at small
    have le : (g.next m).clock ≤ g.clock + 1 := by
      simp only [Game.next]
      split <;> omega
    obtain ⟨rest,route,win,unique,q,path,mate⟩ :=
      ih r.2 (.step m v r.1) u (by omega)
    change ((g.pos :: g.earlier).map (key d)).Nodup at unique
    have e := toLive r.1 unique (by omega) ⟨q,path,mate⟩
    exact ⟨⟨e,noClaims unique (by omega),r.1,rest⟩,route,win,
      (List.nodup_cons.mp unique).2,q,path.head ⟨m,r.1,rfl⟩,mate⟩

theorem sharp (d : Color) : Live initial (prefixMoves d) ∧ Route d 14 (endpoint d) ∧
    WinInOne d (endpoint d) ∧ Guarantees d.other (fun o => o = winOf d.other) (endpoint d) ∧
    ¬ Guarantees d (nonloss d) (endpoint d) := by
  obtain ⟨path,route,win,_⟩ := certify (checked d) .start (distinct d) (by cases d <;> decide)
  obtain ⟨live,turn,l,mate⟩ := win
  have t : ((endpoint d).next (finish d)).pos.turn = d :=
    (congrArg Color.other turn).trans (opp2 d)
  refine ⟨path,route,⟨live,turn,l,mate⟩,?_,?_⟩
  · apply Guarantees.move (finish d) live turn l
    exact Guarantees.ended (.inl ⟨mate,rfl⟩) (by
      change winOf ((endpoint d).next (finish d)).pos.turn.other = winOf d.other
      rw [t])
  · intro survive
    cases survive with
    | ended e _ => exact live _ e
    | claim _ h _ _ => exact opp d (turn.symm.trans h)
    | move _ _ h _ _ => exact opp d (turn.symm.trans h)
    | reply _ _ _ all =>
      exact (ChessBoundedSearch.necessary d 1 (all _ l)).1 mate t

#print axioms sharp
end OwnCaptures.Sharp
