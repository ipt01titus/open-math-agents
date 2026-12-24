import TwinTrapBase

/-! The two-knight shell gives exact thresholds on these histories.
The liveness argument follows ChessBlackH2/lean/ForcedHistory.lean. -/
namespace OwnCaptures.Twin
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessBoundedSearch
open ChessExecutable ChessMoveDecisions TwoCapture ChessReachableHistory
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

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


def reached (g : Game) := (∀ o, ¬ Ended g o) ∧ ¬ CanClaimDraw g

private theorem toPrefix {d : Color} {g : Game} {n : Nat} {ms : List Move}
    (track : Follows d g n ms)
    (u : ((((ms.foldl Game.next g).pos :: (ms.foldl Game.next g).earlier)).map (key d)).Nodup)
    (small : g.clock + ms.length < 99)
    (path : ∃ q, Reach (ms.foldl Game.next g).pos q ∧ Checkmate q)
    (atEnd : ∀ o, ¬ Ended (ms.foldl Game.next g) o) :
    Live g ms ∧ ((g.pos :: g.earlier).map (key d)).Nodup ∧ ∃ q, Reach g.pos q ∧ Checkmate q := by
  induction ms generalizing g n with
  | nil => exact ⟨atEnd,u,path⟩
  | cons m ms ih =>
    rw [Follows] at track
    simp only [List.length_cons] at small
    have le : (g.next m).clock ≤ g.clock + 1 := by
      simp only [Game.next]
      split <;> omega
    obtain ⟨rest,unique,q,reach,mate⟩ := ih track.2.2.2 u (by omega) path atEnd
    have prior : ((g.pos :: g.earlier).map (key d)).Nodup := (List.nodup_cons.mp unique).2
    have e := toLive track.1 prior (by omega) ⟨q,reach,mate⟩
    exact ⟨⟨e,noClaims prior (by omega),track.1,rest⟩,prior,q,
      reach.head ⟨m,track.1,rfl⟩,mate⟩

def contact (d : Color) (i : Bool) := (before d).next (jump d i)

theorem live (d : Color) (i : Bool) :
    Live initial (buildup d) ∧ reached (before d) ∧ reached (contact d i) ∧
    reached (middle d i) := by
  obtain ⟨_,l,_,_,reply,_,_,finish,_,mate⟩ := checked d i
  have bound : initial.clock + (buildup d).length < 99 := by cases d <;> decide
  have k : (before d).clock < 97 := by cases d <;> decide +kernel
  have k' : (contact d i).clock < 98 := by
    simp only [contact, Game.next]; split <;> omega
  have k'' : (middle d i).clock < 99 := by
    change ((contact d i).next (forced d)).clock < 99
    simp only [Game.next]; split <;> omega
  have v := distinct d i
  have v' : (((contact d i).pos :: (contact d i).earlier).map (key d)).Nodup :=
    (List.nodup_cons.mp v).2
  have v'' : (((before d).pos :: (before d).earlier).map (key d)).Nodup :=
    (List.nodup_cons.mp v').2
  let z := ((middle d i).next (jump d (!i))).pos
  have mt : Checkmate z := mate
  have path : Reach (middle d i).pos z := Relation.ReflTransGen.single ⟨_,finish,rfl⟩
  have path' : Reach (contact d i).pos z := path.head ⟨_,reply,rfl⟩
  have path'' : Reach (before d).pos z := path'.head ⟨_,l,rfl⟩
  have e := toLive l v'' (by omega) ⟨z,path',mt⟩
  have e' := toLive (g := contact d i) (m := forced d) reply v' (by omega) ⟨z,path,mt⟩
  have e'' := toLive (g := middle d i) (m := jump d (!i)) finish v k'' ⟨z,.refl,mt⟩
  exact ⟨(toPrefix (approach d) v'' bound ⟨z,path'',mt⟩ e).1,
    ⟨e,noClaims v'' (by omega)⟩,⟨e',noClaims v' (by omega)⟩,⟨e'',noClaims v k''⟩⟩

theorem unique (d : Color) (i : Bool) (m : Move) :
    Legal (contact d i).pos m ↔ m = forced d := by
  obtain ⟨_,_,_,_,l,_,only,_⟩ := checked d i
  exact ⟨fun h => (only m h).eq,fun e => e.symm ▸ l⟩

theorem pre (d : Color) :
    phases d 1 (before d) ∧ stages d 2 (before d) := by
  have st := atShell d
  refine ⟨shuttle _ _ st rfl,?_⟩
  have gate : gates d 6 (before d).pos := ⟨fun h => by contradiction,fun h => by contradiction⟩
  exact strategy d (before d) 6 _ st gate

theorem defeat (d : Color) (i : Bool) :
    Guarantees d.other (fun o => o = winOf d.other) (contact d i) ∧
    Guarantees d.other (fun o => o = winOf d.other) (before d) := by
  obtain ⟨turn,l,_,_,_,_,_,finish,_,mate⟩ := checked d i
  obtain ⟨_,e,e',e''⟩ := live d i
  have t : (contact d i).pos.turn = d := (congrArg Color.other turn).trans (opp2 _)
  have t' : (middle d i).pos.turn = d.other := congrArg Color.other t
  have t'' : ((middle d i).next (jump d (!i))).pos.turn = d :=
    (congrArg Color.other t').trans (opp2 _)
  have win : Guarantees d.other (fun o => o = winOf d.other) (contact d i) := by
    apply Guarantees.reply e'.1 (fun a => opp d (a.symm.trans t)) (fun h => (e'.2 h).elim)
    intro m lm
    rw [(unique d i m).mp lm]
    apply Guarantees.move (jump d (!i)) e''.1 t' finish
    exact .ended (.inl ⟨mate,rfl⟩)
      (by rw [t''])
  exact ⟨win,.move _ e.1 turn l win⟩

theorem thresholds (d : Color) (i : Bool) :
    ¬ phases d 2 (contact d i) ∧ ¬ phases d 2 (before d) ∧
    ¬ stages d 3 (before d) := by
  obtain ⟨turn,l,cap,_,_,cap',_,finish,cap'',mate⟩ := checked d i
  obtain ⟨_,e,e',e''⟩ := live d i
  have white : (before d).pos.turn ≠ d := fun t => opp d (turn.symm.trans t)
  have t : (contact d i).pos.turn = d := (congrArg Color.other turn).trans (opp2 _)
  have t' : (middle d i).pos.turn = d.other := congrArg Color.other t
  have black : (middle d i).pos.turn ≠ d := fun z => opp d (t'.symm.trans z)
  have t'' : ((middle d i).next (jump d (!i))).pos.turn = d :=
    (congrArg Color.other t').trans (opp2 _)
  have bad : ¬ phases d 1 ((middle d i).next (jump d (!i))) := by
    rw [phases]
    intro h
    have e : Ended ((middle d i).next (jump d (!i))) (winOf ((middle d i).next (jump d (!i))).pos.turn.other) :=
      .inl ⟨mate,rfl⟩
    cases h with
    | ended ended safe =>
      rcases ended with ⟨_,rfl⟩|⟨nm,_⟩
      · exact safe (by rw [t''])
      · exact nm mate
    | claim a _ _ => exact a _ e
    | move _ a _ _ _ _ => exact a _ e
    | reply a _ _ => exact a _ e
  have bad' : ¬ phases d 1 (middle d i) := by
    rw [phases]
    intro h
    cases h with
    | ended ended _ => exact e''.1 _ ended
    | claim _ w _ | move _ _ w _ _ _ => exact black w
    | reply _ _ all => exact bad (all _ finish)
  have fails : ¬ phases d 2 (contact d i) := by
    rw [phases]
    intro h
    cases h with
    | ended en _ => exact e'.1 _ en
    | claim _ _ how => exact e'.2 how
    | move m _ _ lm onCap _ =>
      rw [(unique d i m).mp lm] at onCap
      exact bad' (onCap cap')
    | reply _ w _ => exact w t
  refine ⟨fails,?_,?_⟩
  · rw [phases]
    intro h
    cases h with
    | ended en _ => exact e.1 _ en
    | claim _ w _ | move _ _ w _ _ _ => exact white w
    | reply _ _ all => exact fails (all _ l)
  · have final : ¬ stages d 1 (middle d i) := by
      rw [stages]
      intro h
      cases h with
      | ended en _ => exact e''.1 _ en
      | claim _ w _ | move _ _ w _ _ _ => exact black w
      | reply _ _ all _ => exact all _ finish cap'' t'' mate
    have middleLoss : ¬ stages d 2 (contact d i) := by
      rw [stages]
      intro h
      cases h with
      | ended en _ => exact e'.1 _ en
      | claim _ _ how => exact e'.2 how
      | move m _ _ lm onCap _ =>
        rw [(unique d i m).mp lm] at onCap
        exact final (onCap cap')
      | reply _ w _ _ => exact w t
    rw [stages]
    intro h
    cases h with
    | ended en _ => exact e.1 _ en
    | claim _ w _ | move _ _ w _ _ _ => exact white w
    | reply _ _ all _ => exact middleLoss (all _ l cap)

/-- The defender plays the prescribed moves only until the first opposing
entry into the protected zone. At that instant it receives complete freedom
of choice. The exit condition P can be any assertion about the game after
that first entry. The invariant need only be supplied at ongoing histories,
and an available claim excuses the defender from continuing. -/
def WaitUntil (d : Color) (P : Game → Prop) : Prop :=
  ∃ S : Nat → Game → Prop, S 0 initial ∧
  ∀ n g, S n g → (∀ o, ¬ Ended g o) →
    if g.pos.turn = d then
      CanClaimDraw g ∨ Legal g.pos (waitMove d n) ∧ S (n+1) (g.next (waitMove d n))
    else ∀ m, Legal g.pos m →
      if TwoCapture.inside d m.dst then P (g.next m) else S n (g.next m)

theorem required {d : Color} {P : Game → Prop} (h : WaitUntil d P) (i : Bool) :
    P (contact d i) := by
  obtain ⟨S,root,step⟩ := h
  have reach {g n ms} (a : Follows d g n ms) (l : Live g ms) (s : S n g) :
      ∃ k, S k (ms.foldl Game.next g) := by
    induction ms generalizing g n with
    | nil => exact ⟨n,s⟩
    | cons m ms ih =>
      rw [Follows] at a
      rw [Live] at l
      obtain ⟨lm,_,plan,rest⟩ := a
      have move := step n g s l.1
      by_cases t : g.pos.turn = d
      · rw [if_pos t] at move plan rest
        have use := (move.resolve_left l.2.1).2
        rw [← plan.eq] at use
        exact ih rest l.2.2.2 use
      · rw [if_neg t] at move plan rest
        have use := move m lm
        rw [if_neg plan] at use
        exact ih rest l.2.2.2 use
  obtain ⟨path,e,_⟩ := live d i
  obtain ⟨k,inside⟩ := reach (approach d) path root
  have use := step k (before d) inside e.1
  obtain ⟨t,l,_⟩ := checked d i
  rw [if_neg (show (before d).pos.turn ≠ d from fun h => opp d (t.symm.trans h))] at use
  have enters := use _ l
  rw [if_pos (show TwoCapture.inside d (jump d i).dst from .inr (.inl rfl))] at enters
  exact enters

theorem no_extension (d : Color) :
    ¬ WaitUntil d (phases d 2) ∧ ¬ WaitUntil d (Guarantees d (nonloss d)) := by
  have bad := (thresholds d false).1
  exact ⟨fun h => bad (required h false),
    fun h => bad (OwnCaptures.necessary d 2 _ (required h false))⟩

#print axioms live
#print axioms unique
#print axioms pre
#print axioms defeat
#print axioms thresholds
#print axioms no_extension
end OwnCaptures.Twin

