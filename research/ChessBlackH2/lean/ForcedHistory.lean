import ForcedPrefix

/-! Lift the local forced recapture to a fully legal line from the initial
position. As in SharpOutcome, a projection with distinct values proves that
no claim by repetition is available. The mate suffix also witnesses that no
position on the way is dead. -/
namespace OwnCaptures.Forced
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessReachableHistory FirstCapture ChessBoundedSearch
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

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

def Reached (d : Color) (g : Game) :=
  g.pos = position d ∧ Route d 13 g ∧ Route d 14 (g.next (takeQueen d)) ∧
  (∀ o, ¬ Ended g o) ∧ ¬ CanClaimDraw g ∧
  (∀ o, ¬ Ended (g.next (takeQueen d)) o) ∧ ¬ CanClaimDraw (g.next (takeQueen d))

private theorem certify {d : Color} {g : Game} {ms : List Move} {n : Nat}
    (r : trace d g n ms) (v : Route d n g)
    (p : (ms.foldl Game.next g).pos = position d)
    (u : let z := (ms.foldl Game.next g).next (takeQueen d); ((z.pos :: z.earlier).map (key d)).Nodup)
    (small : g.clock + ms.length + 1 < 99) :
    Live g ms ∧ Reached d (ms.foldl Game.next g) ∧
      (g.earlier.map (key d)).Nodup ∧ ∃ q, Reach g.pos q ∧ Checkmate q := by
  induction ms generalizing g n with
  | nil =>
    rw [trace] at r
    subst n
    change g.pos = position d at p
    have test : Test d g.pos := p.symm ▸ checked d
    obtain ⟨turn,_,l,cap,_,leg,mate⟩ := test
    let a := g.next (takeQueen d)
    let z := a.next (knightMate d)
    change ((a.pos :: a.earlier).map (key d)).Nodup at u
    have up : ((g.pos :: g.earlier).map (key d)).Nodup := (List.nodup_cons.mp u).2
    have path : Reach a.pos z.pos := Relation.ReflTransGen.single ⟨_,leg,rfl⟩
    have le : a.clock ≤ g.clock + 1 := by
      simp only [a,Game.next]
      split <;> omega
    have e := toLive l up (by omega) ⟨z.pos,path,mate⟩
    have ea := toLive (g := a) (m := knightMate d) leg u (by omega) ⟨z.pos,.refl,mate⟩
    have s := Route.step (takeQueen d) v l
    rw [if_pos (And.intro turn cap)] at s
    exact ⟨e,⟨p,v,s,e,noClaims (g := g) up (by omega),ea,noClaims (g := a) u (by omega)⟩,
      (List.nodup_cons.mp up).2,z.pos,path.head ⟨_,l,rfl⟩,mate⟩
  | cons m ms ih =>
    rw [trace] at r
    simp only [List.length_cons] at small
    have le : (g.next m).clock ≤ g.clock + 1 := by
      simp only [Game.next]
      split <;> omega
    obtain ⟨rest,route,unique,q,path,mate⟩ :=
      ih r.2 (.step m v r.1) p u (by omega)
    change ((g.pos :: g.earlier).map (key d)).Nodup at unique
    have e := toLive r.1 unique (by omega) ⟨q,path,mate⟩
    exact ⟨⟨e,noClaims unique (by omega),r.1,rest⟩,route,
      (List.nodup_cons.mp unique).2,q,path.head ⟨m,r.1,rfl⟩,mate⟩

def Result (d : Color) : Prop :=
  let g := endpoint d
  Live initial (prefixMoves d) ∧ Reached d g ∧
  (∀ m, Legal g.pos m ↔ m = takeQueen d) ∧
  Legal (g.next (takeQueen d)).pos (knightMate d) ∧
  Checkmate ((g.next (takeQueen d)).next (knightMate d)).pos ∧
  phases d 1 g ∧ ¬ phases d 2 g ∧
  Guarantees d.other (fun o => o = winOf d.other) g ∧ ¬ Guarantees d (nonloss d) g

theorem realize (d : Color) (r : trace d initial 0 (prefixMoves d))
    (p : (endpoint d).pos = position d) (u : distinct d) : Result d := by
  obtain ⟨line,reach,_⟩ := certify r .start p u (by cases d <;> decide)
  have h : Reached d (endpoint d) := reach
  obtain ⟨_,_,_,live,claim,after,_⟩ := h
  have test : Test d (endpoint d).pos := p.symm ▸ checked d
  obtain ⟨_,_,leg,_,only,r,mate⟩ := test
  refine ⟨line,reach,?_,r,mate,forced d (endpoint d) p live claim after⟩
  intro m
  constructor
  · intro l
    obtain ⟨a,b,c⟩ := only m l
    cases m
    simp only at a b c
    rw [a,b,c]
  · rintro rfl
    exact leg

#print axioms realize
end OwnCaptures.Forced
