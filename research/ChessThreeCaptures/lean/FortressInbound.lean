import FortressBase

/-! No direct landing on a sealed square. The two members of each pair
belong to a single ray. A repeated square is the only possible blocker.
The subsequent local transition lemmas adapt ChessTwoCaptures. -/
namespace Fortress
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessMoveDecisions
open TwoCapture (oldFriend empty persist arrived hits)

private abbrev Pair := Square × Square
private def barriers (d : Color) (f : Fin 8) : Pair × Pair × Pair :=
  let u := row d
  let v := third d
  match f.val with
  | 0 => ((u 0,u 0),(u 1,v 2),(u 0,u 0))
  | 2 => ((u 1,u 1),(u 2,v 2),(u 3,v 4))
  | 3 => ((u 2,v 1),(u 3,v 3),(u 4,v 5))
  | 4 => ((u 3,v 2),(u 4,v 4),(u 5,v 6))
  | 5 => ((u 4,v 3),(u 5,v 5),(u 6,u 6))
  | _ => ((u 7,u 7),(u 6,v 5),(u 7,u 7))

private def plug (b : Board) (p : Pair) : Prop := b p.1 ≠ none ∨ b p.2 ≠ none
private def inZone (d : Color) (p : Pair) := inside d p.1 ∧ inside d p.2
private def onRay (a s : Square) (p : Pair) := Between a p.1 s ∧ Between a p.2 s

def shut (d : Color) (b : Board) (s : Square) : Prop :=
  let l := barriers d s.1
  s.2 = homeRank d ∧ s.1 ≠ 1 ∧ s.1 ≠ 6 ∧ plug b l.1 ∧ plug b l.2.1 ∧ plug b l.2.2
instance (d : Color) (b : Board) (s : Square) : Decidable (shut d b s) := by
  unfold shut plug
  infer_instance

private theorem localBarriers (d : Color) : ∀ f : Fin 8,
    let l := barriers d f
    inZone d l.1 ∧ inZone d l.2.1 ∧ inZone d l.2.2 := by
  unfold inZone
  cases d <;> decide +kernel

theorem shut_congr {d : Color} {b c : Board} {s : Square}
    (e : localEq d b c) (h : shut d b s) : shut d c s := by
  have move (p : Pair) (a : inZone d p) (x : plug b p) : plug c p := by
    unfold plug at *
    rwa [← e _ a.1, ← e _ a.2]
  obtain ⟨r,l,u,p,q,t⟩ := h
  obtain ⟨a,g,k⟩ := localBarriers d s.1
  exact ⟨r,l,u,move _ a p,move _ g q,move _ k t⟩

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
private theorem shapes (d : Color) : ∀ (f : Fin 8) (a : Square), ¬ inside d a →
    (f ≠ 1 ∧ f ≠ 6) →
    let s := home d f
    let l := barriers d f
    ¬ KnightJump a s ∧ ¬ KingStep a s ∧
    ((RookLine a s ∨ BishopLine a s) → onRay a s l.1 ∨ onRay a s l.2.1 ∨ onRay a s l.2.2) := by
  dsimp only
  unfold KnightJump KingStep RookLine BishopLine onRay
  cases d <;> decide +kernel

theorem forbidden {d : Color} {p : Position} {m : Move}
    (t : p.turn = d.other) (l : Legal p m)
    (z : ∀ a pc, p.board a = some pc → pc.color = d.other → ¬ inside d a)
    (h : shut d p.board m.dst) : False := by
  obtain ⟨pc,src,col,_,how⟩ := l.1
  have out := z _ _ src (col.trans t)
  obtain ⟨rank,nb,ng,left,central,right⟩ := h
  by_cases pawn : pc.kind = .pawn
  · rw [if_pos pawn] at how
    apply out
    right; left
    have step := how.1
    rw [t] at step
    rcases step with ⟨_,h,_⟩ | ⟨_,start,h,_⟩ | ⟨⟨_,h⟩,_⟩ <;>
      cases d <;> simp [rankOf,Color.other,homeRank,pawnRank,forward] at * <;> omega
  rw [if_neg pawn] at how
  have shape := shapes d m.dst.1 m.src out ⟨nb,ng⟩
  dsimp only [home] at shape
  rw [← rank,Prod.mk.eta] at shape
  obtain ⟨nj,nk,rays⟩ := shape
  have stop (ray : RookLine m.src m.dst ∨ BishopLine m.src m.dst)
      (free : Clear p.board m.src m.dst) : False := by
    have blockedRay {pair : Pair} (b : plug p.board pair) (r : onRay m.src m.dst pair) :
        False := b.elim (fun h => h (free _ r.1)) (fun h => h (free _ r.2))
    exact (rays ray).elim (blockedRay left) (Or.rec (blockedRay central) (blockedRay right))
  rcases how.2 with reach | ⟨_,castle⟩
  · cases kind : pc.kind <;> rw [Reaches,kind] at reach
    · exact nk reach
    · exact stop reach.1 reach.2
    · exact stop (.inl reach.1) reach.2
    · exact stop (.inr reach.1) reach.2
    · exact nj reach
    · exact pawn kind
  · have ne : homeRank p.turn ≠ homeRank d := by rw [t]; cases d <;> decide
    rcases castle with h | h <;> rw [h.2.1] at rank <;> exact ne rank

structure Ready (d : Color) (b : Board) (p : Position) : Prop where
  turn : p.turn = d.other
  ep : p.enPassant = none
  fit : Fits d b p.board
  layout : ok d b

variable {d : Color} {b : Board} {p : Position} {m : Move}

private theorem preserveAway (w : Ready d b p) (l : Legal p m) :
    away d (play p m).board := by
  intro x out eq
  cases h : (play p m).board x with
  | none => rw [h] at eq; contradiction
  | some pc =>
    rw [h,Option.map_some] at eq
    have old := oldFriend w.turn w.ep l h (Option.some.inj eq)
    exact w.fit.remote x out (by rw [old,Option.map_some]; exact eq)

private theorem localSame (w : Ready d b p) (l : Legal p m) :
    ∀ x, inside d x → x ≠ m.dst → b x = (play p m).board x := by
  intro x hn ne
  rw [w.fit.eq x hn]
  cases h : p.board x with
  | none => exact (empty w.turn w.ep l (near_of hn) h ne).symm
  | some pc =>
    have col : pc.color = d := by
      by_contra neq
      exact zone w.layout w.fit.eq x pc h (opposite neq) hn
    obtain ⟨c,k⟩ := pc
    change c = d at col
    subst c
    exact (persist w.turn w.ep l (near_of hn) h ne).symm

theorem inbound (w : Ready d b p) (l : Legal p m) (n : inside d m.dst) :
    Hit d b (play p m) m.dst ∧ ¬ shut d b m.dst ∧
    (FirstCapture.capture p m ↔ b m.dst ≠ none) := by
  refine ⟨⟨?_,n,localSame w l,preserveAway w l,arrived w.turn w.ep l (near_of n),?_⟩,?_,?_⟩
  · exact (congrArg Color.other w.turn).trans (opp2 d)
  · intro x e
    exact one w.layout w.fit x (oldFriend w.turn w.ep l e rfl)
  · intro shutHere
    exact forbidden w.turn l (zone w.layout w.fit.eq) (shut_congr w.fit.eq shutHere)
  · rw [w.fit.eq _ n]
    exact hits w.turn w.ep l

theorem outside (w : Ready d b p) (l : Legal p m) (n : ¬ inside d m.dst) :
    ¬ FirstCapture.capture p m ∧ Fits d b (play p m).board := by
  refine ⟨?_,⟨?_,preserveAway w l⟩⟩
  · intro take
    have notEmpty := (hits w.turn w.ep l).mp take
    obtain ⟨_,_,_,different,_⟩ := l.1
    cases e : p.board m.dst with
    | none => exact notEmpty e
    | some pc =>
      have col : pc.color = d := by
        by_contra neq
        exact different pc e ((opposite neq).trans w.turn.symm)
      exact w.fit.remote _ n (by rw [e,Option.map_some,col])
  · intro x hn
    exact localSame w l x hn (fun eq => n (eq ▸ hn))

theorem benign (w : Ready d b p)
    (h : Hit d b (play p m) m.dst)
    (u : harmless d b m.dst false) :
    ¬ Checkmate (play p m) := by
  have localEnemy : ∀ a pc, (play p m).board a = some pc → pc.color = d.other →
      inside d a → a = m.dst := by
    intro a pc eq col hn
    by_contra ne
    exact w.layout.1 a hn (by rw [h.same a hn ne,eq,Option.map_some,col])
  have full : (play p m).board m.dst ≠ none := by
    obtain ⟨pc,e,_⟩ := h.enemy
    rw [e]
    simp
  have noCheck := safeExcept h.king localEnemy
    (blocked_except h.same full w.layout.2.2)
    (notReach (harmless_congr h.same u) (fun e => by contradiction))
  intro mate
  have check := mate.1
  rw [h.turn] at check
  exact noCheck check

end Fortress
