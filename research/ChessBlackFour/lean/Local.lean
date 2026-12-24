import Screen

/-! Board-parametric versions of the earlier local lemmas. Derived from
ChessTwoCaptures/lean/{Inbound,Crown,Take}.lean by @ipt01titus.
An additional trace clause records every hostile piece that remains. -/
namespace BlackFour.Local
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions TwoCapture
open FirstCapture (opp opp2 lone opposite)

structure Ready (d : Color) (b : Board) (p : Position) : Prop where
  turn : p.turn = d.other
  ep : p.enPassant = none
  fit : Fits d b p.board
  layout : ok d b
  king : b (FirstCapture.ksq d) = some ⟨d,.king⟩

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

theorem benign (w : Ready d b p) (_l : Legal p m)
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

theorem noKing {d : Color} {b : Board} {p : Position} {m : Move}
    (w : Ready d b p) (l : Legal p m) : m.dst ≠ FirstCapture.ksq d := by
  intro land
  have kin : p.board m.dst = some ⟨d,.king⟩ := by
    rw [land,← w.fit.eq _ (.inl rfl),w.king]
  have z := zone w.layout w.fit.eq
  have notCheck := safe (one w.layout w.fit) z
    (blocked_congr w.fit.eq w.layout.2.2)
  obtain ⟨pc,e,col,_,how⟩ := l.1
  apply notCheck
  refine ⟨_,kin,m.src,pc,e,col.trans w.turn,?_⟩
  split at how
  · next pawn =>
    rw [Reaches,pawn,col]
    rcases how.1 with h|h|h
    · rw [h.2.2] at kin; contradiction
    · rw [h.2.2.2.1] at kin; contradiction
    · exact h.1
  · rcases how.2 with r|⟨_,castle⟩
    · exact r
    · have h : m.dst.2 ≠ homeRank p.turn := by
        rw [land,w.turn]; cases d <;> decide
      rcases castle with s|s <;> rw [s.2.1] at h <;> exact (h rfl).elim

end BlackFour.Local

namespace BlackFour.Local
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions TwoCapture
open FirstCapture (opp)

private theorem endpoint {a s : Square} (ne : a ≠ s) : ¬ Between a s s := by
  rintro ⟨dx,dy,j,n,hx,hy,_,jn,fx,fy,gx,gy⟩
  have x : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
  have y : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
  apply ne
  apply Prod.ext
  · apply Fin.ext
    unfold fileOf at fx gx
    rcases x with rfl | rfl | rfl <;> simp only [Int.mul_neg,mul_one,mul_zero] at fx gx <;> omega
  · apply Fin.ext
    unfold rankOf at fy gy
    rcases y with rfl | rfl | rfl <;> simp only [Int.mul_neg,mul_one,mul_zero] at fy gy <;> omega

private theorem transferReach {d : Color} {b : Board} {p : Position} {s a : Square} {k : Kind}
    (h : Hit d b p s) (ne : a ≠ s)
    (r : Reaches (fun x => if inside d x then b x else some ⟨d,.king⟩) ⟨d,k⟩ a s) :
    Reaches p.board ⟨d,k⟩ a s := by
  have lift (e : Clear (fun x => if inside d x then b x else some ⟨d,.king⟩) a s) :
      Clear p.board a s := by
    intro x hx
    have old := e x hx
    dsimp only at old
    have xs : x ≠ s := fun eq => endpoint ne (eq ▸ hx)
    by_cases hn : inside d x
    · rw [if_pos hn,h.same x hn xs] at old
      exact old
    · rw [if_neg hn] at old
      cases old
  cases k
  · exact r
  · exact ⟨r.1,lift r.2⟩
  · exact ⟨r.1,lift r.2⟩
  · exact ⟨r.1,lift r.2⟩
  · exact r
  · exact r

private theorem singleStep {d : Color} {b : Board} {s a : Square}
    (r : Reaches b ⟨d,.pawn⟩ a s) : rankDist a s ≠ 2 := by
  change PawnDiagonal d a s at r
  have e := r.2
  unfold rankDist
  cases d <;> simp only [forward] at e <;> omega

theorem take {d : Color} {base : Board} {p : Position} {s a : Square} {k : Kind}
    (o : ok d base) (h : Hit d base p s) (c : canTake d base s a k) :
    let m : Move := ⟨a,s,none⟩
    Legal p m ∧ FirstCapture.capture p m ∧ (play p m).enPassant = none ∧
    Fits d (put base a s ⟨d,k⟩) (play p m).board ∧
    (∀ x j, (play p m).board x = some ⟨d.other,j⟩ → p.board x = some ⟨d.other,j⟩) := by
  obtain ⟨na,ne,g,nk,last,r,blocks⟩ := c
  obtain ⟨enemy,dest,col⟩ := h.enemy
  have t := h.turn
  have src : p.board a = some ⟨d,k⟩ := (h.same a na ne).symm.trans g
  have reach := transferReach h ne r
  have pseudo : PseudoLegal p ⟨a,s,none⟩ := by
    refine ⟨⟨d,k⟩,src,t.symm,?_,?_⟩
    · intro q e
      have eq := Option.some.inj (dest.symm.trans e)
      rw [← eq,t,col]
      exact opp d
    · change if k = .pawn then PawnMove p ⟨a,s,none⟩ else _
      split
      · next hp =>
        subst k
        refine ⟨Or.inr (Or.inr ⟨?_,Or.inl ⟨enemy,dest,?_⟩⟩),?_⟩
        · rw [t]; exact reach
        · rw [t]; exact col
        · simp [t,last]
      · exact ⟨rfl,Or.inl reach⟩
  have noEP : (play p ⟨a,s,none⟩).enPassant = none := by
    by_cases pawn : k = .pawn
    · subst k
      simp [play,src,t,singleStep reach]
    · simp [play,src,t,pawn]
  have eq : (play p ⟨a,s,none⟩).board = put p.board a s ⟨d,k⟩ := by
    simp [play,src,dest,t,nk,put]
  let b := put p.board a s ⟨d,k⟩
  have fit : Fits d (put base a s ⟨d,k⟩) b := by
    constructor
    · intro x hn
      by_cases xs : x = s
      · simp [b,put,xs]
      by_cases xa : x = a
      · simp [b,put,xa,ne]
      simp only [b,put,Function.update_of_ne xs,Function.update_of_ne xa,h.same x hn xs]
    · intro x far
      have xs : x ≠ s := fun e => far (e.symm ▸ h.here)
      have xa : x ≠ a := fun e => far (e.symm ▸ na)
      simp only [b,put,Function.update_of_ne xs,Function.update_of_ne xa]
      exact h.remote x far
  have old {x : Square} {pc : Piece} (e : b x = some pc) (xs : x ≠ s) :
      p.board x = some pc := by
    unfold b put at e
    rw [Function.update_of_ne xs] at e
    by_cases xa : x = a
    · rw [xa,Function.update_self] at e; cases e
    · rwa [Function.update_of_ne xa] at e
  have other {x : Square} {pc : Piece} (e : b x = some pc) (colour : pc.color = d.other) :
      x ≠ s := by
    rintro rfl
    have eqp : (⟨d,k⟩ : Piece) = pc := Option.some.inj (by simpa [b,put] using e)
    rw [← eqp] at colour
    exact opp d colour.symm
  have safeBoard : ¬ InCheck b d := by
    apply safe _ _ (blocked_congr fit.eq blocks)
    · intro x e
      by_cases xs : x = s
      · simp [b,put,xs,nk] at e
      exact h.king x (old e xs)
    · intro x pc e colour hn
      have xs := other e colour
      have before := old e xs
      exact o.1 x hn (by rw [h.same x hn xs,before,Option.map_some,colour])
  refine ⟨⟨pseudo,?_⟩,Or.inl ?_,noEP,?_,?_⟩
  · rw [eq,t]
    exact safeBoard
  · change p.board s ≠ none
    rw [dest]
    simp
  · rw [eq]; exact fit
  · intro x j e
    rw [eq] at e
    exact old e (other e rfl)

end BlackFour.Local
