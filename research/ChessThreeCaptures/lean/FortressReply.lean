import FortressInbound

/-! Legal nonking replies using only known local squares.
The capture proof is adapted from ChessTwoCaptures/lean/Take.lean. -/
namespace Fortress
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessMoveDecisions

def canTake (d : Color) (b : Board) (s a : Square) (k : Kind) : Prop :=
  inside d a ∧ a ≠ s ∧ b a = some ⟨d,k⟩ ∧ k ≠ .king ∧ s.2 ≠ lastRank d ∧
  Reaches (fun x => if inside d x then b x else some ⟨d,.king⟩) ⟨d,k⟩ a s ∧
  blocked d (put b a s ⟨d,k⟩)

instance (d : Color) (b : Board) (s a : Square) (k : Kind) :
    Decidable (canTake d b s a k) := by
  unfold canTake
  infer_instance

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
    (same : ∀ x, inside d x → x ≠ s → b x = p.board x) (ne : a ≠ s)
    (r : Reaches (fun x => if inside d x then b x else some ⟨d,.king⟩) ⟨d,k⟩ a s) :
    Reaches p.board ⟨d,k⟩ a s := by
  have lift (e : Clear (fun x => if inside d x then b x else some ⟨d,.king⟩) a s) :
      Clear p.board a s := by
    intro x hx
    have old := e x hx
    dsimp only at old
    have xs : x ≠ s := fun eq => endpoint ne (eq ▸ hx)
    by_cases hn : inside d x
    · rw [if_pos hn,same x hn xs] at old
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

theorem take {d : Color} {layout : Board} {p : Position} {s a : Square} {k : Kind}
    (o : ok d layout) (h : Hit d layout p s) (c : canTake d layout s a k) :
    let m : Move := ⟨a,s,none⟩
    Legal p m ∧ FirstCapture.capture p m ∧ (play p m).enPassant = none ∧
    Fits d (put layout a s ⟨d,k⟩) (play p m).board := by
  obtain ⟨na,ne,g,nk,last,r,blocks⟩ := c
  obtain ⟨enemy,dest,col⟩ := h.enemy
  have t := h.turn
  have src : p.board a = some ⟨d,k⟩ := (h.same a na ne).symm.trans g
  have reach := transferReach h.same ne r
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
  have fit : Fits d (put layout a s ⟨d,k⟩) b := by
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
  refine ⟨⟨pseudo,?_⟩,Or.inl ?_,noEP,?_⟩
  · rw [eq,t]
    exact safeBoard
  · change p.board s ≠ none
    rw [dest]
    simp
  · rw [eq]; exact fit

def waitPlan (d : Color) (b c : Board) (a s : Square) (k : Kind) :=
  inside d s ∧ b s = none ∧ k ≠ .pawn ∧ canTake d b s a k ∧
  localEq d c (put b a s ⟨d,k⟩)
instance (d : Color) (b c : Board) (a s : Square) (k : Kind) :
    Decidable (waitPlan d b c a s k) := by
  unfold waitPlan
  infer_instance

theorem waitMove {d : Color} {b c : Board} {p : Position} {s a : Square} {k : Kind}
    (t : p.turn = d) (fit : Fits d b p.board) (o : ok d c) (plan : waitPlan d b c a s k) :
    let m : Move := ⟨a,s,none⟩
    Legal p m ∧ ¬ capture p m ∧ Ready d c (play p m) := by
  obtain ⟨di,dst,np,⟨si,ne,src,nk,_,r,_⟩,result⟩ := plan
  rw [fit.eq _ si] at src
  rw [fit.eq _ di] at dst
  have reach := transferReach (p := p) (fun x n _ => fit.eq x n) ne r
  let m : Move := ⟨a,s,none⟩
  have board : (play p m).board = put p.board a s ⟨d,k⟩ := by
    simp [m,play,src,dst,t,nk,np,put]
  have post : Fits d c (play p m).board := by
    rw [board]
    constructor
    · intro x localX
      rw [result _ localX]
      unfold put
      by_cases ds : x = s
      · rw [ds,Function.update_self,Function.update_self]
      rw [Function.update_of_ne ds,Function.update_of_ne ds]
      by_cases ss : x = a
      · rw [ss,Function.update_self,Function.update_self]
      rw [Function.update_of_ne ss,Function.update_of_ne ss,fit.eq _ localX]
    · intro x far
      have ds : x ≠ s := fun e => far (e.symm ▸ di)
      have ss : x ≠ a := fun e => far (e.symm ▸ si)
      rw [put,Function.update_of_ne ds,Function.update_of_ne ss]
      exact fit.remote x far
  refine ⟨⟨?_,?_⟩,?_,congrArg Color.other t,?_,post,o⟩
  · refine ⟨⟨d,k⟩,src,t.symm,?_,?_⟩
    · intro q e; change p.board s = some q at e; rw [dst] at e; cases e
    · rw [if_neg (show (⟨d,k⟩ : Piece).kind ≠ .pawn from np)]
      exact ⟨rfl,.inl reach⟩
  · rw [t]
    exact safe (one o post) (zone o post.eq) (blocked_congr post.eq o.2.2)
  · rintro (hit | ⟨pawn,_⟩)
    · exact hit dst
    · change p.board a = some _ at pawn
      rw [src] at pawn
      exact np (congrArg Piece.kind (Option.some.inj pawn))
  · simp [play,src,t,np]

end Fortress
