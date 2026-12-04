import ChessFacingTypes
import ChessKingsPersist

/-! A facing pair on a file survives straight pushes by either member.
Breaking the pair costs a diagonal pawn move or the loss of a pawn with a positive promotion distance. -/
namespace ChessFacingFiles
open OMA.S_wp_first_move_advantage_in_chess ChessPawnHistory ChessResourceBudget

private theorem as_pawn {p : Position} {m : Move} (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) : PawnMove p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [pawn] at hs
  cases hs
  simpa using how

private def basic (p : Position) (m : Move) : Board :=
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  Function.update (Function.update p.board m.src none) m.dst moved

private def epBoard (p : Position) (m : Move) : Board :=
  if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
    Function.update (basic p m) (m.dst.1,m.src.2) none else basic p m

private theorem after_castle {p : Position} {m : Move} {c : Color} {t : Square}
    (hm : Legal p m) (havePawn : epBoard p m t = some ⟨c,.pawn⟩) :
    (play p m).board t = some ⟨c,.pawn⟩ := by
  let b₂ := epBoard p m
  change (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) t = _
  change b₂ t = _ at havePawn
  split
  · rename_i h
    obtain ⟨king,src,dst⟩ := h
    have castle := ChessKingsPersist.castle_short hm king src dst
    have noep : b₂ = basic p m := by simp [b₂,epBoard,king]
    have rook : b₂ (7,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
      simpa [noep,basic,src,dst,Function.update_apply] using castle.2.2.2.2.1
    have empty : b₂ (5,homeRank p.turn) = none := by
      simpa [noep,basic,src,dst,Function.update_apply] using castle.2.2.2.2.2.1
    have a : t ≠ (7,homeRank p.turn) := by intro eq; subst t; simp [rook] at havePawn
    have b : t ≠ (5,homeRank p.turn) := by intro eq; subst t; simp [empty] at havePawn
    rwa [Function.update_of_ne b,Function.update_of_ne a]
  · split
    · rename_i h
      obtain ⟨king,src,dst⟩ := h
      have castle := ChessKingsPersist.castle_long hm king src dst
      have noep : b₂ = basic p m := by simp [b₂,epBoard,king]
      have rook : b₂ (0,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
        simpa [noep,basic,src,dst,Function.update_apply] using castle.2.2.2.2.1
      have empty : b₂ (3,homeRank p.turn) = none := by
        simpa [noep,basic,src,dst,Function.update_apply] using castle.2.2.2.2.2.2.2.1
      have a : t ≠ (0,homeRank p.turn) := by intro eq; subst t; simp [rook] at havePawn
      have b : t ≠ (3,homeRank p.turn) := by intro eq; subst t; simp [empty] at havePawn
      rwa [Function.update_of_ne b,Function.update_of_ne a]
    · exact havePawn

private theorem diagonal_of_ep {p : Position} {m : Move} (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) (file : m.src.1 ≠ m.dst.1)
    (empty : p.board m.dst = none) : PawnDiagonal p.turn m.src m.dst ∧ p.enPassant = some m.dst := by
  have move := (as_pawn hm pawn).1
  rcases move with straight | double | ⟨diag,capture | target⟩
  · have eq := straight.1
    unfold fileOf at eq
    exact (file (Fin.ext (by exact_mod_cast eq.symm))).elim
  · have eq := double.1
    unfold fileOf at eq
    exact (file (Fin.ext (by exact_mod_cast eq.symm))).elim
  · obtain ⟨_,h,_⟩ := capture
    simp [empty] at h
  · exact ⟨diag,target⟩

private theorem stationary_loss {p : Position} {m : Move} {c : Color} {t : Square}
    (hm : Legal p m) (ep : ChessKingsPersist.EpSound p)
    (src : t ≠ m.src) (old : p.board t = some ⟨c,.pawn⟩)
    (gone : (play p m).board t ≠ some ⟨c,.pawn⟩) :
    t.1 = m.dst.1 ∧ c = p.turn.other ∧ (t = m.dst ∨ DiagonalPawn p m) := by
  by_cases dst : t = m.dst
  · subst t
    have ne := hm.1.choose_spec.2.2.1 _ old
    have co : c = p.turn.other := by
      change c ≠ p.turn at ne
      cases c <;> cases h : p.turn <;> simp_all [Color.other]
    exact ⟨rfl,co,.inl rfl⟩
  · have base : basic p m t = some ⟨c,.pawn⟩ := by
      simp [basic,Function.update_of_ne src,Function.update_of_ne dst,old]
    have missing : epBoard p m t ≠ some ⟨c,.pawn⟩ := fun good => gone (after_castle hm good)
    unfold epBoard at missing
    split at missing
    · rename_i cond
      obtain ⟨pawn,file,empty⟩ := cond
      by_cases eq : t = (m.dst.1,m.src.2)
      · subst t
        obtain ⟨diag,target⟩ := diagonal_of_ep hm pawn file empty
        have victim := ep _ _ target diag
        rw [old] at victim
        cases victim
        exact ⟨rfl,rfl,.inr ⟨pawn,file⟩⟩
      · exact (missing (by rwa [Function.update_of_ne eq])).elim
    · exact (missing base).elim

private theorem straight_survives {p : Position} {m : Move} {t : Square}
    (hm : Legal p m) (pawn : p.board m.src = some ⟨p.turn,.pawn⟩)
    (straight : m.src.1 = m.dst.1) (col : m.src.1 = t.1)
    (occupied : p.board t ≠ none) (ahead : advance p.turn m.src < advance p.turn t) :
    advance p.turn m.dst < advance p.turn t ∧ (play p m).board m.dst = some ⟨p.turn,.pawn⟩ := by
  have pm := as_pawn hm pawn
  have file : m.dst.1 = t.1 := straight.symm.trans col
  have order : advance p.turn m.dst < advance p.turn t := by
    rcases pm.1 with single | double | diagonal
    · have dd : m.dst.2.val ≠ t.2.val :=
        fun e => occupied ((Prod.ext file (Fin.ext e) : m.dst = t) ▸ single.2.2)
      have step := single.2.1
      cases co : p.turn <;> simp only [co,advance,rankOf,forward] at * <;> omega
    · have dd : m.dst.2.val ≠ t.2.val :=
        fun e => occupied ((Prod.ext file (Fin.ext e) : m.dst = t) ▸ double.2.2.2.1)
      have mid : t.2.val ≠ (passedRank p.turn).val := by
        intro eq
        have square : t = (m.src.1,passedRank p.turn) := Prod.ext col.symm (Fin.ext eq)
        exact occupied (square ▸ double.2.2.2.2)
      have start := congrArg Fin.val double.2.1
      have step := double.2.2.1
      cases co : p.turn <;> simp [co,pawnRank,passedRank,advance,rankOf,forward] at * <;> omega
    · have bad := diagonal.1.1
      simp [fileDist,fileOf,straight] at bad
  have near : m.dst.2 ≠ lastRank p.turn := by
    intro far
    have edge := congrArg Fin.val far
    have low := t.2.isLt
    cases co : p.turn <;> simp [co,advance,rankOf,lastRank] at * <;> omega
  have prom : m.promotion = none := by simpa [near] using pm.2
  exact ⟨order,by simp [play,pawn,prom,straight]⟩

theorem lost {p : Position} {m : Move} {f : Fin 8} (hm : Legal p m)
    (ep : ChessKingsPersist.EpSound p) (before : Facing p f) (after : ¬ Facing (play p m) f) :
    (f = m.src.1 ∧ DiagonalPawn p m) ∨ (f = m.dst.1 ∧ TakesPawn p m) := by
  obtain ⟨w,b,lt,hw,hb⟩ := before
  by_contra failure
  apply after
  have keep (c : Color) (t : Square) (tf : t.1 = f) (old : p.board t = some ⟨c,.pawn⟩)
      (pos : 0 < distance c t) (src : t ≠ m.src) : (play p m).board t = some ⟨c,.pawn⟩ := by
    by_contra gone
    obtain ⟨dst,col,reason⟩ := stationary_loss hm ep src old gone
    subst c
    exact failure (.inr ⟨tf.symm.trans dst, t,reason,old,gone,pos⟩)
  have wpos : 0 < distance .white (f,w) := by
    have := b.isLt
    change w.val < b.val at lt
    simp [distance,advance,rankOf]; omega
  have bpos : 0 < distance .black (f,b) := by
    change w.val < b.val at lt
    simp [distance,advance,rankOf]; omega
  by_cases ws : (f,w) = m.src
  · have pawn : p.board m.src = some ⟨.white,.pawn⟩ := ws ▸ hw
    obtain ⟨pc,hs,turn,_,_⟩ := hm.1
    rw [pawn] at hs
    cases hs
    change .white = p.turn at turn
    have fsrc : f = m.src.1 := congrArg Prod.fst ws
    have straight : m.src.1 = m.dst.1 := by
      by_contra diff
      exact failure (.inl ⟨fsrc,turn ▸ pawn,diff⟩)
    have bs : (f,b) ≠ m.src := by
      intro eq
      have e : b = w := congrArg Prod.snd (eq.trans ws.symm)
      exact (ne_of_lt lt) e.symm
    have h := straight_survives (t := (f,b)) hm (turn ▸ pawn) straight fsrc.symm
      (by simp [hb]) (by rw [← turn,← ws]; simp [advance,rankOf]; exact_mod_cast lt)
    refine ⟨m.dst.2,b,?_,?_,keep _ _ rfl hb bpos bs⟩
    · have order := h.1
      rw [← turn] at order
      change m.dst.2.val < b.val
      change (m.dst.2.val : ℤ) < (b.val : ℤ) at order
      omega
    · have atDst : (f,m.dst.2) = m.dst := Prod.ext (fsrc.trans straight) rfl
      simpa only [atDst,← turn] using h.2
  · by_cases bs : (f,b) = m.src
    · have pawn : p.board m.src = some ⟨.black,.pawn⟩ := bs ▸ hb
      obtain ⟨pc,hs,turn,_,_⟩ := hm.1
      rw [pawn] at hs
      cases hs
      change .black = p.turn at turn
      have fsrc : f = m.src.1 := congrArg Prod.fst bs
      have straight : m.src.1 = m.dst.1 := by
        by_contra diff
        exact failure (.inl ⟨fsrc,turn ▸ pawn,diff⟩)
      have h := straight_survives (t := (f,w)) hm (turn ▸ pawn) straight fsrc.symm
        (by simp [hw]) (by rw [← turn,← bs]; simp [advance,rankOf]; exact_mod_cast lt)
      refine ⟨w,m.dst.2,?_,keep _ _ rfl hw wpos ws,?_⟩
      · have order := h.1
        rw [← turn] at order
        change w.val < m.dst.2.val
        change (7 : ℤ) - m.dst.2.val < 7 - w.val at order
        omega
      · have atDst : (f,m.dst.2) = m.dst := Prod.ext (fsrc.trans straight) rfl
        simpa only [atDst,← turn] using h.2
    · exact ⟨w,b,lt,keep _ _ rfl hw wpos ws,keep _ _ rfl hb bpos bs⟩

#print axioms lost
end ChessFacingFiles
