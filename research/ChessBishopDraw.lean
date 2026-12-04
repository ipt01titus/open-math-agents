import ChessHistorySearch

/-! Dead positions when every non-king is a bishop on the same square colour.
The material invariant permits captures and arbitrarily many such bishops of either side. -/
namespace ChessBishopDraw
open OMA.S_wp_first_move_advantage_in_chess ChessBareKing

def shade (s : Square) : Nat := (s.1.val + s.2.val) % 2

def Fits (band : Nat) (loc : Color → Square) (s : Square) (pc : Piece) : Prop :=
  (pc.kind = .king ∧ s = loc pc.color) ∨ (pc.kind = .bishop ∧ shade s = band)

def Class (band : Nat) (b : Board) : Prop :=
  ∃ loc, ∀ s pc, b s = some pc → Fits band loc s pc

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private instance (a b : Square) : Decidable (KingStep a b) := by unfold KingStep; infer_instance
private instance (a b : Square) : Decidable (BishopLine a b) := by unfold BishopLine; infer_instance

private theorem diagonal_shade : ∀ a t : Square, BishopLine a t → shade a = shade t := by decide
private theorem step_flip : ∀ a t : Square, KingStep a t → KingStep t a := by decide
private theorem short_distance : ∀ a t : Square, KingStep a t → a.1 = 4 → t.1 ≠ 6 ∧ t.1 ≠ 2 := by decide
private theorem orthogonal : ∀ k : Square, ∃ t : Square, KingStep k t ∧ shade t ≠ shade k := by decide

def upd (b : Board) (m : Move) (pc : Piece) : Board :=
  Function.update (Function.update b m.src none) m.dst (some pc)

private theorem plain {p : Position} {m : Move} {pc : Piece}
    (hs : p.board m.src = some pc) (np : pc.kind ≠ .pawn) (prom : m.promotion = none)
    (sh : ¬(p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (6,homeRank p.turn)))
    (lo : ¬(p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (2,homeRank p.turn))) :
    (play p m).board = upd p.board m pc := by
  have pawn : p.board m.src ≠ some ⟨p.turn, .pawn⟩ := by
    intro eq
    rw [hs] at eq
    exact np (congrArg Piece.kind (Option.some.inj eq))
  simp only [play, if_neg sh, if_neg lo, pawn, false_and, if_false]
  simp [upd,hs,prom]

private theorem ordinary {band : Nat} {p : Position} {m : Move} (hm : Legal p m)
    (hc : Class band p.board) :
    ∃ pc, p.board m.src = some pc ∧ Reaches p.board pc m.src m.dst ∧
      (play p m).board = upd p.board m pc := by
  obtain ⟨loc, pieces⟩ := hc
  obtain ⟨pc, hs, col, _, how⟩ := hm.1
  have kinds := pieces _ _ hs
  have np : pc.kind ≠ .pawn := by rcases kinds with ⟨h,_⟩ | ⟨h,_⟩ <;> simp [h]
  have noRook (s : Square) : p.board s ≠ some ⟨p.turn,.rook⟩ := by
    intro eq
    rcases pieces _ _ eq with ⟨h,_⟩ | ⟨h,_⟩ <;> cases h
  have sh : ¬(p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (6,homeRank p.turn)) :=
    fun ⟨king,src,dst⟩ => noRook _ (ChessCaptureHistory.short_rook hm king src dst)
  have lo : ¬(p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (2,homeRank p.turn)) :=
    fun ⟨king,src,dst⟩ => noRook _ (ChessCaptureHistory.long_rook hm king src dst)
  rw [if_neg np] at how
  refine ⟨pc, hs, ?_, plain hs np how.1 sh lo⟩
  rcases how.2 with reach | ⟨_,short | long⟩
  · exact reach
  · exact False.elim (noRook _ short.2.2.2.2.1)
  · exact False.elim (noRook _ long.2.2.2.2.1)

theorem class_next {band : Nat} {p : Position} {m : Move} (hc : Class band p.board)
    (hm : Legal p m) : Class band (play p m).board := by
  obtain ⟨pc,hs,reach,board⟩ := ordinary hm hc
  obtain ⟨loc,pieces⟩ := hc
  let loc' := fun c => if pc.kind = .king ∧ c = pc.color then m.dst else loc c
  refine ⟨loc', ?_⟩
  intro s q hq
  rw [board] at hq
  by_cases dst : s = m.dst
  · subst s
    have eq : pc = q := by simpa [upd] using hq
    subst q
    rcases pieces _ _ hs with ⟨hk,_⟩ | ⟨hb,tint⟩
    · exact Or.inl ⟨hk, by simp [loc',hk]⟩
    · simp only [Reaches,hb] at reach
      have diag := reach.1
      exact Or.inr ⟨hb, (diagonal_shade _ _ diag).symm.trans tint⟩
  · by_cases src : s = m.src
    · rw [upd,Function.update_of_ne dst,src,Function.update_self] at hq
      contradiction
    · have was : p.board s = some q := by simpa [upd, Function.update_of_ne dst, Function.update_of_ne src] using hq
      rcases pieces _ _ was with ⟨hk,hpos⟩ | bishop
      · refine Or.inl ⟨hk, ?_⟩
        have different : ¬ (pc.kind = .king ∧ q.color = pc.color) := by
          rintro ⟨kind,color⟩
          rcases pieces _ _ hs with ⟨_,start⟩ | ⟨kb,_⟩
          · exact src (hpos.trans ((congrArg loc color).trans start.symm))
          · simp_all
        simpa [loc',different] using hpos
      · exact Or.inr bishop

private def partner (i : Fin 8) : Fin 8 := if i.val % 2 = 0 then i+1 else i-1
private def horiz (k : Square) : Square := (partner k.1,k.2)
private def vert (k : Square) : Square := (k.1,partner k.2)
private def Free (e t : Square) : Prop := t ≠ e ∧ ¬ KingStep e t
private instance (e t : Square) : Decidable (Free e t) := by
  unfold Free KingStep; infer_instance

private theorem geometry (k e : Square) (diff : k ≠ e) (far : ¬ KingStep e k) :
    ∃ t, KingStep k t ∧ shade t ≠ shade k ∧ Free e t := by
  have H : ∀ k : Square, KingStep k (horiz k) ∧ shade (horiz k) ≠ shade k := by decide
  have V : ∀ k : Square, KingStep k (vert k) ∧ shade (vert k) ≠ shade k := by decide
  have G : ∀ k e : Square, k ≠ e → ¬ KingStep e k → Free e (horiz k) ∨ Free e (vert k) := by
    unfold KingStep
    decide
  rcases G k e diff far with h | v
  · exact ⟨_,(H k).1,(H k).2,h⟩
  · exact ⟨_,(V k).1,(V k).2,v⟩

private theorem others (c : Color) : c.other.other = c := by cases c <;> rfl
private theorem distinct (c : Color) : c ≠ c.other := by cases c <;> decide

private theorem king_separation {p : Position} {k e : Square} (safe : LastSafe p)
    (wk : p.board k = some ⟨p.turn,.king⟩) (bk : p.board e = some ⟨p.turn.other,.king⟩) :
    k ≠ e ∧ ¬ KingStep e k := by
  constructor
  · rintro rfl
    exact distinct _ (congrArg Piece.color (Option.some.inj (wk.symm.trans bk)))
  · intro step
    exact safe ⟨e,bk,k,⟨p.turn,.king⟩,wk,(others _).symm,step_flip _ _ step⟩

private theorem old_or_moved {b : Board} {m : Move} {pc q : Piece} {s : Square}
    (h : upd b m pc s = some q) :
    (s = m.dst ∧ pc = q) ∨ (s ≠ m.dst ∧ s ≠ m.src ∧ b s = some q) := by
  by_cases dst : s = m.dst
  · exact Or.inl ⟨dst,by simpa [upd,dst] using h⟩
  · by_cases src : s = m.src
    · rw [upd,Function.update_of_ne dst,src,Function.update_self] at h
      contradiction
    · exact Or.inr ⟨dst,src,by simpa [upd,Function.update_of_ne dst,Function.update_of_ne src] using h⟩

theorem king_board {p : Position} {k t : Square} (hs : p.board k = some ⟨p.turn,.king⟩)
    (step : KingStep k t) :
    (play p ⟨k,t,none⟩).board = upd p.board ⟨k,t,none⟩ ⟨p.turn,.king⟩ := by
  apply plain hs (by simp) rfl
  · rintro ⟨_,h,j⟩
    exact (short_distance k t step (congrArg Prod.fst h)).1 (congrArg Prod.fst j)
  · rintro ⟨_,h,j⟩
    exact (short_distance k t step (congrArg Prod.fst h)).2 (congrArg Prod.fst j)

theorem check_has_escape {p : Position} {band : Nat} (hc : Class band p.board)
    (safe : LastSafe p) (chk : InCheck p.board p.turn) : ∃ m, Legal p m := by
  obtain ⟨loc,pieces⟩ := hc
  obtain ⟨k,hk,a,att,ha,opp,hit⟩ := chk
  have locate {s : Square} {c : Color} (king : p.board s = some ⟨c,.king⟩) : s = loc c := by
    rcases pieces _ _ king with ⟨_,pos⟩ | ⟨bad,_⟩
    · exact pos
    · cases bad
  have tint : shade k = band := by
    rcases pieces _ _ ha with ⟨kind,_⟩ | ⟨kind,square⟩
    · have eq : att = ⟨p.turn.other,.king⟩ := by cases att; simp_all
      subst att
      exact False.elim ((king_separation safe hk ha).2 hit)
    · have bishop : BishopLine a k ∧ Clear p.board a k := by simpa [Reaches,kind] using hit
      exact (diagonal_shade _ _ bishop.1).symm.trans square
  obtain ⟨t,step,opposite,avoid⟩ : ∃ t, KingStep k t ∧ shade t ≠ shade k ∧
      ∀ e, p.board e = some ⟨p.turn.other,.king⟩ → Free e t := by
    by_cases has : ∃ e, p.board e = some ⟨p.turn.other,.king⟩
    · obtain ⟨e,he⟩ := has
      obtain ⟨t,step,tint',free⟩ := geometry k e (king_separation safe hk he).1 (king_separation safe hk he).2
      exact ⟨t,step,tint',fun s hs => (show s = e from (locate hs).trans (locate he).symm) ▸ free⟩
    · obtain ⟨t,step,tint'⟩ := orthogonal k
      exact ⟨t,step,tint',fun e h => False.elim (has ⟨e,h⟩)⟩
  have clearTarget (q : Piece) (hq : p.board t = some q) : q.color ≠ p.turn := by
    intro col
    rcases pieces _ _ hq with ⟨_,atq⟩ | ⟨_,tint'⟩
    · exact step.1 ((locate hk).trans ((congrArg loc col).symm.trans atq.symm))
    · exact opposite (tint'.trans tint.symm)
  refine ⟨⟨k,t,none⟩,⟨⟨⟨p.turn,.king⟩,hk,rfl,clearTarget,?_⟩,?_⟩⟩
  · exact ⟨rfl,Or.inl step⟩
  · rw [king_board hk step]
    rintro ⟨target,king,s,pc,hs,col,reach⟩
    have target_eq : target = t := by
      rcases old_or_moved king with ⟨eq,_⟩ | ⟨_,ne,old⟩
      · exact eq
      · exact False.elim (ne ((locate old).trans (locate hk).symm))
    subst target
    rcases old_or_moved hs with ⟨_,eq⟩ | ⟨_,_,old⟩
    · subst pc
      exact distinct _ col
    · rcases pieces _ _ old with ⟨kind,_⟩ | ⟨kind,square⟩
      · have eq : pc = ⟨p.turn.other,.king⟩ := by cases pc; simp_all
        subst pc
        exact (avoid s old).2 reach
      · simp only [Reaches,kind] at reach
        have bishop := reach
        exact opposite (((diagonal_shade _ _ bishop.1).symm.trans square).trans tint.symm)

theorem dead {band : Nat} {p : Position} (hc : Class band p.board) (safe : LastSafe p) : Dead p := by
  rintro ⟨q,path,mate⟩
  have survives : Class band q.board ∧ LastSafe q := by
    clear mate
    induction path with
    | refl => exact ⟨hc,safe⟩
    | tail _ step ih =>
      obtain ⟨m,hm,rfl⟩ := step
      exact ⟨class_next ih.1 hm,last_safe_next hm⟩
  exact mate.2 (check_has_escape survives.1 survives.2 mate.1)

theorem draw {g : Game} {band : Nat} (hc : Class band g.pos.board) (safe : LastSafe g.pos) :
    Ended g .draw := by
  have hd := dead hc safe
  exact Or.inr ⟨fun hm => hd ⟨_,.refl,hm⟩,rfl,Or.inr (Or.inl hd)⟩

#print axioms class_next
#print axioms check_has_escape
#print axioms dead
#print axioms draw

end ChessBishopDraw
