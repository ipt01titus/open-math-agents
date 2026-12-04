import ChessHistorySearch

/-! Kings and the pawn vulnerable to en passant along legal play from the standard board. -/
namespace ChessKingsPersist
open OMA.S_wp_first_move_advantage_in_chess ChessCaptureHistory ChessReachableHistory

/-- The extra square erased by an en-passant capture holds the last mover's pawn. -/
def EpSound (p : Position) : Prop :=
  ∀ s d : Square, p.enPassant = some d → PawnDiagonal p.turn s d →
    p.board (d.1,s.2) = some ⟨p.turn.other,.pawn⟩

private theorem as_pawn {p : Position} {m : Move} (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) : PawnMove p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [pawn] at hs
  cases hs
  simpa using how

private theorem file_eq {s t : Square} (h : fileOf s = fileOf t) : s.1 = t.1 :=
  Fin.ext (by unfold fileOf at h; exact_mod_cast h)

private theorem ep_geometry {p : Position} {m : Move} (pawn : PawnMove p m)
    (rank : m.src.2 = pawnRank p.turn) (dist : rankDist m.src m.dst = 2) :
    m.dst.1 = m.src.1 ∧ m.promotion = none ∧
      ∀ s : Square, PawnDiagonal p.turn.other s (m.src.1,passedRank p.turn) →
        s.2 = m.dst.2 := by
  have two : fileOf m.dst = fileOf m.src ∧ rankOf m.dst = rankOf m.src + 2 * forward p.turn := by
    rcases pawn.1 with h | h | h
    · have step := h.2.1
      cases ht : p.turn <;> simp [ht,forward,rankDist,step] at dist
    · exact ⟨h.1,h.2.2.1⟩
    · have step := h.1.2
      cases ht : p.turn <;> simp [ht,forward,rankDist,step] at dist
  have step := two.2
  have src : m.src.2.val = (pawnRank p.turn).val := congrArg Fin.val rank
  have near : m.dst.2 ≠ lastRank p.turn := by
    intro eq
    have tar := congrArg Fin.val eq
    cases t : p.turn <;> simp [t,pawnRank,lastRank,rankOf,forward] at * <;> omega
  refine ⟨file_eq two.1,by simpa [near] using pawn.2,?_⟩
  intro s diag
  have relation := diag.2
  apply Fin.ext
  cases t : p.turn <;> simp [t,pawnRank,passedRank,rankOf,forward,Color.other] at * <;> omega

theorem ep_next {p : Position} {m : Move} (hm : Legal p m) : EpSound (play p m) := by
  intro s d ep diag
  change (if _ then some (m.src.1,passedRank p.turn) else none) = some d at ep
  split at ep
  · rename_i h
    obtain ⟨pawn,start,dist⟩ := h
    cases ep
    obtain ⟨file,prom,ranks⟩ := ep_geometry (as_pawn hm pawn) start dist
    have sq : (m.src.1,s.2) = m.dst := Prod.ext file.symm (ranks s diag)
    change (play p m).board (m.src.1,s.2) = some ⟨p.turn.other.other,.pawn⟩
    rw [sq]
    have other : p.turn.other.other = p.turn := by cases p.turn <;> rfl
    simp [play,pawn,prom,file,other]
  · contradiction

private theorem cannot_take_king {p : Position} {m : Move} (hm : Legal p m)
    (safe : ChessBareKing.LastSafe p) (c : Color) : p.board m.dst ≠ some ⟨c,.king⟩ := by
  intro h
  obtain ⟨pc, hs, turn, dst, how⟩ := hm.1
  have diff := dst _ h
  change c ≠ p.turn at diff
  have co : c = p.turn.other := by cases c <;> cases t : p.turn <;> simp_all [Color.other]
  subst c
  have other : p.turn.other.other = p.turn := by cases p.turn <;> rfl
  apply safe
  refine ⟨m.dst,h,m.src,pc,hs,turn.trans other.symm,?_⟩
  split at how
  · rename_i pawn
    change PawnMove p m at how
    rcases how.1 with straight | double | diagonal
    · simp [straight.2.2] at h
    · simp [double.2.2.2.1] at h
    · simpa [Reaches,pawn,turn] using diagonal.1
  · rcases how.2 with normal | ⟨_,short | long⟩
    · exact normal
    · rw [short.2.1,short.2.2.2.2.2.2.1] at h
      contradiction
    · rw [long.2.1,long.2.2.2.2.2.2.1] at h
      contradiction

theorem castle_short {p : Position} {m : Move} (hm : Legal p m)
    (king : p.board m.src = some ⟨p.turn,.king⟩) (src : m.src = (4,homeRank p.turn))
    (dst : m.dst = (6,homeRank p.turn)) : CastleShort p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [king] at hs
  cases hs
  simp only [reduceCtorEq,if_false,Reaches,true_and] at how
  rcases how.2 with step | (short | long)
  · have := step.2.1
    norm_num [src,dst,fileDist,fileOf] at this
  · exact short
  · have := long.2.1
    simp [dst] at this

theorem castle_long {p : Position} {m : Move} (hm : Legal p m)
    (king : p.board m.src = some ⟨p.turn,.king⟩) (src : m.src = (4,homeRank p.turn))
    (dst : m.dst = (2,homeRank p.turn)) : CastleLong p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [king] at hs
  cases hs
  simp only [reduceCtorEq,if_false,Reaches,true_and] at how
  rcases how.2 with step | (short | long)
  · have := step.2.1
    norm_num [src,dst,fileDist,fileOf] at this
  · have := short.2.1
    simp [dst] at this
  · exact long

theorem king_next {p : Position} {m : Move} (hm : Legal p m)
    (safe : ChessBareKing.LastSafe p) (ep : EpSound p) (c : Color)
    (king : ∃ k, p.board k = some ⟨c,.king⟩) :
    ∃ k, (play p m).board k = some ⟨c,.king⟩ := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨k,hk⟩ := king
  have base : ∃ t, b₁ t = some ⟨c,.king⟩ := by
    by_cases atSrc : k = m.src
    · subst k
      obtain ⟨pc, hs, _, _, how⟩ := hm.1
      rw [hk] at hs
      cases hs
      simp only [reduceCtorEq,if_false] at how
      exact ⟨m.dst,by simp [b₁,moved,hk,how.1]⟩
    · have atDst : k ≠ m.dst := fun e => cannot_take_king hm safe c (e ▸ hk)
      exact ⟨k,by simp [b₁,Function.update_of_ne atSrc,Function.update_of_ne atDst,hk]⟩
  obtain ⟨t,ht⟩ := base
  have mid : b₂ t = some ⟨c,.king⟩ := by
    dsimp only [b₂]
    split
    · rename_i h
      obtain ⟨pawn,file,empty⟩ := h
      have move := (as_pawn hm pawn).1
      have geom : PawnDiagonal p.turn m.src m.dst ∧ p.enPassant = some m.dst := by
        rcases move with straight | double | ⟨diag,capture | target⟩
        · exact (file (file_eq straight.1).symm).elim
        · exact (file (file_eq double.1).symm).elim
        · obtain ⟨_,h,_⟩ := capture
          simp [empty] at h
        · exact ⟨diag,target⟩
      have victim := ep m.src m.dst geom.2 geom.1
      have ds : (m.dst.1,m.src.2) ≠ m.src := fun eq => file (congrArg Prod.fst eq).symm
      have dd : (m.dst.1,m.src.2) ≠ m.dst := by
        intro eq
        have rank := congrArg (fun x : Square => (x.2.val : ℤ)) eq
        have step := geom.1.2
        cases col : p.turn <;> simp [col,forward,rankOf] at * <;> omega
      have v : b₁ (m.dst.1,m.src.2) = some ⟨p.turn.other,.pawn⟩ := by
        simp [b₁,Function.update_of_ne dd,Function.update_of_ne ds,victim]
      have ne : t ≠ (m.dst.1,m.src.2) := by intro eq; subst t; simp [v] at ht
      rwa [Function.update_of_ne ne]
    · exact ht
  refine ⟨t,?_⟩
  change (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) t = _
  split
  · rename_i h
    obtain ⟨king,src,dst⟩ := h
    have castle := castle_short hm king src dst
    have noep : b₂ = b₁ := by simp [b₂,king]
    have rook : b₂ (7,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
      simpa [noep,b₁,src,dst,Function.update_apply] using castle.2.2.2.2.1
    have empty : b₂ (5,homeRank p.turn) = none := by
      simpa [noep,b₁,src,dst,Function.update_apply] using castle.2.2.2.2.2.1
    have a : t ≠ (7,homeRank p.turn) := by intro eq; subst t; simp [rook] at mid
    have b : t ≠ (5,homeRank p.turn) := by intro eq; subst t; simp [empty] at mid
    rwa [Function.update_of_ne b,Function.update_of_ne a]
  · split
    · rename_i h
      obtain ⟨king,src,dst⟩ := h
      have castle := castle_long hm king src dst
      have noep : b₂ = b₁ := by simp [b₂,king]
      have rook : b₂ (0,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
        simpa [noep,b₁,src,dst,Function.update_apply] using castle.2.2.2.2.1
      have empty : b₂ (3,homeRank p.turn) = none := by
        simpa [noep,b₁,src,dst,Function.update_apply] using castle.2.2.2.2.2.2.2.1
      have a : t ≠ (0,homeRank p.turn) := by intro eq; subst t; simp [rook] at mid
      have b : t ≠ (3,homeRank p.turn) := by intro eq; subst t; simp [empty] at mid
      rwa [Function.update_of_ne b,Function.update_of_ne a]
    · exact mid

structure Valid (p : Position) : Prop where
  lastSafe : ChessBareKing.LastSafe p
  ep : EpSound p
  kings : ∀ c : Color, ∃ k, p.board k = some ⟨c,.king⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem initial_valid : Valid initial.pos := by
  constructor
  · change ¬ InCheck initial.pos.board .black
    decide
  · intro s d h
    cases h
  · intro c
    cases c with
    | white => exact ⟨(4,0),rfl⟩
    | black => exact ⟨(4,7),rfl⟩

theorem next_valid {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) :
    Valid (play p m) :=
  ⟨ChessBareKing.last_safe_next hm,ep_next hm,fun c => king_next hm v.lastSafe v.ep c (v.kings c)⟩

theorem valid_of_reach {p : Position} (path : Reach initial.pos p) : Valid p := by
  induction path with
  | refl => exact initial_valid
  | tail _ step ih =>
    obtain ⟨m,hm,rfl⟩ := step
    exact next_valid ih hm

theorem material_ge_two {p : Position} (v : Valid p) : 2 ≤ material p.board := by
  obtain ⟨w,hw⟩ := v.kings .white
  obtain ⟨b,hb⟩ := v.kings .black
  have ne : w ≠ b := by intro eq; subst w; simp [hb] at hw
  have sub : ({w,b} : Finset Square) ⊆ Finset.univ := Finset.subset_univ _
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s => occupied (p.board s)) sub
    (by intro s _ _; exact occ_nonnegative _)
  simpa [material,ne,hw,hb,occupied] using bound

/-- A third piece is necessary for play to continue. -/
theorem dead_of_material_le_two {p : Position} (v : Valid p) (few : material p.board ≤ 2) :
    Dead p := by
  obtain ⟨w,hw⟩ := v.kings .white
  obtain ⟨b,hb⟩ := v.kings .black
  have wb : w ≠ b := by intro eq; subst w; simp [hb] at hw
  have bare (c : Color) : ChessBareKing.Bare c p.board := by
    intro s pc eq _
    by_contra nonking
    have sw : s ≠ w := by intro e; subst s; rw [hw] at eq; cases eq; exact nonking rfl
    have sb : s ≠ b := by intro e; subst s; rw [hb] at eq; cases eq; exact nonking rfl
    have sub : ({s,w,b} : Finset Square) ⊆ Finset.univ := Finset.subset_univ _
    have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => occupied (p.board t)) sub
      (by intro t _ _; exact occ_nonnegative _)
    change _ ≤ material p.board at bound
    simp [sw,sb,wb,eq,hw,hb,occupied] at bound
    omega
  exact ChessBareKing.both_bare_dead (bare .white) (bare .black) v.lastSafe

#print axioms dead_of_material_le_two
#print axioms valid_of_reach
#print axioms material_ge_two
end ChessKingsPersist
