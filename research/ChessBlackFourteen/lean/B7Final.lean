import B7Snapshots

namespace ChessB7Counterexample
open ChessB7Rules ChessB7Decisions
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev b8 : Square := (1,7)
abbrev c8 : Square := (2,7)
abbrev d8 : Square := (3,7)
abbrev e8 : Square := (4,7)
abbrev d7 : Square := (3,6)
abbrev a4 : Square := (0,3)

theorem fin8_cases (f : Fin 8) :
    f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 := by
  have H := f.isLt
  have h : f.val=0 ∨ f.val=1 ∨ f.val=2 ∨ f.val=3 ∨ f.val=4 ∨
      f.val=5 ∨ f.val=6 ∨ f.val=7 := by omega
  rcases h with h|h|h|h|h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))))

theorem allSquare {P : Square → Prop}
    (h0 : ∀ r : Fin 8, P (0,r)) (h1 : ∀ r : Fin 8, P (1,r))
    (h2 : ∀ r : Fin 8, P (2,r)) (h3 : ∀ r : Fin 8, P (3,r))
    (h4 : ∀ r : Fin 8, P (4,r)) (h5 : ∀ r : Fin 8, P (5,r))
    (h6 : ∀ r : Fin 8, P (6,r)) (h7 : ∀ r : Fin 8, P (7,r)) :
    ∀ a, P a := by
  rintro ⟨f,r⟩
  rcases fin8_cases f with h|h|h|h|h|h|h|h <;> subst f
  · exact h0 r
  · exact h1 r
  · exact h2 r
  · exact h3 r
  · exact h4 r
  · exact h5 r
  · exact h6 r
  · exact h7 r

theorem noPawnBack : ∀ f : Fin 8, p39.board (f,7) ≠ some ⟨.black,.pawn⟩ := by decide

theorem no_promotion_relevant {m : Move} (h : PseudoLegal p39 m)
    (hr : m.src = e8 ∨ m.dst.2 = 7) : m.promotion = none := by
  obtain ⟨pc,hs,hc,_,hp⟩ := h
  by_cases hk : pc.kind = .pawn
  · simp only [hk,if_true] at hp
    rcases hr with hr|hr
    · have hnot : pc.kind = .king := by
        rw [hr] at hs
        have h0 : p39.board e8 = some ⟨.black,.king⟩ := by decide
        rw [h0] at hs
        cases hs; rfl
      rw [hk] at hnot; contradiction
    · have hlast : m.dst.2 ≠ lastRank p39.turn := by
        rw [hr]; decide
      simpa [hlast] using hp.2
  · simp only [hk,if_false] at hp
    exact hp.1

theorem fixed_square {m : Move} (_h : PseudoLegal p39 m) (hne : m.src ≠ e8)
    {t : Square} (ht : t.2 = 7) (hs : t ≠ m.src) (hd : t ≠ m.dst) :
    (play p39 m).board t = p39.board t := by
  have hshort : ¬ (p39.board m.src = some ⟨p39.turn,.king⟩ ∧
        m.src = (4,homeRank p39.turn) ∧ m.dst = (6,homeRank p39.turn)) := by
    intro hh; exact hne hh.2.1
  have hlong : ¬ (p39.board m.src = some ⟨p39.turn,.king⟩ ∧
        m.src = (4,homeRank p39.turn) ∧ m.dst = (2,homeRank p39.turn)) := by
    intro hh; exact hne hh.2.1
  by_cases ep : p39.board m.src = some ⟨p39.turn,.pawn⟩ ∧
        m.src.1 ≠ m.dst.1 ∧ p39.board m.dst = none
  · have hn : m.src.2 ≠ 7 := by
      intro hh
      have h0 := noPawnBack m.src.1
      have h1 : (m.src.1,7) = m.src := Prod.ext rfl hh.symm
      rw [h1] at h0
      exact h0 ep.1
    have hdiff : t ≠ (m.dst.1,m.src.2) := by
      intro hh; have he := congrArg Prod.snd hh
      exact hn (he.symm.trans ht)
    simp only [play,if_neg hshort,if_neg hlong,if_pos ep,boardUpdate,hs,hd,hdiff,if_false]
  · simp only [play,if_neg hshort,if_neg hlong,if_neg ep,boardUpdate,hs,hd,if_false]

theorem between_rank : ∀ s : Square, Between b8 s e8 → s = c8 ∨ s = d8 := by
  apply allSquare <;> decide

theorem still_check {m : Move} (h : PseudoLegal p39 m) (hne : m.src ≠ e8)
    (h1 : m.dst ≠ b8) (h2 : m.dst ≠ c8) (h3 : m.dst ≠ d8)
    (h4 : m.dst ≠ e8) : InCheck (play p39 m).board p39.turn := by
  have hcopy := h
  obtain ⟨pc,hpc,hcol,_,_⟩ := hcopy
  have hb : m.src ≠ b8 := by
    intro hs; rw [hs] at hpc
    have h0 : p39.board b8 = some ⟨.white,.rook⟩ := by decide
    rw [h0] at hpc; cases hpc; contradiction
  have hc : m.src ≠ c8 := by
    intro hs; rw [hs] at hpc; have h0 : p39.board c8 = none := by decide
    rw [h0] at hpc; contradiction
  have hd : m.src ≠ d8 := by
    intro hs; rw [hs] at hpc; have h0 : p39.board d8 = none := by decide
    rw [h0] at hpc; contradiction
  refine ⟨e8,?_,b8,⟨.white,.rook⟩,?_,rfl,?_⟩
  · rw [fixed_square h hne rfl (Ne.symm hne) (Ne.symm h4)]; decide
  · rw [fixed_square h hne rfl (Ne.symm hb) (Ne.symm h1)]; decide
  · refine ⟨by unfold RookLine; decide,?_⟩
    intro s hh
    rcases between_rank s hh with rfl|rfl
    · rw [fixed_square h hne rfl (Ne.symm hc) (Ne.symm h2)]; decide
    · rw [fixed_square h hne rfl (Ne.symm hd) (Ne.symm h3)]; decide

-- Only a king move or a move to one of the checked rank squares can
-- resolve the rook's check. Each eight-square row is checked separately.
theorem king_moves : ∀ dst : Square, PseudoLegal p39 ⟨e8,dst,none⟩ → dst=d8 := by
  apply allSquare <;> decide
theorem cannot_b8 : ∀ src : Square, ¬ PseudoLegal p39 ⟨src,b8,none⟩ := by
  apply allSquare <;> decide
theorem to_c8 : ∀ src : Square, PseudoLegal p39 ⟨src,c8,none⟩ → src=d7 := by
  apply allSquare <;> decide
theorem to_d8 : ∀ src : Square, PseudoLegal p39 ⟨src,d8,none⟩ → src=d7 ∨ src=e8 := by
  apply allSquare <;> decide
theorem cannot_e8 : ∀ src : Square, ¬ PseudoLegal p39 ⟨src,e8,none⟩ := by
  apply allSquare <;> decide

theorem king_d8_illegal : ¬ Legal p39 ⟨e8,d8,none⟩ := by
  intro h; apply h.2
  exact ⟨d8,by decide,b8,⟨.white,.rook⟩,by decide,rfl,by decide⟩

theorem queen_c8_illegal : ¬ Legal p39 ⟨d7,c8,none⟩ := by
  intro h; apply h.2
  exact ⟨e8,by decide,a4,⟨.white,.bishop⟩,by decide,rfl,by decide⟩

theorem queen_d8_illegal : ¬ Legal p39 ⟨d7,d8,none⟩ := by
  intro h; apply h.2
  exact ⟨e8,by decide,a4,⟨.white,.bishop⟩,by decide,rfl,by decide⟩

theorem final_mate : Checkmate p39 := by
  refine ⟨final_check,?_⟩
  rintro ⟨⟨src,dst,prom⟩,h⟩
  by_cases hs : src=e8
  · subst src
    have hp := no_promotion_relevant h.1 (Or.inl rfl)
    change prom=none at hp; subst prom
    have hd := king_moves dst h.1
    subst dst; exact king_d8_illegal h
  by_cases h1 : dst=b8
  · subst dst
    have hp := no_promotion_relevant h.1 (Or.inr rfl)
    change prom=none at hp; subst prom
    exact cannot_b8 src h.1
  by_cases h2 : dst=c8
  · subst dst
    have hp := no_promotion_relevant h.1 (Or.inr rfl)
    change prom=none at hp; subst prom
    have hh := to_c8 src h.1
    subst src; exact queen_c8_illegal h
  by_cases h3 : dst=d8
  · subst dst
    have hp := no_promotion_relevant h.1 (Or.inr rfl)
    change prom=none at hp; subst prom
    rcases to_d8 src h.1 with hq|hk
    · subst src; exact queen_d8_illegal h
    · exact hs hk
  by_cases h4 : dst=e8
  · subst dst
    have hp := no_promotion_relevant h.1 (Or.inr rfl)
    change prom=none at hp; subst prom
    exact cannot_e8 src h.1
  exact h.2 (still_check h.1 hs h1 h2 h3 h4)

#print axioms final_mate
end ChessB7Counterexample
