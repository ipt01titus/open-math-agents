import EarlyPlan

/-! Legal transfers from the original c8 rook phase after quiet a5 or b5.
The first invader's square is deliberately outside the retained core.
The transfer and ...g6 never require knowing that invader's kind.
The external recursive solver proves the charged continuations. -/
namespace ChessQuietSeventeen
open ChessB7Rules ChessB7Decisions
open ChessB7Retreat (upper e8)
open ChessEarlySeventeen (black relocate base)
set_option maxHeartbeats 32000000
set_option maxRecDepth 10000

abbrev Step := Fin 4
def forgotten (r : Step) : Square := if r.val < 2 then (0,4) else (1,4)
def core (r : Step) (s : Square) : Prop := upper s ∧ s ≠ forgotten r
instance (r : Step) (s : Square) : Decidable (core r s) := by unfold core; infer_instance

def full : Board :=
  relocate (relocate base (6,7) (5,5) .knight) (3,7) (3,6) .queen

def c8Phase : Board := relocate full (0,7) (2,7) .rook
def b8Phase : Board := relocate c8Phase (2,7) (1,7) .rook
def pre (r : Step) : Board :=
  match r.val with
  | 0 | 2 => c8Phase
  | 1 => full
  | _ => b8Phase
def src (r : Step) : Square := if r.val % 2 = 0 then (2,7) else (6,6)
def dst (r : Step) : Square :=
  match r.val with
  | 0 => (0,7) | 2 => (1,7) | _ => (6,5)
def moving (r : Step) : Piece := ⟨.black,if r.val % 2 = 0 then .rook else .pawn⟩
def post (r : Step) : Board :=
  boardUpdate (boardUpdate (pre r) (src r) none) (dst r) (some (moving r))
def response (r : Step) : Move := ⟨src r,dst r,none⟩
def coreMatches (r : Step) (b c : Board) := ∀ s, core r s → b s = c s
def exterior (r : Step) (b : Board) := ∀ s pc, ¬ core r s → b s = some pc → pc.color = .white
def emptyExterior (r : Step) (b : Board) := ∀ s, ¬ core r s → b s = none

theorem post_empty (r : Step) : emptyExterior r (post r) := by
  exact (by decide : ∀ (r : Step) (s : Square), ¬ core r s → post r s = none) r
theorem src_core : ∀ r : Step, core r (src r) := by decide
theorem dst_core : ∀ r : Step, core r (dst r) := by decide
theorem pre_src : ∀ r : Step, pre r (src r) = some (moving r) := by decide
theorem pre_dst : ∀ r : Step, pre r (dst r) = none := by decide
theorem pre_path : ∀ (r : Step) (s : Square), Between (src r) s (dst r) →
    core r s ∧ pre r s = none := by decide
theorem post_king : ∀ (r : Step) (s : Square), post r s = black .king → s = e8 := by decide
theorem post_outer (k : Kind) : ∀ (r : Step) (s : Square), ¬ core r s →
    ¬ Reaches (post r) ⟨.white,k⟩ s e8 := by cases k <;> decide
theorem post_inner (k : Kind) : ∀ (r : Step) (s : Square), core r s →
    post r s = some ⟨.white,k⟩ → ¬ Reaches (post r) ⟨.white,k⟩ s e8 := by cases k <;> decide

theorem reaches_project {r : Step} {b c : Board} (hm : coreMatches r b c)
    (he : emptyExterior r c) {p : Piece} {s t : Square}
    (hr : Reaches b p s t) : Reaches c p s t := by
  have clearProject (h : Clear b s t) : Clear c s t := by
    intro x hx
    by_cases hc : core r x
    · rw [←hm x hc]; exact h x hx
    · exact he x hc
  cases p with
  | mk col kind =>
    cases kind <;> simp only [Reaches] at hr ⊢
    all_goals first | exact hr | exact ⟨hr.1,clearProject hr.2⟩

theorem king_safe (r : Step) (b : Board) (hm : coreMatches r b (post r))
    (hw : exterior r b) : ¬ InCheck b .black := by
  rintro ⟨king,hk,a,pc,ha,hcol,hr⟩
  have kc : core r king := by
    by_cases h : core r king
    · exact h
    · have hbad := hw king ⟨.black,.king⟩ h hk
      contradiction
  have he := post_king r king ((hm king kc).symm.trans hk)
  subst king
  cases pc with
  | mk col kind =>
    have hwhite : col = .white := hcol
    subst col
    have hh := reaches_project hm (post_empty r) hr
    by_cases hc : core r a
    · exact post_inner kind r a hc ((hm a hc).symm.trans ha) hh
    · exact post_outer kind r a hc hh

theorem not_king : ∀ r : Step, (moving r).kind ≠ .king := by decide
theorem pawn_forward : ∀ r : Step, (moving r).kind = .pawn →
    fileOf (dst r) = fileOf (src r) ∧
    rankOf (dst r) = rankOf (src r) + forward .black ∧
    (dst r).2 ≠ lastRank .black := by decide
theorem rook_line : ∀ r : Step, (moving r).kind ≠ .pawn →
    (moving r).kind = .rook ∧ RookLine (src r) (dst r) := by decide

/-- All four moves are legal for every compatible exterior board. -/
theorem legal_transfer (g : Position) (r : Step) (ht : g.turn = .black)
    (hm : coreMatches r g.board (pre r)) (hw : exterior r g.board) :
    Legal g (response r) ∧ coreMatches r (play g (response r)).board (post r) ∧
    exterior r (play g (response r)).board := by
  have hs := (hm (src r) (src_core r)).trans (pre_src r)
  have hd := (hm (dst r) (dst_core r)).trans (pre_dst r)
  have hnk : moving r ≠ ⟨.black,.king⟩ := fun h =>
    not_king r (congrArg Piece.kind h)
  have noep : ¬ (moving r = ⟨.black,.pawn⟩ ∧ (src r).1 ≠ (dst r).1 ∧
      g.board (dst r) = none) := by
    intro h
    exact h.2.1 (by
      have hh := (pawn_forward r (congrArg Piece.kind h.1)).1
      unfold fileOf at hh
      apply Fin.eq_of_val_eq
      omega)
  have hb : (play g (response r)).board =
      boardUpdate (boardUpdate g.board (src r) none) (dst r) (some (moving r)) := by
    simp [play,response,hs,ht,noep,hnk]
  have hnext : coreMatches r (play g (response r)).board (post r) := by
    intro s hc
    rw [hb]
    simp [post,boardUpdate,hm s hc]
  have hw' : exterior r (play g (response r)).board := by
    intro s pc hc hp
    have hn : s ≠ src r := fun e => hc (e ▸ src_core r)
    have hd' : s ≠ dst r := fun e => hc (e ▸ dst_core r)
    rw [hb] at hp
    exact hw s pc hc (by simpa [boardUpdate,hn,hd'] using hp)
  refine ⟨⟨?_,?_⟩,hnext,hw'⟩
  · refine ⟨moving r,hs,?_,?_,?_⟩
    · rw [ht];rfl
    · intro pc h
      change g.board (dst r) = some pc at h
      rw [hd] at h; contradiction
    · split
      · next hp =>
        obtain ⟨hfile,hrank,hlast⟩ := pawn_forward r hp
        unfold PawnMove
        refine ⟨Or.inl ⟨hfile,?_,hd⟩,?_⟩
        · rw [ht]; exact hrank
        · rw [ht]
          simp [response,hlast]
      · next hp =>
        obtain ⟨hkind,hline⟩ := rook_line r hp
        refine ⟨rfl,Or.inl ?_⟩
        change Reaches g.board (moving r) (src r) (dst r)
        simp only [Reaches,hkind]
        refine ⟨hline,?_⟩
        intro s hs
        obtain ⟨hc,he⟩ := pre_path r s hs
        exact (hm s hc).trans he
  · rw [ht]
    exact king_safe r _ hnext hw'

#print axioms legal_transfer
end ChessQuietSeventeen
