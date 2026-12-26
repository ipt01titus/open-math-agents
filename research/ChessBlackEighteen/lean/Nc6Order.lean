import EarlyPlan

/-! Legal development in either order after the early Nxc6 bxc6
    capture. The exterior White position is arbitrary and can change
    between these Black moves by any legal move with lower destination. -/
namespace ChessNc6Order
open ChessB7Rules ChessB7Decisions
open ChessB7Retreat (upper exteriorWhite e8)
open ChessB7Sixteen (upperMatches emptyLower)
open ChessEarlySeventeen (relocate goodBoard white_lower_preserves)
set_option maxHeartbeats 32000000
set_option maxRecDepth 10000

abbrev Step := Fin 4
def base : Board :=
  boardUpdate (boardUpdate (relocate ChessEarlySeventeen.base (4,5) (2,7) .bishop) (1,6) none)
    (2,5) (some ⟨.black,.pawn⟩)
def nbase : Board := relocate base (6,7) (5,5) .knight
def bbase : Board := relocate base (2,7) (4,5) .bishop
def final : Board := relocate nbase (2,7) (4,5) .bishop
def pre (r : Step) : Board :=
  match r.val with
  | 0 | 2 => base | 1 => nbase | _ => bbase
def src (r : Step) : Square := if r.val = 0 ∨ r.val = 3 then (6,7) else (2,7)
def dst (r : Step) : Square := if r.val = 0 ∨ r.val = 3 then (5,5) else (4,5)
def moving (r : Step) : Piece := ⟨.black,if r.val = 0 ∨ r.val = 3 then .knight else .bishop⟩
def post (r : Step) : Board := boardUpdate (boardUpdate (pre r) (src r) none) (dst r) (some (moving r))
def response (r : Step) : Move := ⟨src r,dst r,none⟩

theorem src_upper : ∀ r : Step, upper (src r) := by decide
theorem dst_upper : ∀ r : Step, upper (dst r) := by decide
theorem pre_src : ∀ r : Step, pre r (src r) = some (moving r) := by decide
theorem pre_dst : ∀ r : Step, pre r (dst r) = none := by decide
theorem path_clear : ∀ (r : Step) (s : Square), Between (src r) s (dst r) →
    upper s ∧ pre r s = none := by decide
theorem pre_reaches : ∀ r : Step, Reaches (pre r) (moving r) (src r) (dst r) := by decide
theorem notKing : ∀ r : Step, moving r ≠ ⟨.black,.king⟩ := by decide
theorem notPawn : ∀ r : Step, moving r ≠ ⟨.black,.pawn⟩ := by decide
theorem moving_kind : ∀ r : Step, (moving r).kind ≠ .pawn := by decide
theorem post_empty (r : Step) : emptyLower (post r) :=
  (by decide : ∀ (r : Step) (s : Square), ¬ upper s → post r s = none) r
theorem post_king : ∀ (r : Step) (s : Square), post r s = some ⟨.black,.king⟩ → s = e8 := by decide
theorem outside_no_check (k : Kind) : ∀ (r : Step) (s : Square),
    ¬ upper s → ¬ Reaches (post r) ⟨.white,k⟩ s e8 := by
  cases k <;> decide
theorem post_black : ∀ (r : Step) (s : Square) (p : Piece), post r s = some p → p.color = .black := by decide
theorem inside_no_check (k : Kind) : ∀ (r : Step) (s : Square),
    upper s → post r s = some ⟨.white,k⟩ →
      ¬ Reaches (post r) ⟨.white,k⟩ s e8 := by
  cases k <;> decide

theorem legal_response (g : Position) (r : Step) (ht : g.turn = .black)
    (h : goodBoard g.board (pre r)) :
    Legal g (response r) ∧ goodBoard (play g (response r)).board (post r) := by
  have hs := (h.1 (src r) (src_upper r)).trans (pre_src r)
  have hd := (h.1 (dst r) (dst_upper r)).trans (pre_dst r)
  have hc : Clear g.board (src r) (dst r) := by
    intro s hh
    obtain ⟨hu,he⟩ := path_clear r s hh
    exact (h.1 s hu).trans he
  have rr := pre_reaches r
  have reaches : Reaches g.board (moving r) (src r) (dst r) := by
    cases hk : (moving r).kind <;> simp only [Reaches,hk] at rr ⊢
    all_goals first | exact rr | exact ⟨rr.1,hc⟩
  have hb : (play g (response r)).board =
      boardUpdate (boardUpdate g.board (src r) none) (dst r) (some (moving r)) := by
    simp [play,response,hs,ht,notPawn r,notKing r]
  have hnext : upperMatches (play g (response r)).board (post r) := by
    intro s hu
    rw [hb]
    simp [post,boardUpdate,h.1 s hu]
  have hw : exteriorWhite (play g (response r)).board := by
    intro s p hu hp
    have ns : s ≠ src r := fun e => hu (e ▸ src_upper r)
    have nd : s ≠ dst r := fun e => hu (e ▸ dst_upper r)
    rw [hb] at hp
    simp [boardUpdate,ns,nd] at hp
    exact h.2 s p hu hp
  refine ⟨⟨?_,?_⟩,hnext,hw⟩
  · refine ⟨moving r,hs,?_,?_,?_⟩
    · exact ht.symm
    · intro p hp
      change g.board (dst r) = some p at hp
      rw [hd] at hp
      contradiction
    · simp [moving_kind r,response]
      exact Or.inl reaches
  · rw [ht]
    exact ChessB7King.projected_safe _ (post r) e8 hnext (post_empty r) hw
      (post_king r) (fun k s => outside_no_check k r s) (fun k s => inside_no_check k r s)

theorem first_shell : ∀ (s : Square), post 0 s = pre 1 s ∧ post 2 s = pre 3 s := by decide

/-- Both legal development orders lead to the identical upper shell.
    A White move to its own half between the two cannot change it. -/
theorem same_final : ∀ (s : Square), post 1 s = final s ∧ post 3 s = final s := by decide

theorem white_wait (g : Position) (r : Step) (m : Move) (ht : g.turn = .white)
    (h : goodBoard g.board (post r)) (hl : Legal g m) (hd : ¬ upper m.dst) :
    goodBoard (play g m).board (post r) :=
  white_lower_preserves g (post r) m ht h (post_black r) hl.1 hd

#print axioms legal_response
#print axioms same_final
#print axioms white_wait
end ChessNc6Order
