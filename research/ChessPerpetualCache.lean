import ChessE5Line
import ChessCachedSearch

/-! Enter the four certified phases directly into the full initial-position search. -/
namespace ChessPerpetualCache
open OMA.S_wp_first_move_advantage_in_chess ChessE5Line ChessFourPlyPerpetual ChessBoundedSearch
open ChessBishopRetro

private theorem phase19 {g : Game} (p : g.pos = p19) : ForcesDraw .white g := by
  apply opponent_predecessor (p ▸ (by decide : p19.turn ≠ .white))
    (fun mate => mate.2 ⟨_,p ▸ legal20⟩)
  intro m hm
  obtain rfl := only20 m (p ▸ hm)
  apply (draw_eight_any_history ?_).sound
  change play g.pos m20 = p16
  rw [p,board20]

private theorem phase18 {g : Game} (p : g.pos = p18) : ForcesDraw .white g := by
  apply own_predecessor (p ▸ (by decide : p18.turn = .white)) (p ▸ legal19)
  apply phase19
  change play g.pos m19 = p19
  rw [p,board19]

private theorem phase17 {g : Game} (p : g.pos = p17) : ForcesDraw .white g := by
  apply opponent_predecessor (p ▸ (by decide : p17.turn ≠ .white))
    (fun mate => mate.2 ⟨_,p ▸ legal18⟩)
  intro m hm
  obtain rfl := only18 m (p ▸ hm)
  apply phase18
  change play g.pos m18 = p18
  rw [p,board18]

def hit (c : Color) (p : Position) : Bool := decide (c = .white) &&
  ([p16,p17,p18,p19].any fun v => ChessSafetyGraph.posEq p v)

theorem exact_draw {c : Color} {g : Game} (h : hit c g.pos = true) : ForcesDraw c g := by
  obtain ⟨cw,found⟩ := Bool.and_eq_true_iff.mp h
  obtain rfl := of_decide_eq_true cw
  obtain ⟨v,mem,matchPos⟩ := List.any_eq_true.mp found
  have pos := ChessSafetyGraph.posEq_sound matchPos
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact (draw_eight_any_history pos).sound
  · exact phase17 pos
  · exact phase18 pos
  · exact phase19 pos

def cache : ChessCachedSearch.Cache where
  hit := hit
  sound c p h := by
    apply ChessDrawSearch.goal_mono (exact_draw (g := ChessHistoryDominance.fresh p) h)
    rintro o rfl
    cases c <;> simp [nonloss,winOf,Color.other]

theorem controls : hit .white p16 = true ∧ hit .white p17 = true ∧
    hit .white p18 = true ∧ hit .white p19 = true ∧
    hit .black p16 = false ∧ hit .white p15 = false ∧ hit .white initial.pos = false := by decide

theorem exact_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (ChessCachedSearch.evaluate cache .white 11801 initial &&
     ChessCachedSearch.evaluate cache .black 11800 initial) = true :=
  ChessCachedSearch.exact_root cache

#print axioms exact_draw
#print axioms controls
#print axioms exact_root
end ChessPerpetualCache
