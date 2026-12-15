import JoinCheck

/-! Conditional transfer for the entire game, with no search horizon. -/
namespace ChessJoin
open OMA.S_wp_first_move_advantage_in_chess ChessCastleOrder ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def Required (r y z : Move) : Prop :=
  ∃ w ∈ skipped, ∃ x ∈ responses w, (join w x).refFirst = r ∧
      (join w x).refSecond = y ∧ (join w x).refReply = z

local instance : DecidableEq Move := fun m n => by
  cases m; cases n
  exact decidable_of_iff _ (iff_of_eq (Move.mk.injEq ..)).symm

/-- At prescribed replies check the successor. Else allow any defence. -/
def Row (r : Move) : Prop :=
  ∀ y, Legal (fifthGame r).pos y →
    ((¬ ∃ z, Required r y z) → Safe .black (sixth r y)) ∧
    ∀ z, Required r y z → Safe .black (leaf r y z)

def Core := ∀ r ∈ kept, Row r

theorem legal_required {r y z : Move} (q : Required r y z) :
    Legal (sixth r y).pos z := by
  obtain ⟨w,hw,x,hx,rfl,rfl,rfl⟩ := q
  obtain ⟨ok,_⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp links w hw) x hx)
  exact (of_decide_eq_true ok).2.2.1

theorem copy {w x : Move} (h : Core) (hw : w ∈ skipped) (hx : x ∈ responses w) :
    Legal (sixth w x).pos (join w x).reply ∧ Safe .black (leaf w x (join w x).reply) := by
  obtain ⟨metaOk,t⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp links w hw) x hx)
  obtain ⟨refOk,ly,_,legal,hist⟩ := of_decide_eq_true metaOk
  obtain ⟨a,k⟩ := leTest_sound t
  have req : Required (join w x).refFirst (join w x).refSecond (join w x).refReply :=
    ⟨w,hw,x,hx,rfl,rfl,rfl⟩
  exact ⟨legal,simple hist a k ((h _ refOk _ ly).2 _ req)⟩

theorem full_six (h : Core) (w : Move) (hw : w ∈ choices) (x : Move)
    (lx : Legal (fifthGame w).pos x) : Safe .black (sixth w x) := by
  have cover := of_decide_eq_true (List.all_eq_true.mp size_check.2.2.2.1 w hw)
  rcases cover with a|b
  · by_cases present : ∃ z, Required w x z
    · obtain ⟨z,hz⟩ := present
      exact pick rfl (legal_required hz) ((h w a x lx).2 z hz)
    · exact (h w a x lx).1 present
  · obtain ⟨l,s⟩ := copy h b ((white_six b x).mp lx)
    exact pick rfl l s

/-- Equivalence for the prescribed plan. Nothing restricts later moves. -/
theorem plan_iff : Core ↔
    (∀ w ∈ choices, ∀ x, Legal (fifthGame w).pos x → Safe .black (sixth w x)) ∧
    (∀ w ∈ kept, ∀ x, Legal (fifthGame w).pos x →
      ∀ z, Required w x z → Safe .black (leaf w x z)) ∧
    (∀ w ∈ skipped, ∀ x ∈ responses w, Safe .black (leaf w x (join w x).reply)) := by
  constructor
  · exact fun h => ⟨full_six h,fun w hw x lx => (h w hw x lx).2,
      fun _ hw _ hx => (copy h hw hx).2⟩
  · rintro ⟨a,b,_⟩ w hw x lx
    have mem := of_decide_eq_true (List.all_eq_true.mp size_check.2.2.2.2.1 w hw)
    exact ⟨fun _ => a w mem x lx,b w hw x lx⟩

theorem all_cases (h : Core) (w : Move) (hw : w ∈ choices) : Safe .black (fifthGame w) :=
  face (by intro eq; cases eq) (full_six h w hw)

theorem holds (h : Core) : Safe .black (after bishop) :=
  (after_iff (r:=bishop) (by simp [captures])).mpr
    (fun w hw => pick rfl (move_five hw) (all_cases h w hw))

theorem trade_safe (h : Core) : Safe .black trade :=
  pick rfl ((recaptures bishop).mpr (by simp [captures])) (holds h)

theorem failure_iff : ¬ Core ↔ ∃ w ∈ kept, ∃ x, Legal (fifthGame w).pos x ∧
    (((¬ ∃ z, Required w x z) ∧ WhiteWins (sixth w x)) ∨
     (∃ z, Required w x z ∧ WhiteWins (leaf w x z))) := by
  simp only [Core, Row, white_win]
  simp only [not_forall, exists_prop, not_and_or]

theorem white_needs (win : WhiteWins trade) : ∃ w ∈ kept, ¬ Row w := by
  by_contra! h
  exact white_win.mp win (trade_safe h)

#print axioms legal_required
#print axioms copy
#print axioms plan_iff
#print axioms holds
#print axioms trade_safe
#print axioms failure_iff
#print axioms white_needs
end ChessJoin
