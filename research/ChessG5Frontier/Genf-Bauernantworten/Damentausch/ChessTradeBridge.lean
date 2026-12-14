import ChessTradeRights

namespace ChessTrade
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessCheckingMate ChessFiniteFrontier ChessBoundedSearch ChessGenevaCover
set_option maxHeartbeats 60000000
set_option maxRecDepth 20000

/-- One common list of conditions for all three recaptures. -/
def Need (L : Position → Nat → Prop) (r : Row) :=
  ∀ x, Legal r.aux x →
    if special r.white x then
      ∀ y, Legal (play (play r.aux x) pawn) y →
        L (play (play (play (play r.aux x) pawn) y) (lastMove y)) 10
    else L (play (play r.aux x) kd) 12

def Round (P : Game → Nat → Prop) :=
  ∀ g n, g.pos.turn = .white →
    (∀ w, Legal g.pos w → ∃ z, Legal (g.next w).pos z ∧ P ((g.next w).next z) n) →
    P g (n+2)

def Lift (L : Position → Nat → Prop) (P : Game → Nat → Prop) :=
  ∀ g n, L g.pos n → P g n

variable {L : Position → Nat → Prop} {P : Game → Nat → Prop}

theorem row_sound (step : Round P) (lift : Lift L P)
    {r : Row} (ok : testRow r = true) (need : Need L r)
    (g : Game) (eq : strip g.pos = r.aux) : P g 14 := by
  obtain ⟨t,h⟩ := Bool.and_eq_true_iff.mp ok
  have turn : g.pos.turn = .white := by
    change (strip g.pos).turn = _
    rw [eq]; exact of_decide_eq_true t
  apply step g 12 turn
  intro x lx
  have lx' := (whiteMove turn x).mp lx
  rw [eq] at lx'
  have facts := (allLegal_spec ..).mp h x lx'
  have due := need x lx'
  have opp : (g.next x).pos.turn = .black := by
    change g.pos.turn.other = _; rw [turn]; rfl
  have later : strip (g.next x).pos = play r.aux x := by
    change strip (play g.pos x) = _; rw [strip_play,eq]
  unfold six at facts
  by_cases b : special r.white x = true
  · simp only [b,if_true,Bool.and_eq_true,decide_eq_true_eq] at facts due
    obtain ⟨⟨legal,_⟩,next⟩ := facts
    refine ⟨pawn,blackMove opp pawn (by rw [later]; exact legal),?_⟩
    let h := (g.next x).next pawn
    have hh : strip h.pos = play (play r.aux x) pawn := by
      change strip (play (g.next x).pos pawn) = _; rw [strip_play,later]
    have th : h.pos.turn = .white := by
      change (g.next x).pos.turn.other = _; rw [opp]; rfl
    apply step h 10 th
    intro y ly
    have ly' := (whiteMove th y).mp ly
    rw [hh] at ly'
    have lastLegal := of_decide_eq_true ((allLegal_spec ..).mp next y ly')
    have ty : (h.next y).pos.turn = .black := by
      change h.pos.turn.other = _; rw [th]; rfl
    have after : strip (h.next y).pos = play (play (play r.aux x) pawn) y := by
      change strip (play h.pos y) = _; rw [strip_play,hh]
    refine ⟨lastMove y,blackMove ty _ (by rw [after]; exact lastLegal),lift _ _ ?_⟩
    have src : (lastMove y).src = (4,7) := by unfold lastMove; split <;> rfl
    change L (play (h.next y).pos (lastMove y)) 10
    rw [normalKing _ _ src,after]; exact due y ly'
  · simp only [if_neg b,decide_eq_true_eq] at facts due
    refine ⟨kd,blackMove opp _ (by rw [later]; exact facts),lift _ _ ?_⟩
    change L (play (g.next x).pos kd) 12
    rw [normalKing _ kd rfl,later]; exact due

theorem allThree {rows : List Row} (step : Round P) (lift : Lift L P)
    (ok : rows.all testRow = true)
    (start : ∀ b, Legal trade.pos b → testFirst (trade.next b).pos b rows = true)
    (need : ∀ r ∈ rows, Need L r) (b : Move) (lb : Legal trade.pos b) : P (trade.next b) 16 := by
  obtain ⟨cover,firsts⟩ := Bool.and_eq_true_iff.mp (start b lb)
  apply step _ 14 rfl
  intro w lw
  obtain ⟨r,hr,matchW⟩ := List.any_eq_true.mp ((allLegal_spec ..).mp cover w lw)
  obtain rfl := of_decide_eq_true matchW
  have facts := List.all_eq_true.mp firsts _ hr
  simp only [first,Bool.and_eq_true,decide_eq_true_eq] at facts
  exact ⟨rewind b,facts.1.2,row_sound step lift (List.all_eq_true.mp ok r hr)
    (need r hr) _ (ChessSafetyGraph.posEq_sound facts.2)⟩

def Full (g : Game) (_ : Nat) := Safe .black g
def Fresh (p : Position) (_ : Nat) := Safe .black ⟨p,0,[]⟩
def Short (g : Game) (n : Nat) := Held .black n g
def Exclusion (p : Position) (n : Nat) := ¬ BoardMate .black n p

theorem fullStep : Round Full := by
  intro g _ t all
  by_cases fin : ∃ o, Ended g o
  · obtain ⟨o,h⟩ := fin
    apply Guarantees.ended h
    rcases h with ⟨_,eq⟩ | ⟨_,eq,_⟩
    · simp [eq,t,nonloss,Color.other,winOf]
    · rw [eq]; exact ChessRestart.draw_ok _
  apply Guarantees.reply (fun o h => fin ⟨o,h⟩) (by simp [t]) (fun _ => ChessRestart.draw_ok _)
  intro w lw
  obtain ⟨z,lz,hz⟩ := all w lw
  exact ChessPawnRepairs.pick (by change g.pos.turn.other = _; rw [t]; rfl) lz hz

theorem fullLift : Lift Fresh Full := by
  intro g _ h
  apply ChessClockDefense.safe_of_not_attack
  intro a
  exact (ChessClockRoot.fresh .black g.pos 0).mp h (a.mono 0 (Nat.zero_le _))

theorem shortStep : Round Short := by
  intro g n t all
  refine ⟨fun _ => by simp [t],fun _ => ?_⟩
  rw [if_neg (by simp [t])]
  intro w lw
  obtain ⟨z,lz,hz⟩ := all w lw
  refine ⟨fun mat => (mat.2 ⟨_,lz⟩).elim,fun _ => ?_⟩
  have opp : (g.next w).pos.turn = .black := by change g.pos.turn.other = _; rw [t]; rfl
  rw [if_pos opp]
  exact .inr ⟨z,lz,hz⟩

theorem shortLift : Lift Exclusion Short := by
  intro g n no
  exact ChessClockBounded.holds (fun h => no (boardNecessary h))

#print axioms allThree
#print axioms fullLift
#print axioms shortLift
end ChessTrade
