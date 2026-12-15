import ReturnClaims
import ReturnPath

/-! A legal return retaining the pawn-opening wins of both sides. -/
namespace ChessReturnValue
open OMA.S_wp_first_move_advantage_in_chess ChessClockRows ChessClockAttack ChessCastleTrade
open ChessReturnClaims ChessRestart ChessIrreversible ChessBoundedSearch
open ChessMoveDecisions ChessSingleVisits

set_option maxHeartbeats 24000000
set_option maxRecDepth 32000

structure Screen (g : Game) : Prop where
  start : g.pos = initial.pos
  past : Past g
  live : ∀ o, ¬ Ended g o
  noClaim : ¬ CanClaimDraw g
  children : ∀ u ∈ wn, ∀ o, ¬ Ended (g.next u) o
  blackCan : ∀ u ∈ wn, CanClaimDraw (g.next u)
  whiteCan : ∀ u ∈ wn, ∀ v ∈ bn, CanClaimDraw (duet g u v)

theorem example32 : Screen ChessRepetitionRoute.target :=
  ⟨ChessRepetitionRoute.same, ChessRepetitionRoute.past, ChessRepetitionRoute.live,
   ChessRepetitionRoute.noClaim, ChessRepetitionRoute.childLive,
   fun _ a => blackClaimAfter tests a, fun _ a _ b => whiteClaimAfter tests a b⟩

private theorem drawing {g : Game} {d : Color} (turn : g.pos.turn = d)
    (someMove : ∃ m, Legal g.pos m) (claim : CanClaimDraw g) : Safe d g := by
  have ok : nonloss d .draw := by cases d <;> simp [nonloss,winOf,Color.other]
  by_cases e : ∃ o, Ended g o
  · obtain ⟨o,h⟩ := e
    refine .ended h ?_
    rcases h with ⟨mate,_⟩|⟨_,rfl,_⟩
    · exact (mate.2 someMove).elim
    · exact ok
  · exact .claim (fun o ho => e ⟨o,ho⟩) turn claim ok

private theorem choose {g : Game} {d : Color}
    (live : ∀ o, ¬ Ended g o) (t : g.pos.turn = d) :
    Guarantees d (fun o => o = winOf d) g ↔
      ∃ m, Legal g.pos m ∧ Guarantees d (fun o => o = winOf d) (g.next m) := by
  constructor
  · intro win
    cases win with
    | ended e _ => exact (live _ e).elim
    | claim _ _ _ a => cases d <;> cases a
    | move m _ _ l h => exact ⟨m,l,h⟩
    | reply _ ne _ _ => exact (ne t).elim
  · rintro ⟨m,l,h⟩
    exact .move m live t l h

private theorem defend {g : Game} {d : Color}
    (live : ∀ o, ¬ Ended g o) (t : g.pos.turn ≠ d) (no : ¬ CanClaimDraw g) :
    Guarantees d (fun o => o = winOf d) g ↔
      ∀ m, Legal g.pos m → Guarantees d (fun o => o = winOf d) (g.next m) := by
  constructor
  · intro win
    cases win with
    | ended e _ => exact (live _ e).elim
    | claim _ eq _ _ => exact (t eq).elim
    | move _ _ eq _ _ => exact (t eq).elim
    | reply _ _ _ h => exact h
  · exact fun h => .reply live t (fun cl => (no cl).elim) h

theorem reset {g : Game} {u : Move} {c : Color} (d : Color) (past : Past g)
    (l : Legal g.pos u) (src : g.pos.board u.src = some ⟨c,.pawn⟩)
    (clock : (g.next u).clock = 0) :
    Guarantees d.other (fun o => o = winOf d.other) (g.next u) ↔
      Attack d (g.next u).pos 0 := by
  rw [(forget_pawn_move past l src).guarantees]
  rw [ChessOutcomeDuality.win_iff]
  change ¬ Safe d ⟨(g.next u).pos,(g.next u).clock,[]⟩ ↔ _
  rw [clock,Safe,ChessClockRoot.fresh,not_not]

variable {g : Game}

theorem whiteLegal (s : Screen g) (m : Move) : Legal g.pos m ↔ m ∈ wp ∨ m ∈ wn := by
  rw [s.start]; exact white m

theorem afterFirst (s : Screen g) (m : Move) : (g.next m).pos = first m := by
  change play g.pos m = _
  rw [s.start]
  rfl

theorem pawn (s : Screen g) {m : Move} (hm : m ∈ wp) (d : Color) :
    Guarantees d.other (fun o => o = winOf d.other) (g.next m) ↔ Attack d (first m) 0 := by
  have a : wp.all (fun v =>
      decide (initial.pos.board v.src = some ⟨.white,.pawn⟩)) = true := by decide +kernel
  have src : g.pos.board m.src = some ⟨.white,.pawn⟩ := by
    rw [s.start]
    exact of_decide_eq_true (List.all_eq_true.mp a m hm)
  have k : (g.next m).clock = 0 := by
    change nextClock g.pos m g.clock = 0
    rw [s.start,wpClock hm]
  rw [reset d s.past ((whiteLegal s m).mpr (.inl hm)) src k,afterFirst s]

theorem blackPawn (s : Screen g) {u v : Move} (a : u ∈ wn) (b : v ∈ bp) (d : Color) :
    Guarantees d.other (fun o => o = winOf d.other) (duet g u v) ↔
      Attack d (cell u v) 0 := by
  have check : wn.all (fun x => bp.all (fun y =>
      decide ((first x).board y.src = some ⟨.black,.pawn⟩))) = true := by decide +kernel
  have src : (g.next u).pos.board v.src = some ⟨.black,.pawn⟩ := by
    rw [afterFirst s]
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check u a) v b)
  have k : ((g.next u).next v).clock = 0 := by
    change nextClock (g.next u).pos v (g.next u).clock = 0
    rw [afterFirst s,bpClock a b]
  have p := past_next s.past ((whiteLegal s u).mpr (.inr a))
  have l : Legal (g.next u).pos v := by rw [afterFirst s]; exact (black a v).mpr (.inl b)
  unfold duet
  rw [reset d p l src k]
  change Attack d (play (g.next u).pos v) 0 ↔ _
  rw [afterFirst s]
  rfl

theorem afterKnight (s : Screen g) {u : Move} (a : u ∈ wn) : Safe .black (g.next u) := by
  have has : ∃ m, Legal (g.next u).pos m := by
    rw [afterFirst s]
    exact ⟨bWait,(black a _).mpr (.inr waiting.2)⟩
  apply drawing _ has (s.blackCan _ a)
  rw [afterFirst s]; rfl

theorem afterTwo (s : Screen g) {u v : Move} (a : u ∈ wn) (b : v ∈ bn) :
    Safe .white (duet g u v) := by
  have e : (duet g u v).pos = cell u v := by
    change play (g.next u).pos v = _
    rw [afterFirst s]; rfl
  apply drawing _ _ (s.whiteCan _ a _ b)
  · rw [e]; rfl
  · rw [e]; exact ⟨_,(bnClock a b 0).2.1⟩

theorem knightValue (s : Screen g) {u : Move} (a : u ∈ wn) :
    BlackWins (g.next u) ↔ ReplyP u := by
  have t : (g.next u).pos.turn = .black := by rw [afterFirst s]; rfl
  apply (choose (s.children u a) t).trans
  constructor
  · rintro ⟨v,l,w⟩
    rw [afterFirst s] at l
    rcases (black a v).mp l with b|b
    · exact ⟨v,b,(blackPawn s a b .white).mp w⟩
    · exact (ChessOutcomeDuality.win_iff (c := .white) |>.mp w (afterTwo s a b)).elim
  · rintro ⟨v,b,w⟩
    exact ⟨v,by rw [afterFirst s]; exact (black a v).mpr (.inl b),
      (blackPawn s a b .white).mpr w⟩

theorem whiteIff (s : Screen g) : WhiteWins g ↔ PawnWin := by
  have t : g.pos.turn = .white := by rw [s.start]; rfl
  apply (choose s.live t).trans
  constructor
  · rintro ⟨m,l,w⟩
    rcases (whiteLegal s m).mp l with a|a
    · exact ⟨m,a,(pawn s a .black).mp w⟩
    · exact (white_win.mp w (afterKnight s a)).elim
  · rintro ⟨m,a,w⟩
    exact ⟨m,(whiteLegal s _).mpr (.inl a),(pawn s a .black).mpr w⟩

theorem blackIff (s : Screen g) : BlackWins g ↔ PawnLoss ∧ ∀ u ∈ wn, ReplyP u := by
  have t : g.pos.turn ≠ .black := by rw [s.start]; exact by decide
  apply (defend s.live t s.noClaim).trans
  constructor
  · intro win
    exact ⟨fun _ a => (pawn s a .white).mp (win _ ((whiteLegal s _).mpr (.inl a))),
      fun _ a => (knightValue s a).mp (win _ ((whiteLegal s _).mpr (.inr a)))⟩
  · rintro ⟨p,n⟩ m l
    rcases (whiteLegal s m).mp l with a|a
    · exact (pawn s a .white).mpr (p m a)
    · exact (knightValue s a).mpr (n m a)

#print axioms example32
#print axioms afterKnight
#print axioms afterTwo
#print axioms knightValue
#print axioms whiteIff
#print axioms blackIff
end ChessReturnValue
