import RouteData

/-! Claim witnesses after the four knight openings and their sixteen knight replies.
    A full position match is stronger than the official Same relation. -/
namespace ChessReturnClaims
open OMA.S_wp_first_move_advantage_in_chess ChessClockRows ChessRepetitionRoute
open ChessRestart ChessSparseCandidates ChessMoveDecisions ChessSingleVisits ChessExecutable

set_option maxHeartbeats 150000000
set_option maxRecDepth 32000

def matchesPos (p q : Position) : Bool :=
  decide (p.turn = q.turn ∧ p.enPassant = q.enPassant ∧
    p.castleShort .white = q.castleShort .white ∧ p.castleShort .black = q.castleShort .black ∧
    p.castleLong .white = q.castleLong .white ∧ p.castleLong .black = q.castleLong .black) &&
    squares.all (fun s => decide (p.board s = q.board s))

theorem exactPos {p q : Position} (h : matchesPos p q = true) : p = q := by
  obtain ⟨metaOk,sq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨t,e,sw,sb,lw,lb⟩ := of_decide_eq_true metaOk
  have full : ∀ s : Square, s ∈ squares := by decide
  have b := funext (fun s => of_decide_eq_true (List.all_eq_true.mp sq s (full s)))
  have short : p.castleShort = q.castleShort := by
    funext c; cases c
    · exact sw
    · exact sb
  have long : p.castleLong = q.castleLong := by
    funext c; cases c
    · exact lw
    · exact lb
  cases p; cases q
  simp only [Position.mk.injEq]
  exact ⟨b,t,short,long,e⟩

def thrice (g : Game) :=
  decide (3 ≤ ((g.pos :: g.earlier).filter (matchesPos g.pos)).length)

theorem thrice_ok {g : Game} (yes : thrice g = true) : Repeated 3 g := by
  let xs := (g.pos :: g.earlier).filter (matchesPos g.pos)
  have length : 3 ≤ xs.length := of_decide_eq_true yes
  refine ⟨xs.take 3, (List.take_sublist ..).trans List.filter_sublist,
    List.length_take_of_le length,?_⟩
  intro q hq
  have mem : q ∈ xs := (List.take_sublist ..).subset hq
  have eq := exactPos (List.mem_filter.mp mem).2
  rw [← eq]
  exact ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩

def echo (u : Move) : Move := ⟨(u.src.1,7),(u.dst.1,5),none⟩
def back (u : Move) : Move := ⟨u.dst,u.src,none⟩
def attempt (g : Game) (m : Move) : Bool := decide (Legal g.pos m) && thrice (g.next m)
def duet (g : Game) (u v : Move) := (g.next u).next v

def responseChecks (g : Game) := wn.all fun u =>
  attempt (g.next u) (echo u) && bn.all fun v => attempt (duet g u v) (back u)

theorem tests : responseChecks target = true := by decide +kernel

theorem witnesses {g : Game} (h : responseChecks g = true) {u : Move} (a : u ∈ wn) :
    (Legal (g.next u).pos (echo u) ∧ Repeated 3 (duet g u (echo u))) ∧
    ∀ v ∈ bn, Legal (duet g u v).pos (back u) ∧ Repeated 3 ((duet g u v).next (back u)) := by
  obtain ⟨row,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h u a)
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp row
  refine ⟨⟨of_decide_eq_true l,thrice_ok r⟩,?_⟩
  intro v b
  obtain ⟨m,s⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all v b)
  exact ⟨of_decide_eq_true m,thrice_ok s⟩

theorem blackClaimAfter {g : Game} (h : responseChecks g = true) {u : Move} (a : u ∈ wn) :
    CanClaimDraw (g.next u) :=
  .inr (.inr ⟨echo u,(witnesses h a).1.1,.inl (witnesses h a).1.2⟩)

theorem whiteClaimAfter {g : Game} (h : responseChecks g = true) {u v : Move}
    (a : u ∈ wn) (b : v ∈ bn) : CanClaimDraw (duet g u v) :=
  .inr (.inr ⟨back u,((witnesses h a).2 v b).1,.inl ((witnesses h a).2 v b).2⟩)

#print axioms tests
#print axioms witnesses
#print axioms blackClaimAfter
#print axioms whiteClaimAfter
end ChessReturnClaims
