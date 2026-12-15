import RouteData

/-! A live return with no immediate or announced draw available to White.
    To exclude repetitions, counting a subset of board squares suffices:
    every genuine repetition also repeats this smaller observation. -/
namespace ChessRepetitionRoute
open OMA.S_wp_first_move_advantage_in_chess ChessReachableHistory ChessIrreversible
open ChessCastleTrade ChessMoveDecisions ChessExecutable ChessClockRows ChessSparseCandidates

set_option maxHeartbeats 150000000
set_option maxRecDepth 34000

/-- Observe the knight landing squares and the four deeper knight destinations. -/
private def key (p : Position) :=
  let places : List Square := [(0,2),(2,2),(5,2),(7,2),(0,5),(2,5),(5,5),(7,5),
    (1,3),(0,4),(3,4),(6,3)]
  (p.turn,places.map p.board)

private def count (p : Position) : List Position → Nat
  | [] => 0
  | q :: qs => (if key p = key q then 1 else 0) + count p qs

private theorem upper (p : Position) (xs : List Position) : visits p xs ≤ count p xs := by
  induction xs with
  | nil => simp [visits,count]
  | cons q qs ih =>
    rw [visits_cons,count]
    apply Nat.add_le_add _ ih
    split
    · next eq =>
      have sameKey : key p = key q := by simp [key,eq.1,eq.2.1]
      rw [if_pos sameKey]
    · exact Nat.zero_le _

private def early (g : Game) := decide (g.clock < 99 ∧ count g.pos g.earlier ≤ 1)

private theorem few {g : Game} (ok : early g = true) {n : Nat} (three : 3 ≤ n) :
    ¬ Repeated n g := by
  have bound := (upper g.pos g.earlier).trans (of_decide_eq_true ok).2
  rw [repeated_count,visits_cons]
  split <;> omega

private theorem active {g : Game} (ok : early g = true) (next : ∃ m, Legal g.pos m)
    (alive : ¬ Dead g.pos) : ∀ o, ¬ Ended g o := by
  rintro o (⟨mate,_⟩ | ⟨_,_,st|dead|five|lim⟩)
  · exact mate.2 next
  · exact st.2 next
  · exact alive dead
  · exact few ok (by decide) five
  · have := (of_decide_eq_true ok).1
    omega

/-- Every step of the route is legal and starts in a live game. -/
def Played : Game → List Move → Prop
  | _, [] => True
  | g, m :: ms => (∀ o, ¬ Ended g o) ∧ Legal g.pos m ∧ Played (g.next m) ms

private def checkPath : Game → List Move → Bool
  | _, [] => true
  | g, m :: ms => early g && decide (Legal g.pos m) && checkPath (g.next m) ms

private theorem back {p q : Position} (path : Reach p q) (alive : ¬ Dead q) : ¬ Dead p := by
  intro dead
  apply alive
  rintro ⟨s,h,mat⟩
  exact dead ⟨s,path.trans h,mat⟩

private theorem sound {g : Game} {xs : List Move} (ok : checkPath g xs = true)
    (origin : Past g) (dest : ¬ Dead (xs.foldl Game.next g).pos) :
    Played g xs ∧ Past (xs.foldl Game.next g) ∧ ¬ Dead g.pos := by
  induction xs generalizing g with
  | nil => exact ⟨trivial,origin,dest⟩
  | cons m t ih =>
    obtain ⟨pre,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨s,l⟩ := Bool.and_eq_true_iff.mp pre
    have leg := of_decide_eq_true l
    obtain ⟨played,endPast,nextAlive⟩ := ih tail (past_next origin leg) dest
    have alive := back (.single ⟨m,leg,rfl⟩ : Reach g.pos (g.next m).pos) nextAlive
    exact ⟨⟨active s ⟨m,leg⟩ alive,leg,played⟩,endPast,alive⟩

private def isStart (p : Position) : Bool :=
  squares.all (fun s => decide (p.board s = initial.pos.board s)) &&
  decide (p.turn = .white ∧ p.enPassant = none ∧
    p.castleShort .white = true ∧ p.castleShort .black = true ∧
    p.castleLong .white = true ∧ p.castleLong .black = true)

private theorem isStart_eq {p : Position} (ok : isStart p = true) : p = initial.pos := by
  obtain ⟨values,metadata⟩ := Bool.and_eq_true_iff.mp ok
  have board := funext (fun s => of_decide_eq_true
    (List.all_eq_true.mp values s ((by decide : ∀ t : Square, t ∈ squares) s)))
  obtain ⟨t,e,sw,sb,lw,lb⟩ := of_decide_eq_true metadata
  have hs : p.castleShort = initial.pos.castleShort := by
    funext c; cases c
    · exact sw
    · exact sb
  have hl : p.castleLong = initial.pos.castleLong := by
    funext c; cases c
    · exact lw
    · exact lb
  exact (show ∀ a b : Position, a.board = b.board → a.turn = b.turn →
      a.castleShort = b.castleShort → a.castleLong = b.castleLong → a.enPassant = b.enPassant →
      a = b from by
    intro a b; cases a; cases b; simp; exact fun x y z u v => ⟨x,y,z,u,v⟩) _ _ board t hs hl e

private theorem startAlive : ¬ Dead initial.pos := by
  have proof := ChessKnightExcursion.playable
  rw [ChessKnightExcursion.tour,ChessKnightExcursion.Playable] at proof
  intro d
  have leg := (white _).mpr (.inr waiting.1)
  exact proof.1 .draw (.inr ⟨fun m => m.2 ⟨wWait,leg⟩,rfl,.inr (.inl d)⟩)

theorem same : target.pos = initial.pos := isStart_eq (by decide +kernel)

theorem clock : target.clock = 32 := by decide +kernel

theorem length32 : moves32.length = 32 := by decide +kernel

private theorem routeFacts : Played initial moves32 ∧ Past target := by
  have checked : checkPath initial moves32 = true := by decide +kernel
  have alive : ¬ Dead target.pos := by rw [same]; exact startAlive
  have fact := sound checked initial_past alive
  exact ⟨fact.1,fact.2.1⟩

theorem played : Played initial moves32 := routeFacts.1
theorem past : Past target := routeFacts.2

private theorem now : early target = true := by decide +kernel
private theorem thenEarly {u : Move} (l : Legal target.pos u) : early (target.next u) = true := by
  have checked : (wp ++ wn).all (fun v => early (target.next v)) = true := by decide +kernel
  rw [same] at l
  exact List.all_eq_true.mp checked u ((exactList_spec verified.1 u).mp l)

theorem live : ∀ o, ¬ Ended target o := by
  apply active now
  · rw [same]
    exact ⟨wWait,(white _).mpr (.inr waiting.1)⟩
  · rw [same]
    exact startAlive

theorem noClaim : ¬ CanClaimDraw target := by
  rintro (rep|late|⟨u,l,r|n⟩)
  · exact few now (by decide) rep
  · have := clock
    omega
  · exact few (thenEarly l) (by decide) r
  · have := (of_decide_eq_true (thenEarly l)).1
    omega

private def unwind (u : Move) : List Move :=
  [bWait,⟨u.dst,u.src,none⟩,⟨bWait.dst,bWait.src,none⟩]

private theorem nextReach {g : Game} {xs : List Move} (ok : lawful g xs = true) :
    Reach g.pos (xs.foldl Game.next g).pos := by
  induction xs generalizing g with
  | nil => exact .refl
  | cons m t ih =>
    obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp ok
    exact (ih h).head ⟨m,of_decide_eq_true l,rfl⟩

theorem childLive : ∀ u ∈ wn, ∀ o, ¬ Ended (target.next u) o := by
  have checked : wn.all (fun u => lawful (initial.next u) (unwind u) &&
      isStart ((unwind u).foldl Game.next (initial.next u)).pos) = true := by decide +kernel
  intro u hu
  have l : Legal target.pos u := by rw [same]; exact (white _).mpr (.inr hu)
  have eq : (target.next u).pos = first u := by
    change play target.pos u = first u
    rw [same]
    rfl
  apply active (thenEarly l)
  · rw [eq]
    exact ⟨bWait,(black hu _).mpr (.inr waiting.2)⟩
  · obtain ⟨leg,check⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked u hu)
    have path := nextReach leg
    rw [isStart_eq check] at path
    rw [eq]
    exact back path startAlive

/-- Neither player can claim a draw, including by announcement,
    at any prefix up to and including the return. -/
def Quiet : Game → List Move → Prop
  | g, [] => ¬ CanClaimDraw g
  | g, m :: ms => ¬ CanClaimDraw g ∧ Quiet (g.next m) ms

private def clean (g : Game) :=
  early g && allLegal g.pos fun m => early (g.next m)

private theorem free {g : Game} (yes : clean g = true) : ¬ CanClaimDraw g := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
  have t := (of_decide_eq_true a).1
  rintro (r|n|⟨m,l,r⟩)
  · exact few a (by decide) r
  · omega
  · have c := (allLegal_spec ..).mp b m l
    have u := (of_decide_eq_true c).1
    rcases r with r|n
    · exact few c (by decide) r
    · omega

private def cleanPath : Game → List Move → Bool
  | g, [] => clean g
  | g, m :: ms => clean g && cleanPath (g.next m) ms

private theorem quietOfClean {g : Game} {xs : List Move} (ok : cleanPath g xs = true) :
    Quiet g xs := by
  induction xs generalizing g with
  | nil => exact free ok
  | cons m t ih =>
    obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨free h,ih k⟩

set_option maxHeartbeats 550000000 in
theorem quiet : Quiet initial moves32 := quietOfClean (by decide +kernel)

#print axioms quiet
#print axioms same
#print axioms clock
#print axioms length32
#print axioms played
#print axioms past
#print axioms live
#print axioms noClaim
#print axioms childLive
end ChessRepetitionRoute
