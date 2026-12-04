import ChessPawnRoomReachable

/-! A five-ply adversarial route from the actual position after 26...f5.
White fixes the c-pawn pair before moving the extra bishop into its own room.
All legal Black replies are covered. -/
namespace ChessPawnRoomEntry
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch
open ChessMoveDecisions ChessCompactSearch ChessPrunedSearch
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def room (p : Position) := ChessPawnRoomCheck.certify (ChessSparseWalls.shape 6 1) .white p

/-- A position-only certificate that White can reach the room within n plies,
unless the official game ends sooner. Legal moves are required on White's turns.
All legal Black moves must be covered. -/
inductive Route : Nat → Position → Prop where
  | hit {p n} : room p = true → Route n p
  | own {p n} (m : Move) : p.turn = .white → Legal p m → Route n (play p m) → Route (n+1) p
  | reply {p n} : p.turn ≠ .white → (∃ m, Legal p m) → (∀ m, Legal p m → Route n (play p m)) → Route (n+1) p

private theorem terminal_ok {g : Game} (safe : Checkmate g.pos → g.pos.turn ≠ .white)
    {o : Outcome} (e : Ended g o) : nonloss .white o := by
  rcases e with ⟨hm,rfl⟩ | ⟨_,rfl,_⟩
  · have ne := safe hm
    cases t : g.pos.turn <;> simp_all [nonloss,winOf,Color.other]
  · simp [nonloss,winOf,Color.other]

/-- Every game with the given position is covered, retaining its actual clock and history. -/
theorem route_nonloss {p : Position} {n : Nat} (r : Route n p) :
    ∀ g : Game, g.pos = p → Guarantees .white (nonloss .white) g := by
  induction r with
  | hit cert =>
    intro g pos
    exact ChessPawnRooms.nonloss (ChessPawnRoomCheck.certify_sound
      (ChessPawnRoomCheck.sparse_inside 6 1 .white) (pos ▸ cert))
  | own m turn hm _ ih =>
    rintro g rfl
    by_cases done : ∃ o, Ended g o
    · obtain ⟨o,he⟩ := done
      exact .ended he (terminal_ok (fun h => (h.2 ⟨m,hm⟩).elim) he)
    · exact .move m (fun o he => done ⟨o,he⟩) turn hm (ih (g.next m) rfl)
  | reply turn _ _ ih =>
    rintro g rfl
    by_cases done : ∃ o, Ended g o
    · obtain ⟨o,he⟩ := done
      exact .ended he (terminal_ok (fun _ => turn) he)
    · exact .reply (fun o he => done ⟨o,he⟩) turn (fun _ => by simp [nonloss,winOf,Color.other])
        (fun m hm => ih m hm (g.next m) rfl)

def lock : Move := ⟨(2,2),(2,3),none⟩
def withdraw : Move := ⟨(6,4),(5,5),none⟩
def shelter : Move := ⟨(5,5),(2,2),none⟩

private def action : Nat → Move
  | 5 => lock
  | 3 => withdraw
  | _ => shelter

private def check : Nat → Position → Bool
  | 0, p => room p
  | n+1, p => room p || (if p.turn = .white then
      decide (Legal p (action (n+1))) && check n (snapshot (play p (action (n+1))))
    else !(moves p).isEmpty && allMoves p (fun m => check n (snapshot (play p m))))

private theorem sound (n : Nat) (p : Position) (yes : check n p = true) : Route n p := by
  induction n generalizing p with
  | zero => exact .hit yes
  | succ n ih =>
    obtain hit | step := Bool.or_eq_true_iff.mp yes
    · exact .hit hit
    · by_cases turn : p.turn = .white
      · rw [if_pos turn] at step
        obtain ⟨hm,child⟩ := Bool.and_eq_true_iff.mp step
        rw [snapshot_eq] at child
        exact .own _ turn (of_decide_eq_true hm) (ih _ child)
      · rw [if_neg turn] at step
        obtain ⟨nonempty,every⟩ := Bool.and_eq_true_iff.mp step
        rw [all_spec] at every
        apply Route.reply turn
        · cases eq : moves p with
          | nil => simp [eq] at nonempty
          | cons m _ => exact ⟨m,(mem_moves _ _).mp (by simp [eq])⟩
        intro m hm
        have child := List.all_eq_true.mp every m ((mem_moves p m).mpr hm)
        rw [snapshot_eq] at child
        exact ih _ child

theorem forced_entry : Route 5 ChessPawnRoomLine.p52 := sound 5 _ (by decide)

private def afterLock := snapshot (play ChessPawnRoomLine.p52 lock)
private def afterWithdrawal (m : Move) := snapshot (play (snapshot (play afterLock m)) withdraw)

/-- Of the fifteen two-reply branches, one ends at the certificate immediately after
the second Black move. The other fourteen require 29.Bc3. -/
theorem reply_counts :
    (moves afterLock).length = 3 ∧
    ((moves afterLock).map (fun m => (moves (afterWithdrawal m)).length)).sum = 15 ∧
    ((moves afterLock).map (fun m => ((moves (afterWithdrawal m)).filter
      (fun r => room (snapshot (play (afterWithdrawal m) r)))).length)).sum = 1 := by decide

theorem before_room : room ChessPawnRoomLine.p52 = false := by decide

theorem actual_nonloss : Guarantees .white (nonloss .white) ChessPawnRoomLine.g52 :=
  route_nonloss forced_entry _ rfl

private theorem split_trace (n k : Nat) {g h : Game}
    (path : ChessPawnRoomLine.Played g (k+n) h) :
    ∃ t, ChessPawnRoomLine.Played g n t ∧ ChessPawnRoomLine.Played t k h := by
  induction n generalizing g with
  | zero => exact ⟨g,.stop g,path⟩
  | succ n ih =>
    cases path with
    | move m live hm rest =>
      obtain ⟨t,first,last⟩ := ih rest
      exact ⟨t,.move m live hm first,last⟩

private theorem three_earlier {u v : Game} (t : ChessPawnRoomLine.Played u 3 v) :
    (v.pos :: v.earlier)[3]? = some u.pos := by
  cases t with | move _ _ _ a =>
    cases a with | move _ _ _ b =>
      cases b with | move _ _ _ z => cases z; rfl

/-- The verified former 55-ply game reaches this position after its first 52 plies. -/
theorem reachable : ∃ g, ChessPawnRoomLine.Played initial 52 g ∧
    g.pos = ChessPawnRoomLine.p52 ∧ Route 5 g.pos ∧ Guarantees .white (nonloss .white) g := by
  obtain ⟨g,pre,tail⟩ := split_trace 52 3 ChessPawnRoomLine.actual_play
  have pos := three_earlier tail
  change some ChessPawnRoomLine.p52 = some g.pos at pos
  have eq := (Option.some.inj pos).symm
  exact ⟨g,pre,eq,eq ▸ forced_entry,route_nonloss forced_entry g eq⟩

/-- The cooperative 27.Bd8 permits 27...c4. Once this pawn passes the barrier's
fifth rank, Black's remaining pawn weight cannot cover four pairs on ranks four and five. -/
def counter : Move := ⟨(2,4),(2,3),none⟩
theorem counter_legal : Legal ChessPawnRoomLine.p53 counter := by decide

private def gridPosition (pat : ChessSparseWalls.Pattern) : Position :=
  {ChessPawnRoomLine.p52 with board := ChessSparseWalls.grid pat 1}

private theorem grid_min (pat : ChessSparseWalls.Pattern) (four : 4 ≤ pat.val)
    {q : Position} (closed : ChessPawnRooms.Closed (ChessSparseWalls.shape pat 1) .white q.board) :
    20 ≤ ChessIrreversible.pawnWeight .black q := by
  have baseline : ∀ i : ChessSparseWalls.Pattern, 4 ≤ i.val →
      ChessIrreversible.pawnWeight .black (gridPosition i) = 20 := by decide
  rw [← baseline pat four]
  unfold ChessIrreversible.pawnWeight
  apply Finset.sum_le_sum
  intro s _
  by_cases hb : ChessSparseWalls.grid pat 1 s = some ⟨.black,.pawn⟩
  · have actual := closed.1 s ⟨.black,.pawn⟩ hb
    simp [ChessIrreversible.squareWeight,gridPosition,hb,actual]
  · have rank := s.2.isLt
    simp only [ChessIrreversible.squareWeight,gridPosition,hb,if_false]
    split <;> simp [ChessPawnHistory.advance,rankOf]
    omega

theorem counter_excludes {q : Position}
    (path : Relation.ReflTransGen Next (play ChessPawnRoomLine.p53 counter) q)
    (pat : ChessSparseWalls.Pattern) (four : 4 ≤ pat.val) :
    ChessPawnRoomCheck.certify (ChessSparseWalls.shape pat 1) .white q = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let g : Game := ⟨q,0,[]⟩
  have reg := ChessPawnRoomCheck.certify_sound (g := g)
    (ChessPawnRoomCheck.sparse_inside pat 1 .white) yes
  have needed := grid_min pat four reg.1
  have loss : ChessIrreversible.pawnWeight .black (play ChessPawnRoomLine.p53 counter) = 19 := by decide
  have bound := ChessIrreversible.along_path path .black
  change 20 ≤ ChessIrreversible.pawnWeight .black q at needed
  omega

/-- Under unchanged pawn weight, every surviving pawn of that colour stood on
its final square from the outset. A move of that pawn would strictly lower the weight. -/
private theorem stationary {p q : Position} {c : Color} (path : Relation.ReflTransGen Next p q)
    (level : ChessIrreversible.pawnWeight c q = ChessIrreversible.pawnWeight c p)
    {s : Square} (pawn : q.board s = some ⟨c,.pawn⟩) : p.board s = some ⟨c,.pawn⟩ := by
  induction path with
  | refl => exact pawn
  | tail previous step ih =>
    obtain ⟨m,hm,rfl⟩ := step
    have old := ChessIrreversible.along_path previous c
    have new := ChessIrreversible.pawn_weight_le hm c
    rcases ChessPawnHistory.pawn_trace hm pawn with ⟨_,before⟩ | ⟨_,src,_⟩
    · exact ih (by omega) before
    · have strict := ChessIrreversible.pawn_weight_strict hm src
      omega

def earlyCapture : Move := ⟨(5,5),(6,4),none⟩
def afterEarlyCapture := play ChessPawnRoomLine.p51 earlyCapture

theorem early_capture_legal : Legal ChessPawnRoomLine.p51 earlyCapture := by decide

/-- At the immediately preceding position Black can choose 26...fxg5 instead of f5.
The resulting pawn placement permanently rules out every four-pair rank-4/5 room. -/
theorem preceding_escape {q : Position} (path : Relation.ReflTransGen Next afterEarlyCapture q)
    (pat : ChessSparseWalls.Pattern) (four : 4 ≤ pat.val) :
    ChessPawnRoomCheck.certify (ChessSparseWalls.shape pat 1) .white q = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let g : Game := ⟨q,0,[]⟩
  have reg := ChessPawnRoomCheck.certify_sound (g := g)
    (ChessPawnRoomCheck.sparse_inside pat 1 .white) yes
  have needed := grid_min pat four reg.1
  change 20 ≤ ChessIrreversible.pawnWeight .black q at needed
  have initial_weight : ChessIrreversible.pawnWeight .black afterEarlyCapture = 20 := by decide
  have bound := ChessIrreversible.along_path path .black
  have gap : ∀ i : ChessSparseWalls.Pattern, 4 ≤ i.val → ∃ s : Square,
      ChessSparseWalls.grid i 1 s = some ⟨.black,.pawn⟩ ∧
        afterEarlyCapture.board s ≠ some ⟨.black,.pawn⟩ := by decide
  obtain ⟨s,want,missing⟩ := gap pat four
  exact missing (stationary path (by omega) (reg.1.1 s ⟨.black,.pawn⟩ want))

private theorem hits {n : Nat} {p : Position} (r : Route n p) :
    ∃ q, Relation.ReflTransGen Next p q ∧ room q = true := by
  induction r with
  | hit h => exact ⟨_,.refl,h⟩
  | own m _ hm _ ih =>
    obtain ⟨q,path,h⟩ := ih
    exact ⟨q,path.head ⟨m,hm,rfl⟩,h⟩
  | reply _ choices _ ih =>
    obtain ⟨m,hm⟩ := choices
    obtain ⟨q,path,h⟩ := ih m hm
    exact ⟨q,path.head ⟨m,hm,rfl⟩,h⟩

private theorem obstruct {p : Position} {m : Move} (turn : p.turn ≠ .white)
    (miss : room p = false) (hm : Legal p m)
    (out : ∀ q, Relation.ReflTransGen Next (play p m) q → room q = false) (n : Nat) :
    ¬ Route n p := by
  intro r
  cases r with
  | hit h => rw [miss] at h; contradiction
  | own _ ht _ _ => exact turn ht
  | reply _ _ branches =>
    obtain ⟨q,path,h⟩ := hits (branches m hm)
    rw [out q path] at h
    contradiction

/-- White cannot force the specified room at any horizon one ply earlier. -/
theorem preceding_obstruction (n : Nat) : ¬ Route n ChessPawnRoomLine.p51 :=
  obstruct (by decide) (by decide) early_capture_legal
    (fun _ path => preceding_escape path 6 (by decide)) n

/-- The cooperative 27.Bd8 also lets Black prevent entry at every horizon. -/
theorem old_move_obstruction (n : Nat) : ¬ Route n ChessPawnRoomLine.p53 :=
  obstruct (by decide) (by decide) counter_legal
    (fun _ path => counter_excludes path 6 (by decide)) n

private theorem low_excludes {p : Position} (low : ChessIrreversible.pawnWeight .black p < 20)
    {n : Nat} : ¬ Route n p := by
  intro r
  obtain ⟨q,path,yes⟩ := hits r
  let g : Game := ⟨q,0,[]⟩
  have reg := ChessPawnRoomCheck.certify_sound (g := g)
    (ChessPawnRoomCheck.sparse_inside 6 1 .white) yes
  have needed := grid_min 6 (by decide) reg.1
  change 20 ≤ ChessIrreversible.pawnWeight .black q at needed
  have bound := ChessIrreversible.along_path path .black
  omega

/-- A small set of Black moves suffices to rule out faster entry, even allowing
White to abandon the displayed plan and choose arbitrary legal moves. -/
private def avoiding : List Move :=
  [⟨(2,4),(2,3),none⟩,⟨(4,7),(3,6),none⟩,⟨(3,6),(2,6),none⟩,⟨(3,6),(3,5),none⟩,
   ⟨(4,7),(5,7),none⟩,⟨(5,7),(6,7),none⟩,⟨(5,7),(4,7),none⟩]

private def avoid : Nat → Position → Bool
  | 0, p => !(room p)
  | n+1, p => decide (ChessIrreversible.pawnWeight .black p < 20) || (!(room p) && (if p.turn = .white then
      allMoves p (fun m => avoid n (snapshot (play p m)))
    else avoiding.any (fun m => decide (Legal p m) && avoid n (snapshot (play p m)))))

private theorem avoids (n : Nat) (p : Position) (test : avoid n p = true) : ¬ Route n p := by
  induction n generalizing p with
  | zero =>
    intro route
    cases route with
    | hit h => simp [avoid,h] at test
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp test with low | other
    · exact low_excludes (of_decide_eq_true low)
    obtain ⟨outside,act⟩ := Bool.and_eq_true_iff.mp other
    intro route
    cases route with
    | hit h => simp [h] at outside
    | own m turn hm rest =>
      rw [if_pos turn,all_spec] at act
      have child := List.all_eq_true.mp act m ((mem_moves p m).mpr hm)
      rw [snapshot_eq] at child
      exact ih _ child rest
    | reply turn _ rest =>
      rw [if_neg turn] at act
      obtain ⟨m,_,yes⟩ := List.any_eq_true.mp act
      obtain ⟨hm,child⟩ := Bool.and_eq_true_iff.mp yes
      rw [snapshot_eq] at child
      exact ih _ child (rest m (of_decide_eq_true hm))

set_option maxHeartbeats 6000000 in
theorem four_insufficient : ¬ Route 4 ChessPawnRoomLine.p52 := avoids _ _ (by decide)

private theorem extra_ply {n : Nat} {p : Position} (r : Route n p) : Route (n+1) p := by
  induction r with
  | hit h => exact .hit h
  | own m turn hm _ child => exact .own m turn hm child
  | reply turn choices _ children => exact .reply turn choices children

/-- Five plies is the minimum worst-case horizon for this particular room. -/
theorem minimum (n : Nat) : Route n ChessPawnRoomLine.p52 ↔ 5 ≤ n := by
  have extend {a b : Nat} (h : a ≤ b) (r : Route a ChessPawnRoomLine.p52) :
      Route b ChessPawnRoomLine.p52 := by
    induction h with
    | refl => exact r
    | step _ ih => exact extra_ply ih
  constructor
  · intro r
    by_contra insufficient
    exact four_insufficient (extend (by omega) r)
  · intro enough
    exact extend enough forced_entry

#print axioms minimum
#print axioms four_insufficient
#print axioms preceding_obstruction
#print axioms old_move_obstruction
#print axioms preceding_escape
#print axioms counter_excludes
#print axioms reply_counts
#print axioms forced_entry
#print axioms actual_nonloss
#print axioms reachable
end ChessPawnRoomEntry
