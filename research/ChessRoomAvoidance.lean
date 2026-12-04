import ChessPawnRoomFrontier

/-! Black's pawn placement is a necessary condition shared by all five four-pair
rooms on ranks four and five. From five of the seven outstanding replies to 26.a4,
Black can force this condition to become permanently impossible. -/
namespace ChessRoomAvoidance
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessPawnRoomLine
open ChessIrreversible ChessPrunedSearch ChessCompactSearch

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Only the four required black pawns are tested. Extra material of either colour is allowed. -/
def Built (p : Position) : Prop := ∃ pat : ChessSparseWalls.Pattern, 4 ≤ pat.val ∧
  ∀ f : Fin 8, ChessSparseWalls.selected pat f = true → p.board (f,4) = some ⟨.black,.pawn⟩

private instance (p : Position) : Decidable (Built p) := by unfold Built; infer_instance

theorem required {pat : ChessSparseWalls.Pattern} {p : Position} {c : Color} (four : 4 ≤ pat.val)
    (cert : ChessPawnRoomCheck.certify (ChessSparseWalls.shape pat 1) c p = true) : Built p := by
  let g : Game := ⟨p,0,[]⟩
  have reg := ChessPawnRoomCheck.certify_sound (g := g) (ChessPawnRoomCheck.sparse_inside pat 1 c) cert
  refine ⟨pat,four,fun f on => reg.1.1 (f,4) ⟨.black,.pawn⟩ ?_⟩
  simp [ChessSparseWalls.shape,ChessSparseWalls.grid,ChessSparseWalls.low,on]

private def baseline (pat : ChessSparseWalls.Pattern) : Position :=
  {p51 with board := fun s => if s.2 = 4 ∧ ChessSparseWalls.selected pat s.1 = true
    then some ⟨.black,.pawn⟩ else none}

private theorem at_least {p : Position} (built : Built p) : 20 ≤ pawnWeight .black p := by
  obtain ⟨pat,four,pawns⟩ := built
  have sum : ∀ i : ChessSparseWalls.Pattern, 4 ≤ i.val → pawnWeight .black (baseline i) = 20 := by decide
  rw [← sum pat four]
  unfold pawnWeight
  apply Finset.sum_le_sum
  rintro ⟨f,r⟩ _
  by_cases on : r = 4 ∧ ChessSparseWalls.selected pat f = true
  · obtain ⟨rfl,sel⟩ := on
    simp [squareWeight,baseline,sel,pawns f sel]
  · have absent : (baseline pat).board (f,r) ≠ some ⟨.black,.pawn⟩ := by simp [baseline,on]
    rw [squareWeight,if_neg absent]
    unfold squareWeight
    split <;> simp [ChessPawnHistory.advance,rankOf]
    omega

private theorem fixed {p q : Position} (path : Relation.ReflTransGen Next p q)
    (eq : pawnWeight .black q = pawnWeight .black p)
    {s : Square} (pawn : q.board s = some ⟨.black,.pawn⟩) : p.board s = some ⟨.black,.pawn⟩ := by
  induction path with
  | refl => exact pawn
  | tail previous step ih =>
    obtain ⟨m,hm,rfl⟩ := step
    have old := along_path previous .black
    have new := pawn_weight_le hm .black
    rcases ChessPawnHistory.pawn_trace hm pawn with ⟨_,before⟩ | ⟨_,src,_⟩
    · exact ih (by omega) before
    · have strict := pawn_weight_strict hm src
      omega

def Out (p : Position) := ∀ q, Relation.ReflTransGen Next p q → ¬ Built q

private def cutoff (p : Position) := decide (pawnWeight .black p ≤ 20) && !decide (Built p)

private theorem cutoff_sound {p : Position} (test : cutoff p = true) : Out p := by
  obtain ⟨low,miss⟩ := Bool.and_eq_true_iff.mp test
  have below := of_decide_eq_true low
  intro q path ready
  have requiredWeight := at_least ready
  have upper := along_path path .black
  obtain ⟨pat,four,pawns⟩ := ready
  have was : Built p := ⟨pat,four,fun f sel => fixed path (by omega) (pawns f sel)⟩
  simp [was] at miss

/-- The selected side is White. A certified opponent node supplies at least one
legal move and handles even the least favourable reply. -/
inductive CanForce (goal : Position → Prop) : Nat → Position → Prop where
  | hit {p n} : goal p → CanForce goal n p
  | own {p n} (m : Move) : p.turn = .white → Legal p m →
      CanForce goal n (play p m) → CanForce goal (n+1) p
  | replies {p n} : p.turn ≠ .white → (∃ m, Legal p m) →
      (∀ m, Legal p m → CanForce goal n (play p m)) → CanForce goal (n+1) p

abbrev Forces := CanForce Built

def AnyRoom (p : Position) : Prop := ∃ pat : ChessSparseWalls.Pattern, 4 ≤ pat.val ∧
  ChessPawnRoomCheck.certify (ChessSparseWalls.shape pat 1) .white p = true

private theorem to_terrain {p n} (r : CanForce AnyRoom n p) : Forces n p := by
  induction r with
  | hit h =>
    obtain ⟨pat,four,cert⟩ := h
    exact .hit (required four cert)
  | own m turn hm _ child => exact .own m turn hm child
  | replies turn legal _ children => exact .replies turn legal children

private theorem possible {p n} (r : Forces n p) : ∃ q, Relation.ReflTransGen Next p q ∧ Built q := by
  induction r with
  | hit h => exact ⟨_,.refl,h⟩
  | own m _ hm _ ih =>
    obtain ⟨q,h,b⟩ := ih
    exact ⟨q,h.head ⟨m,hm,rfl⟩,b⟩
  | replies _ choice _ ih =>
    obtain ⟨m,hm⟩ := choice
    obtain ⟨q,h,b⟩ := ih m hm
    exact ⟨q,h.head ⟨m,hm,rfl⟩,b⟩

/-- The non-target guard prevents an earlier visit being hidden by a later exit. -/
inductive Denies : Nat → Position → Prop where
  | out {p n} : Out p → Denies n p
  | choose {p n} (m : Move) : ¬ Built p → p.turn ≠ .white → Legal p m →
      Denies n (play p m) → Denies (n+1) p
  | all {p n} : ¬ Built p → p.turn = .white → (∃ m, Legal p m) →
      (∀ m, Legal p m → Denies n (play p m)) → Denies (n+1) p

theorem incompatible {n p} (denied : Denies n p) : ∀ k, ¬ Forces k p := by
  induction denied with
  | out no =>
    intro _ forced
    obtain ⟨q,path,b⟩ := possible forced
    exact no q path b
  | choose m no turn hm _ ih =>
    intro k forced
    cases forced with
    | hit b => exact no b
    | own _ ht _ _ => exact turn ht
    | replies _ _ children => exact ih _ (children m hm)
  | all no turn _ _ ih =>
    intro k forced
    cases forced with
    | hit b => exact no b
    | own m _ hm child => exact ih m hm _ child
    | replies ht _ _ => exact ht turn

/-- The three candidate Black replies used in the certificates are c4, fxg5 and Kc7. -/
private def choices : List Move :=
  [ChessPawnRoomEntry.counter,ChessPawnRoomEntry.earlyCapture,⟨(3,6),(2,6),none⟩]

private def check : Nat → Position → Bool
  | 0, p => cutoff p
  | n+1, p => cutoff p || (!decide (Built p) && (if p.turn = .white then
      !(moves p).isEmpty && allMoves p (fun m => check n (snapshot (play p m)))
    else choices.any (fun m => decide (Legal p m) && check n (snapshot (play p m)))))

private theorem checked {n p} (yes : check n p = true) : Denies n p := by
  induction n generalizing p with
  | zero => exact .out (cutoff_sound yes)
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp yes with done | step
    · exact .out (cutoff_sound done)
    obtain ⟨guard,act⟩ := Bool.and_eq_true_iff.mp step
    have no : ¬ Built p := by simpa using guard
    by_cases turn : p.turn = .white
    · rw [if_pos turn] at act
      obtain ⟨nonempty,every⟩ := Bool.and_eq_true_iff.mp act
      rw [all_spec] at every
      apply Denies.all no turn
      · cases eq : moves p with
        | nil => simp [eq] at nonempty
        | cons m _ => exact ⟨m,(mem_moves _ _).mp (by simp [eq])⟩
      intro m hm
      have child := List.all_eq_true.mp every m ((mem_moves p m).mpr hm)
      rw [snapshot_eq] at child
      exact ih child
    · rw [if_neg turn] at act
      obtain ⟨m,_,yes⟩ := List.any_eq_true.mp act
      obtain ⟨hm,child⟩ := Bool.and_eq_true_iff.mp yes
      rw [snapshot_eq] at child
      exact .choose m no turn (of_decide_eq_true hm) (ih child)

def king (s : Square) : Move := ⟨(4,7),s,none⟩

/-- These horizons count plies after Black's named 26th move. -/
def casesCovered : List (Move × Nat) :=
  [(king (3,7),2),(king (4,6),2),(king (3,6),4),
   (ChessPawnRoomEntry.earlyCapture,0),(ChessPawnRoomEntry.counter,0)]

private theorem tests : casesCovered.all (fun e => check e.2 (snapshot (play p51 e.1))) = true := by decide

theorem five {m : Move} {n : Nat} (covered : (m,n) ∈ casesCovered) :
    Legal p51 m ∧ Denies n (play p51 m) := by
  have legal : casesCovered.all (fun e => decide (Legal p51 e.1)) = true := by decide
  have test := List.all_eq_true.mp tests (m,n) covered
  rw [snapshot_eq] at test
  exact ⟨of_decide_eq_true (List.all_eq_true.mp legal (m,n) covered),checked test⟩

theorem five_unforceable {m : Move} {n : Nat} (covered : (m,n) ∈ casesCovered) :
    ∀ k, ¬ Forces k (play p51 m) := incompatible (five covered).2

/-- White cannot force even an adaptive choice among all five certified rooms. -/
theorem five_no_room {m : Move} {n : Nat} (covered : (m,n) ∈ casesCovered) (k : Nat) :
    ¬ CanForce AnyRoom k (play p51 m) :=
  fun route => five_unforceable covered k (to_terrain route)

/-- The resistant checks Bh6+, Bc4+, Bb5+ after Kf8, Kf7, Kd7 respectively. -/
def checkingResponses : List (Move × Move) :=
  [(king (5,7),⟨(6,4),(7,5),none⟩),(king (5,6),⟨(5,0),(2,3),none⟩),
   (king (3,6),⟨(5,0),(1,4),none⟩)]

def Possible (p : Position) : Prop := ∃ q, Relation.ReflTransGen Next p q ∧ Built q

private def following (p : Position) : Bool :=
  ([⟨(6,0),(5,2),none⟩,⟨(6,4),(7,5),none⟩] : List Move).any fun w =>
    decide (Legal p w) &&
    let t := snapshot (play p w)
    decide (Legal t m52) && decide (Built (snapshot (play t m52)))

/-- White has a waiting move after which a legal ...f5 completes one of the arrangements. -/
def Finish (p : Position) : Prop := ∃ w, Legal p w ∧
  Legal (play p w) m52 ∧ Built (play (play p w) m52)

private theorem finish_path {p : Position} (finish : Finish p) : Possible p := by
  obtain ⟨w,hw,hb,built⟩ := finish
  exact ⟨_,(Relation.ReflTransGen.single (show Next (play p w) (play (play p w) m52) from
    ⟨m52,hb,rfl⟩)).head ⟨w,hw,rfl⟩,built⟩

private theorem following_sound {p : Position} (yes : following p = true) : Finish p := by
  obtain ⟨w,_,step⟩ := List.any_eq_true.mp yes
  obtain ⟨hw,rest⟩ := Bool.and_eq_true_iff.mp step
  simp only [snapshot_eq] at rest
  obtain ⟨hb,built⟩ := Bool.and_eq_true_iff.mp rest
  exact ⟨w,of_decide_eq_true hw,of_decide_eq_true hb,of_decide_eq_true built⟩

private def challenge (p : Position) (m : Move) := decide (Legal p m) &&
  let q := snapshot (play p m)
  decide (InCheck q.board .black) && !(moves q).isEmpty &&
    allMoves q (fun r => following (snapshot (play q r)))

private theorem verifiedChecks : checkingResponses.all
    (fun e => challenge (snapshot (play p51 e.1)) e.2) = true := by decide

/-- After the checking move, every legal Black reply admits a cooperative two-ply
path to one of the pawn placements. This gives a lower bound for exclusion,
without claiming that Black has to cooperate on the subsequent move. -/
theorem resists {m w : Move} (pair : (m,w) ∈ checkingResponses) :
    Legal (play p51 m) w ∧ InCheck (play (play p51 m) w).board .black ∧
    (∃ r, Legal (play (play p51 m) w) r) ∧
    ∀ r, Legal (play (play p51 m) w) r → Finish (play (play (play p51 m) w) r) := by
  have yes := List.all_eq_true.mp verifiedChecks (m,w) pair
  simp only [challenge,snapshot_eq,Bool.and_eq_true,decide_eq_true_eq,all_spec] at yes
  obtain ⟨hw,⟨checking,nonempty⟩,all⟩ := yes
  refine ⟨hw,checking,?_,fun r hr => following_sound
    (List.all_eq_true.mp all r ((mem_moves _ _).mpr hr))⟩
  cases eq : moves (play (play p51 m) w) with
  | nil => simp [eq] at nonempty
  | cons r _ => exact ⟨r,(mem_moves _ _).mp (by simp [eq])⟩

private theorem extra {p n} (d : Denies n p) : Denies (n+1) p := by
  induction d with
  | out h => exact .out h
  | choose m no turn hm _ child => exact .choose m no turn hm child
  | all no turn nonempty _ children => exact .all no turn nonempty children

private theorem extend {p a b} (d : Denies a p) (le : a ≤ b) : Denies b p := by
  induction le with
  | refl => exact d
  | step _ ih => exact extra ih

private theorem keep_one {p} (turn : p.turn = .white) (finish : Finish p) : ¬ Denies 1 p := by
  obtain ⟨z,path,ready⟩ := finish_path finish
  obtain ⟨w,hw,hb,b⟩ := finish
  intro d
  cases d with
  | out none => exact none z path ready
  | choose _ _ ht _ _ => exact ht turn
  | all _ _ _ children =>
    cases children w hw with
    | out none => exact none _ (.single ⟨m52,hb,rfl⟩) b

theorem three_insufficient {m w : Move} (pair : (m,w) ∈ checkingResponses) :
    ¬ Denies 3 (play p51 m) := by
  obtain ⟨hw,_,⟨r,hr⟩,anyReply⟩ := resists pair
  obtain ⟨z,path,ready⟩ := finish_path (anyReply r hr)
  have first : Next (play p51 m) (play (play p51 m) w) := ⟨w,hw,rfl⟩
  have second : Next (play (play p51 m) w) (play (play (play p51 m) w) r) := ⟨r,hr,rfl⟩
  intro denied
  cases denied with
  | out none => exact none z ((path.head second).head first) ready
  | choose _ _ ht _ _ => exact ht rfl
  | all _ _ _ children =>
    cases children w hw with
    | out none => exact none z (path.head second) ready
    | all _ ht _ _ => contradiction
    | choose x _ _ legal child =>
      exact keep_one rfl (anyReply x legal) child

private theorem one_d8 : ¬ Denies 1 (play p51 (king (3,7))) :=
  keep_one rfl (following_sound (by decide))

private theorem one_e7 : ¬ Denies 1 (play p51 (king (4,6))) :=
  keep_one rfl (following_sound (by decide))

/-- The displayed deadlines are optimal for forcing permanent exclusion by legal moves. -/
theorem exclusion_minimum {m : Move} {n : Nat} (covered : (m,n) ∈ casesCovered) (k : Nat) :
    Denies k (play p51 m) ↔ n ≤ k := by
  constructor
  · intro d
    simp only [casesCovered,List.mem_cons,List.mem_nil_iff,or_false] at covered
    rcases covered with same | same | same | same | same
    · cases same
      by_contra insufficient
      exact one_d8 (extend d (by omega))
    · cases same
      by_contra insufficient
      exact one_e7 (extend d (by omega))
    · cases same
      by_contra insufficient
      have pair : (king (3,6), (⟨(5,0),(1,4),none⟩ : Move)) ∈ checkingResponses := by
        simp [checkingResponses]
      exact three_insufficient pair (extend d (by omega))
    · cases same
      omega
    · cases same
      omega
  · exact extend (five covered).2

#print axioms resists
#print axioms three_insufficient
#print axioms exclusion_minimum
#print axioms required
#print axioms five
#print axioms five_unforceable
#print axioms five_no_room
end ChessRoomAvoidance
