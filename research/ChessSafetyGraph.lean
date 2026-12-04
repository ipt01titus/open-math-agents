import ChessSparseCandidates

/-! A position-only certificate for a finite acyclic chess strategy. Each defender
node supplies a legal move, and each opponent node covers all legal replies.
An edge either names a previously proved position or leaves the opponent with
a bare king. Termination and draw claims retain the actual game's history. -/
namespace ChessSafetyGraph
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch
open ChessBareKing ChessMoveDecisions ChessExecutable

def Safe (c : Color) (p : Position) : Prop :=
  ∀ g : Game, g.pos = p → Guarantees c (nonloss c) g

structure Edge where
  move : Move
  target : Option Position

def Target (c : Color) : Option Position → Prop
  | none => True
  | some p => Safe c p

inductive Known (c : Color) : List Edge → Prop where
  | nil : Known c []
  | cons {e es} : Target c e.target → Known c es → Known c (e :: es)

private theorem known_mem {c : Color} {es : List Edge} (h : Known c es) {e : Edge}
    (mem : e ∈ es) : Target c e.target := by
  induction h with
  | nil => cases mem
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact head
    · exact ih rest

def posEq (p q : Position) : Bool :=
  decide (p.turn = q.turn ∧ p.enPassant = q.enPassant ∧
    p.castleShort .white = q.castleShort .white ∧ p.castleShort .black = q.castleShort .black ∧
    p.castleLong .white = q.castleLong .white ∧ p.castleLong .black = q.castleLong .black) &&
  squares.all (fun s => decide (p.board s = q.board s))

theorem posEq_sound {p q : Position} (h : posEq p q = true) : p = q := by
  obtain ⟨header,squaresEq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨turn,ep,sw,sb,lw,lb⟩ := of_decide_eq_true header
  have covers : ∀ s : Square, s ∈ squares := by decide
  have board := funext (fun s => of_decide_eq_true (List.all_eq_true.mp squaresEq s (covers s)))
  have sh : p.castleShort = q.castleShort := funext (fun c => by cases c <;> assumption)
  have lo : p.castleLong = q.castleLong := funext (fun c => by cases c <;> assumption)
  cases p; cases q; congr

private def moveEq (m n : Move) : Bool :=
  decide (m.src = n.src ∧ m.dst = n.dst ∧ m.promotion = n.promotion)

private theorem moveEq_sound {m n : Move} (ok : moveEq m n = true) : m = n := by
  obtain ⟨s,t,p⟩ := of_decide_eq_true ok
  cases m; cases n; congr

def edgeOK (c : Color) (p : Position) (e : Edge) : Bool :=
  match e.target with
  | none => bareTest c.other (play p e.move).board
  | some q => posEq (play p e.move) q

/-- At opponent nodes each listed edge is checked once, and the geometric
candidate generator searches for a missing legal reply. -/
def row (c : Color) (p : Position) (es : List Edge) : Bool :=
  if p.turn = c then
    es.any (fun e => decide (Legal p e.move) && edgeOK c p e)
  else
    es.all (fun e => edgeOK c p e) &&
      ChessSparseCandidates.allLegal p (fun m => es.any (fun e => moveEq m e.move))

private theorem child {c : Color} {g : Game} (e : Edge)
    (legal : Legal g.pos e.move) (checked : edgeOK c g.pos e = true)
    (safe : Target c e.target) : Guarantees c (nonloss c) (g.next e.move) := by
  cases e with
  | mk m target =>
    cases target with
    | none => exact checked_successor legal c checked
    | some q => exact safe _ (posEq_sound checked)

private theorem terminal_ok {g : Game} {c : Color} (safe : Checkmate g.pos → g.pos.turn ≠ c)
    {o : Outcome} (e : Ended g o) : nonloss c o := by
  rcases e with ⟨mate,rfl⟩ | ⟨_,rfl,_⟩
  · have ne := safe mate
    cases t : g.pos.turn <;> cases c <;> simp_all [nonloss,winOf,Color.other]
  · cases c <;> simp [nonloss,winOf,Color.other]

theorem node_sound {c : Color} {p : Position} {es : List Edge}
    (yes : row c p es = true) (next : Known c es) : Safe c p := by
  rintro g rfl
  by_cases turn : g.pos.turn = c
  · rw [row,if_pos turn] at yes
    obtain ⟨e,mem,ok⟩ := List.any_eq_true.mp yes
    obtain ⟨leg,check⟩ := Bool.and_eq_true_iff.mp ok
    have hm := of_decide_eq_true leg
    by_cases done : ∃ o, Ended g o
    · obtain ⟨o,finished⟩ := done
      exact .ended finished (terminal_ok (fun h => (h.2 ⟨e.move,hm⟩).elim) finished)
    · exact .move e.move (fun o h => done ⟨o,h⟩) turn hm (child e hm check (known_mem next mem))
  · rw [row,if_neg turn] at yes
    obtain ⟨links,coverage⟩ := Bool.and_eq_true_iff.mp yes
    by_cases done : ∃ o, Ended g o
    · obtain ⟨o,finished⟩ := done
      exact .ended finished (terminal_ok (fun _ => turn) finished)
    · apply Guarantees.reply (fun o h => done ⟨o,h⟩) turn
      · intro _
        cases c <;> simp [nonloss,winOf,Color.other]
      · intro m hm
        have listed := (ChessSparseCandidates.allLegal_spec _ _).mp coverage m hm
        obtain ⟨e,mem,identical⟩ := List.any_eq_true.mp listed
        obtain rfl := moveEq_sound identical
        exact child e hm (List.all_eq_true.mp links e mem) (known_mem next mem)

#print axioms node_sound
end ChessSafetyGraph
