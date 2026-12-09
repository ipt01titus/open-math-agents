import ChessGenevaPawnFrontier

namespace ChessGenevaMaterial
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessSparseCandidates

def weight : Kind → Int
  | .pawn => 1
  | .knight | .bishop => 3
  | .rook => 5
  | .queen => 9
  | .king => 0

def score (p : Position) : Int := (squares.map fun s =>
  match p.board s with
  | none => 0
  | some pc => if pc.color = .white then weight pc.kind else -weight pc.kind).sum

def count (p : Position) (c : Color) (k : Kind) :=
  (squares.filter (fun s => decide (p.board s = some ⟨c,k⟩))).length

def army (p : Position) (c : Color) :=
  [Kind.king,.queen,.rook,.bishop,.knight,.pawn].map (count p c)

def shape (queenTrade : Bool) (p : Position) : Bool :=
  if queenTrade then decide (army p .white = [1,0,2,2,2,8] ∧ army p .black = [1,0,2,2,2,7])
  else decide (army p .white = [1,1,2,2,2,8] ∧ army p .black = [1,1,2,2,2,6])

/-- Every legal Black reply to a legal White move leaves at least v material points. -/
def Reaches (p : Position) (w : Move) (v : Int) : Prop :=
  Legal p w ∧ ∀ b, Legal (play p w) b → v ≤ score (play (play p w) b)

/-- White attains v, and against each White move Black has an answer holding the score to v. -/
def Optimal (p : Position) (chosen : Move) (v : Int) : Prop :=
  Reaches p chosen v ∧ ∀ w, Legal p w → ∃ b, Legal (play p w) b ∧ score (play (play p w) b) ≤ v

structure Row where
  w : Move
  mid : Position
  b : Move

def rowOK (p : Position) (v : Int) (r : Row) : Bool :=
  ChessSafetyGraph.posEq (play p r.w) r.mid && decide (Legal r.mid r.b) &&
  decide (score (play r.mid r.b) ≤ v)

theorem upper {p : Position} {v : Int} {rows : List Row}
    (cover : allLegal p (fun w => rows.any (fun r => decide (r.w = w))) = true)
    (test : rows.all (rowOK p v) = true) :
    ∀ w, Legal p w → ∃ b, Legal (play p w) b ∧ score (play (play p w) b) ≤ v := by
  intro w lw
  obtain ⟨r, hr, hw⟩ := List.any_eq_true.mp ((allLegal_spec ..).mp cover w lw)
  have he : r.w = w := of_decide_eq_true hw
  subst w
  have ok := List.all_eq_true.mp test r hr
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [ChessSafetyGraph.posEq_sound ok.1.1]
  exact ⟨r.b,ok.1.2,ok.2⟩

theorem lower {p q : Position} {w : Move} {v : Int}
    (l : Legal p w) (eq : play p w = q)
    (test : allLegal q (fun b => !decide (Legal q b) || decide (v ≤ score (play q b))) = true) :
    Reaches p w v := by
  refine ⟨l,?_⟩
  rw [eq]
  intro b lb
  simpa [lb] using (allLegal_spec ..).mp test b lb

theorem afterShape {p q : Position} {w : Move} {trade : Bool}
    (eq : play p w = q)
    (test : allLegal q (fun b => !decide (Legal q b) || shape trade (play q b)) = true) :
    ∀ b, Legal (play p w) b → shape trade (play (play p w) b) = true := by
  rw [eq]
  intro b lb
  simpa [lb] using (allLegal_spec ..).mp test b lb

def strictRows (chosen : Move) (v : Int) (p : Position) (r : Row) : Bool :=
  decide (r.w = chosen) || (ChessSafetyGraph.posEq (play p r.w) r.mid &&
  decide (Legal r.mid r.b) && decide (score (play r.mid r.b) < v))

theorem only {p : Position} {chosen : Move} {v : Int} {rows : List Row}
    (cover : allLegal p (fun w => rows.any (fun r => decide (r.w = w))) = true)
    (test : rows.all (strictRows chosen v p) = true) :
    ∀ w, Reaches p w v → w = chosen := by
  intro w hw
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp ((allLegal_spec ..).mp cover w hw.1)
  have eq := of_decide_eq_true h
  subst w
  have ok := List.all_eq_true.mp test r hr
  simp only [strictRows,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with yes | bad
  · exact yes
  · have hb := hw.2 r.b
    rw [ChessSafetyGraph.posEq_sound bad.1.1] at hb
    exact (not_lt_of_ge (hb bad.1.2) bad.2).elim

end ChessGenevaMaterial
