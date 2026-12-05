import ChessTacticalTree

namespace ChessTacticalClaims
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree ChessMoveDecisions ChessExecutable
open ChessCheckingMate ChessSparseCandidates ChessSafetyGraph ChessReachableHistory

def digit : Option Piece → Nat
  | none => 0
  | some ⟨col,k⟩ =>
    (if col = .white then 0 else 6) + (match k with
    | .king => 1 | .queen => 2 | .rook => 3 | .bishop => 4 | .knight => 5 | .pawn => 6)

def tag (ss : List Square) (p : Position) : Nat :=
  ss.foldl (fun x s => 16*x+digit (p.board s)) (if p.turn = .white then 0 else 1)

theorem tag_same (ss : List Square) {p q : Position} (h : Same p q) : tag ss p = tag ss q := by
  simp only [tag,h.1,h.2.1]

private theorem upper (ss : List Square) (p : Position) (xs : List Position) :
    visits p xs ≤ (xs.map (tag ss)).count (tag ss p) := by
  induction xs with
  | nil => simp [visits]
  | cons q qs ih =>
    rw [visits_cons,List.map_cons,List.count_cons]
    by_cases h : Same p q
    · rw [tag_same ss h] at ih ⊢
      simp [h]; omega
    · simp only [h,if_false,zero_add]; split <;> omega

theorem noRep {ss : List Square} {g : Game} {n : Nat}
    (few : (g.earlier.map (tag ss)).count (tag ss g.pos) + 1 < n) : ¬ Repeated n g := by
  intro hit
  have v := (repeated_count g n).mp hit
  have u := upper ss g.pos (g.pos::g.earlier)
  simp only [List.map_cons,List.count_cons_self] at u
  omega

def rights (ss : List Square) (c : Color) : Nat → Position → List Nat → Plan → Bool
  | _,_,_,.mate => true
  | 0,_,_,.row _ => false
  | _+1,_,_,.row [] => false
  | n+1,p,ks,.row (a :: rest) =>
    let k := tag ss p
    let hist := k :: ks
    let next := fun (e : Move × Position × Plan) => rights ss c n e.2.1 hist e.2.2
    if p.turn = c then decide (ks.count k < 4) && next a
    else decide (ks.count k < 2) && (a::rest).all (fun e =>
      decide (hist.count (tag ss e.2.1) < 2) && next e)

theorem win {ss c} (n : Nat) (g : Game) (plan : Plan)
    (board : check c n g.pos plan = true)
    (claims : rights ss c n g.pos (g.earlier.map (tag ss)) plan = true)
    (early : g.clock+n < 99) : Guarantees c (fun o => o = winOf c) g := by
  have terminal (p : Position) (k : Nat) (pass : check c k p .mate = true) :
      ∀ x : Game, x.pos = p → Guarantees c (fun o => o = winOf c) x := by
    rintro x rfl
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at pass
    have mat : Checkmate x.pos := ⟨pass.1.2,fun ⟨m,l⟩ => Bool.noConfusion ((allLegal_spec ..).mp pass.2 m l)⟩
    apply Guarantees.ended (.inl ⟨mat,rfl⟩)
    have ne := pass.1.1
    cases t : x.pos.turn <;> cases c <;> simp_all [Color.other]
  induction n generalizing g plan with
  | zero =>
    cases plan with
    | mate => exact terminal _ _ board g rfl
    | row => contradiction
  | succ n ih =>
    cases plan with
    | mate => exact terminal _ _ board g rfl
    | row es =>
      cases es with
      | nil => contradiction
      | cons a rest =>
        have nd := possible (sound c _ _ _ board)
        simp only [check,Bool.and_eq_true,decide_eq_true_eq] at board
        have l := board.1
        have inc (m : Move) : (g.next m).clock ≤ g.clock+1 := by
          change (if _ then 0 else g.clock+1) ≤ g.clock+1
          split <;> simp
        have child (e : Move × Position × Plan)
            (eq : posEq (play g.pos e.1) e.2.1 = true)
            (act : check c n e.2.1 e.2.2 = true)
            (ok : rights ss c n e.2.1 (tag ss g.pos :: g.earlier.map (tag ss)) e.2.2 = true) :
            Guarantees c (fun o => o = winOf c) (g.next e.1) := by
          have same : (g.next e.1).pos = e.2.1 := posEq_sound eq
          apply ih (g := g.next e.1) (plan := e.2.2)
          · rwa [same]
          · change rights ss c n (g.next e.1).pos (tag ss g.pos :: g.earlier.map (tag ss)) e.2.2 = true
            rwa [same]
          · have := inc e.1; omega
        by_cases turn : g.pos.turn = c
        · rw [if_pos turn] at board
          simp only [rights,if_pos turn,Bool.and_eq_true,decide_eq_true_eq] at claims
          obtain ⟨eq,act⟩ := Bool.and_eq_true_iff.mp board.2
          have few := claims.1
          have five : ¬ Repeated 5 g := noRep (ss := ss) (by omega)
          exact .move a.1 (ChessGuardedLine.live_of l (fun d => d nd) five (by omega))
            turn l (child a eq act claims.2)
        · rw [if_neg turn] at board
          simp only [rights,if_neg turn,Bool.and_eq_true,decide_eq_true_eq] at claims
          obtain ⟨edges,all⟩ := Bool.and_eq_true_iff.mp board.2
          have follow (m : Move) (hm : Legal g.pos m) :
              ¬ Repeated 3 (g.next m) ∧ Guarantees c (fun o => o = winOf c) (g.next m) := by
            obtain ⟨e,mem,eq⟩ := List.any_eq_true.mp ((allLegal_spec ..).mp all m hm)
            obtain rfl := of_decide_eq_true eq
            obtain ⟨same,act⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp edges e mem)
            obtain ⟨few,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp claims.2 e mem)
            refine ⟨noRep (ss := ss) ?_,child e same act ok⟩
            change (tag ss g.pos :: g.earlier.map (tag ss)).count (tag ss (play g.pos e.1)) + 1 < 3
            rw [posEq_sound same]
            have := of_decide_eq_true few; omega
          have few := claims.1
          have five : ¬ Repeated 5 g := noRep (ss := ss) (by omega)
          have three : ¬ Repeated 3 g := noRep (ss := ss) (by omega)
          apply Guarantees.reply (ChessGuardedLine.live_of l (fun d => d nd) five (by omega)) turn
          · rintro (rep | late | ⟨m,hm,rep|late⟩)
            · exact (three rep).elim
            · omega
            · exact ((follow m hm).1 rep).elim
            · have := inc m; omega
          · exact fun m hm => (follow m hm).2

#print axioms tag_same
#print axioms noRep
#print axioms win
end ChessTacticalClaims
