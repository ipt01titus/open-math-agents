import ChessRankedTactics

namespace ChessQuickPlan
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree ChessMoveDecisions ChessExecutable
open ChessRankedTactics ChessSparseCandidates ChessSafetyGraph

private def info (p : Position) (xs : List (Move × Position × Plan)) : Row :=
  let king := (squares.find? (fun s => decide (p.board s = some ⟨p.turn,.king⟩))).getD (0,0)
  let attacker := (squares.find? (fun a => hits p.board p.turn king a)).getD king
  ⟨p,0,king,attacker,xs.map (fun e => (e.1,0))⟩

private theorem coversInfo (p : Position) (es : List (Move × Position × Plan))
    (ok : coversAll (info p es) = true) {m : Move} (hm : Legal p m) :
    es.any (fun e => decide (e.1 = m)) = true := by
  obtain ⟨e,mem,eq⟩ := coverage ok hm
  change e ∈ es.map _ at mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  exact List.any_eq_true.mpr ⟨v,hv,decide_eq_true eq⟩

def quick (c : Color) : Nat → Position → Plan → Bool
  | _,p,.mate =>
    let r := info p []
    decide (p.turn ≠ c) && hits p.board p.turn r.king r.attacker && coversAll r
  | 0,_,.row _ => false
  | _+1,_,.row [] => false
  | n+1,p,.row (a :: rest) =>
    let edge := fun (e : Move × Position × Plan) => posEq (play p e.1) e.2.1 && quick c n e.2.1 e.2.2
    decide (Legal p a.1) && (if p.turn = c then edge a else
      (a :: rest).all edge && coversAll (info p (a::rest)))

private theorem terminal (c : Color) (n : Nat) (p : Position) (ok : quick c n p .mate = true) :
    check c n p .mate = true := by
  simp only [quick,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨ok.1.1,checks ok.1.2⟩,(allLegal_spec ..).mpr (fun m hm => coversInfo p [] ok.2 hm)⟩

theorem certified (c : Color) (n : Nat) (p : Position) (plan : Plan)
    (ok : quick c n p plan = true) : check c n p plan = true := by
  induction n generalizing p plan with
  | zero =>
    cases plan with
    | mate => exact terminal c _ p ok
    | row => contradiction
  | succ n ih =>
    cases plan with
    | mate => exact terminal c _ p ok
    | row es =>
      cases es with
      | nil => contradiction
      | cons a rest =>
        simp only [quick,Bool.and_eq_true,decide_eq_true_eq] at ok
        simp only [check,Bool.and_eq_true,decide_eq_true_eq]
        refine ⟨ok.1,?_⟩
        by_cases turn : p.turn = c
        · rw [if_pos turn] at ok ⊢
          obtain ⟨eq,ch⟩ := Bool.and_eq_true_iff.mp ok.2
          exact Bool.and_eq_true_iff.mpr ⟨eq,ih _ _ ch⟩
        · rw [if_neg turn] at ok ⊢
          obtain ⟨edges,all⟩ := Bool.and_eq_true_iff.mp ok.2
          apply Bool.and_eq_true_iff.mpr
          refine ⟨List.all_eq_true.mpr ?_, (allLegal_spec ..).mpr (fun m hm => coversInfo p _ all hm)⟩
          intro e mem
          obtain ⟨eq,ch⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp edges e mem)
          exact Bool.and_eq_true_iff.mpr ⟨eq,ih _ _ ch⟩
#print axioms certified
end ChessQuickPlan
