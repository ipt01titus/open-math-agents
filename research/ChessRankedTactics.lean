import ChessTacticalTree
import ChessClockRepetition

namespace ChessRankedTactics
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree ChessMoveDecisions ChessExecutable
open ChessSparseCandidates ChessSafetyGraph

theorem weaken {c n p} (h : Forced c n p) {k : Nat} (le : n ≤ k) : Forced c k p := by
  induction h generalizing k with
  | mate t m => exact .mate t m
  | pick m t l _ ih =>
    cases k with
    | zero => omega
    | succ k => exact .pick m t l (ih (by omega))
  | cover a t l _ ih =>
    cases k with
    | zero => omega
    | succ k => exact .cover a t l (fun m hm => ih m hm (by omega))

def hits (b : Board) (c : Color) (king attacker : Square) : Bool :=
  match b attacker with
  | none => false
  | some pc => decide (b king = some ⟨c,.king⟩ ∧ pc.color = c.other ∧ Reaches b pc attacker king)

theorem checks {b c k a} (yes : hits b c k a = true) : InCheck b c := by
  unfold hits at yes
  split at yes
  · contradiction
  · rename_i pc eq
    obtain ⟨king,col,reach⟩ := of_decide_eq_true yes
    exact ⟨k,king,a,pc,eq,col,reach⟩

abbrev Edge := Move × Nat
structure Row where
  p : Position
  depth : Nat
  king : Square
  attacker : Square
  edges : List Edge

def coversAll (r : Row) : Bool := (ChessSparseCandidates.candidates r.p).all fun m =>
  !decide (PseudoLegal r.p m) || r.edges.any (fun e => decide (e.1 = m)) ||
  hits (play r.p m).board r.p.turn (if m.src = r.king then m.dst else r.king) r.attacker ||
  decide (InCheck (play r.p m).board r.p.turn)

theorem coverage {r : Row} (yes : coversAll r = true) {m : Move} (hm : Legal r.p m) :
    ∃ e ∈ r.edges, e.1 = m := by
  have v := List.all_eq_true.mp yes m (ChessSparseCandidates.covers hm)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq] at v
  rcases v with ((pseudo | hit) | witness) | chk
  · exact (pseudo hm.1).elim
  · simpa only [List.any_eq_true,decide_eq_true_eq] using hit
  · exact (hm.2 (checks witness)).elim
  · exact (hm.2 chk).elim

def rowOK (tab : Nat → Row) (N : Nat) (r : Row) : Bool :=
  let edge := fun (e : Edge) =>
    decide (e.2 < N ∧ (tab e.2).depth < r.depth) && posEq (play r.p e.1) (tab e.2).p
  match r.edges with
  | [] => decide (r.p.turn = .white) && hits r.p.board r.p.turn r.king r.attacker && coversAll r
  | a :: xs => decide (Legal r.p a.1) &&
    (if r.p.turn = .black then edge a else (a::xs).all edge && coversAll r)

theorem sound {tab N} (valid : ∀ i, i < N → rowOK tab N (tab i) = true) (i : Nat) (bound : i < N) :
    Forced .black (tab i).depth (tab i).p := by
  generalize eq : (tab i).depth = n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have ok := valid i bound
    let r := tab i
    change rowOK tab N r = true at ok
    cases es : r.edges with
    | nil =>
      simp only [rowOK,es,Bool.and_eq_true,decide_eq_true_eq] at ok
      apply Forced.mate (by change r.p.turn ≠ .black; rw [ok.1.1]; decide)
      refine ⟨checks ok.1.2,?_⟩
      rintro ⟨m,l⟩
      obtain ⟨e,mem,_⟩ := coverage ok.2 l
      rw [es] at mem; contradiction
    | cons a xs =>
      simp only [rowOK,es,Bool.and_eq_true,decide_eq_true_eq] at ok
      let edge := fun (e : Edge) =>
        decide (e.2 < N ∧ (tab e.2).depth < r.depth) && posEq (play r.p e.1) (tab e.2).p
      have child (e : Edge) (yes : edge e = true) :
          0 < n ∧ Forced .black (n-1) (play r.p e.1) := by
        obtain ⟨less,pe⟩ := Bool.and_eq_true_iff.mp yes
        obtain ⟨validI,lt⟩ := of_decide_eq_true less
        change (tab e.2).depth < (tab i).depth at lt
        rw [eq] at lt
        refine ⟨by omega,?_⟩
        rw [posEq_sound pe]
        exact weaken (ih _ lt e.2 validI rfl) (by omega)
      by_cases turn : r.p.turn = .black
      · rw [if_pos turn] at ok
        obtain ⟨pos,act⟩ := child a ok.2
        have h := Forced.pick a.1 turn ok.1 act
        exact (show n-1+1 = n by omega) ▸ h
      · rw [if_neg turn] at ok
        obtain ⟨edges,all⟩ := Bool.and_eq_true_iff.mp ok.2
        have pos := (child a (List.all_eq_true.mp edges a (by simp))).1
        have h := Forced.cover a.1 turn ok.1 (n := n-1) (fun m hm => by
          obtain ⟨e,mem,eqm⟩ := coverage all hm
          rw [es] at mem
          rw [← eqm]; exact (child e (List.all_eq_true.mp edges e mem)).2)
        exact (show n-1+1 = n by omega) ▸ h

private theorem next_le (p : Position) (m : Move) (k : Nat) : ChessClockAttack.nextClock p m k ≤ k+1 := by
  unfold ChessClockAttack.nextClock; split <;> simp

private theorem white {c : Color} (h : c ≠ .black) : c = .white := by cases c <;> simp_all

theorem attack {n p} (h : Forced .black n p) (k : Nat) (early : k+n < 100) : ChessClockAttack.Attack .white p k := by
  induction h generalizing k with
  | mate t mat => exact .mate (white t) mat
  | @pick node _ m t l _ ih =>
    exact .own m (by rw [t]; decide) (by omega) l (ih _ (by have := next_le node m k; omega))
  | cover a t l _ ih =>
    rename_i node _ _
    apply ChessClockAttack.Attack.reply (white t) ⟨a,l⟩ (by omega)
    · intro m _; have := next_le node m k; omega
    · intro m hm; exact ih m hm _ (by have := next_le node m k; omega)

theorem freshWin {p n} (h : Forced .black n p) (early : n < 100) :
    Guarantees .black (fun o => o = .blackWins) (⟨p,0,[]⟩ : Game) :=
  ChessClockRepetition.fresh_win .white p (attack h 0 (by omega))

#print axioms sound
#print axioms freshWin
end ChessRankedTactics
