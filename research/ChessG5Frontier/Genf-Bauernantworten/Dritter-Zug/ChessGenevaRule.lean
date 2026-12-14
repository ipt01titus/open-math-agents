import ChessGenevaTransfer
namespace ChessGenevaCover
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessPawnChain ChessGenevaKnights ChessGenevaPawns
set_option maxRecDepth 28000
set_option maxHeartbeats 250000000

/-- On the five exceptional paths the destination identifies the recapture. -/
def selectReply (d w : Move) := if w.dst = (5,6) then k else if w.dst = (3,6) then d else q

def correct (p : Position) (w : Move) : Bool :=
  let r := play p w
  decide (Legal r k ↔ w.dst = (5,6)) &&
  decide (Legal r q ↔ w.dst ≠ (5,6) ∧ w.dst ≠ (3,6)) &&
  d7.all (fun d => decide (Legal r d ↔ w.dst = (3,6)))

def testAt (p : Position) := allLegal p (correct p)
def rowAt (p : Position) (b u : Move) := testAt (play (play p u) b)
def c5 : Move := ⟨(2,6),(2,4),none⟩
def g5 : Move := ⟨(6,6),(6,4),none⟩

theorem only_legal {p : Position} {d w z : Move} (h : testAt p = true)
    (l : Legal p w) (hd : d ∈ d7) (hz : z ∈ ({k,d,q} : Finset Move)) :
    Legal (play p w) z ↔ z = selectReply d w := by
  have hw := (allLegal_spec ..).mp h w l
  simp only [correct,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨hk,hq⟩,all⟩ := hw
  have hD : Legal (play p w) d ↔ w.dst = (3,6) := of_decide_eq_true (List.all_eq_true.mp all _ hd)
  have ne : d ≠ k ∧ d ≠ q := by
    have cert : d7.all (fun x => decide (x ≠ k ∧ x ≠ q)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp cert _ hd)
  have nk : k ≠ q := by decide +kernel
  have disj : w.dst = (5,6) → w.dst ≠ (3,6) := by intro a; rw [a]; decide +kernel
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> unfold selectReply <;>
    split <;> try split
  all_goals grind

def Table (f : Fin 8) (d : Move) :=
  ∀ u, Legal opening.pos u → ∀ w, Legal (fastEnd opening f u).pos w →
    Safe .black ((line f u w).next (selectReply d w))

theorem table_iff {f : Fin 8} (checked : ∀ u, Legal opening.pos u →
    testAt (fastEnd opening f u).pos = true) {d : Move} (hd : d ∈ d7) :
    Cover f {k,d,q} ↔ Table f d := by
  constructor
  · intro c u lu w lw
    obtain ⟨b,hb,lb,s⟩ := c u lu w lw
    have eq := (only_legal (checked _ lu) lw hd hb).mp lb
    exact eq ▸ s
  · intro t u lu w lw
    have h : selectReply d w ∈ ({k,d,q} : Finset Move) := by
      unfold selectReply
      split
      · simp
      · split <;> simp
    exact ⟨_,h,(only_legal (checked _ lu) lw hd h).mpr rfl,t u lu w lw⟩

#print axioms only_legal
#print axioms table_iff
end ChessGenevaCover
