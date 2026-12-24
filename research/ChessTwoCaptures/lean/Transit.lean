import Quiet
import Response
import Take
import Start

/-! Two exceptional opening conditions. The first is only used on the
third defensive move, the second on the next move after d2xe3. -/
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess FirstCapture

def protectD (d : Color) (p : Position) :=
  ∀ r, Legal p r → r.dst ≠ home d 3

def gates (d : Color) (v : Mode) (p : Position) :=
  (v = 13 → protectD d p) ∧
  (v = 0 → ∀ m, Legal p m → m.dst = third d 4 →
    protectD d (play (play p m) ⟨row d 3,third d 4,none⟩))

variable {d : Color} {v w : Mode} {i j : Bool} {p : Position} {m : Move}
    {a : Square} {k : Kind}

theorem advance (st : State d v i p) (g : gates d v p)
    (l : Legal p m) (h : Hit d (shell d v i) (play p m) m.dst)
    (c : canTake d (shell d v i) m.dst a k)
    (r : goesOn d v i m.dst a k w j) :
    let q := play (play p m) ⟨a,m.dst,none⟩
    firstPhase w = false ∧ State d w j q ∧ gates d w q := by
  obtain ⟨_,_,ep,fit,trace⟩ := TwoCapture.take h c
  obtain ⟨ph,prior,shield,e⟩ := r
  have nz : w ≠ 0 := by intro z; rw [z] at ph; contradiction
  refine ⟨ph,⟨congrArg Color.other h.turn,ep,
    ⟨fun x n => (e x n).trans (fit.eq x n),fit.remote⟩,fun z => (nz z).elim,?_⟩,
    ?_,fun z => (nz z).elim⟩
  · intro exp x danger en
    obtain ⟨pre,land⟩ := prior exp
    exact stranded st.turn st.ep l (st.sparse pre) land x danger (trace x en)
  · intro late
    obtain ⟨pre,land,src⟩ := shield late
    rw [src,land]
    exact g.2 pre m l land
end TwoCapture

namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess FirstCapture

def extra (v : Mode) : Nat := if firstPhase v then 1 else 0

def CanGo (d : Color) (g : Game) :=
  ∀ r w j, Legal g.pos r → (∀ o, ¬ Ended g o) →
    State d w j (play g.pos r) → gates d w (play g.pos r) →
    stages d (extra w + 1) (g.next r)

theorem ownStep {d : Color} {g : Game} {n : Nat} {m : Move}
    (t : g.pos.turn = d) (l : Legal g.pos m)
    (win : (∀ o, ¬ Ended g o) →
      stages d (if capture g.pos m then n else n+1) (g.next m)) :
    stages d (n+1) g := by
  by_cases live : ∀ o, ¬ Ended g o
  · have x := win live
    apply stage_move t l
    · intro c; rwa [if_pos c] at x
    · intro q; rwa [if_neg q] at x
  · push Not at live
    obtain ⟨o,e⟩ := live
    rw [stages]
    apply Through.ended e
    rcases e with ⟨mat,_⟩|⟨_,rfl,_⟩
    · exact (mat.2 ⟨m,l⟩).elim
    · exact draw d

theorem otherStep {d : Color} {g : Game} {n : Nat} (t : g.pos.turn ≠ d)
    (win : ∀ m, Legal g.pos m → (∀ o, ¬ Ended g o) →
      stages d (if capture g.pos m then n else n+1) (g.next m)) :
    stages d (n+1) g := by
  by_cases live : ∀ o, ¬ Ended g o
  · apply stage_reply t
    · intro m l c; simpa only [if_pos c] using win m l live
    · intro m l c; simpa only [if_neg c] using win m l live
  · push Not at live
    obtain ⟨o,e⟩ := live
    rw [stages]
    apply Through.ended e
    rcases e with ⟨_,rfl⟩|⟨_,rfl,_⟩
    · rw [opposite t,opp2]
      cases d <;> simp [ChessBoundedSearch.nonloss,winOf,Color.other]
    · exact draw d

end TwoCapture
