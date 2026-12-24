import Parries

/-! White's third move may be a capture, a noncapturing incursion or a
move outside the protected squares. No external search is needed. -/
namespace BlackFour
open OMA.S_wp_first_move_advantage_in_chess FirstCapture TwoCapture BlackH2
open ChessBoundedSearch
set_option maxHeartbeats 2400000

theorem answered {p : Position} {m r : Move} {n : Nat}
    (l : Legal (play p m) r) (more : Survives n (play (play p m) r)) :
    ¬ Checkmate (play p m) ∧ ((∃ s, Legal (play p m) s) →
      ∃ s, Legal (play p m) s ∧ Survives n (play (play p m) s)) :=
  ⟨fun mat => mat.2 ⟨r,l⟩,fun _ => ⟨r,l,more⟩⟩

private theorem last {p : Position} (h : ∀ m, Legal p m → ¬ Checkmate (play p m)) :
    Survives 1 p := by
  rw [Survives]
  intro m l
  refine ⟨h m l,?_⟩
  rintro ⟨r,lr⟩
  exact ⟨r,lr,trivial⟩

theorem from_state {p v i} (st : State .black v i p) (gate : gates .black v p) :
    Survives 1 p := by
  apply last
  intro m l
  by_cases n : inside .black m.dst
  · obtain ⟨h,openSq,_⟩ := TwoCapture.inbound st l n
    by_cases stop : stopped .black v i m.dst
    · exact TwoCapture.benign st l h stop.2.2
    have trig : trigger .black v i m.dst :=
      ⟨n,TwoCapture.noKing st l,openSq,fun late => gate.1 late m l,stop⟩
    obtain ⟨leg,_⟩ := TwoCapture.take h (table .black v i m.dst trig).1
    exact fun mat => mat.2 ⟨_,leg⟩
  · obtain ⟨_,fit⟩ := TwoCapture.outside st l n
    have turn : (play p m).turn = .black := congrArg Color.other st.turn
    obtain ⟨r,w,j,leg,_⟩ := quiet turn fit
    exact fun mat => mat.2 ⟨_,leg⟩

theorem finish {p m} (g : Screen p) (l : Legal p m)
    (h : Hit .black startBoard (play p m) m.dst)
    (unshut : ¬ shut .black startBoard m.dst) (full : startBoard m.dst ≠ none) :
    ¬ Checkmate (play p m) ∧ ((∃ s, Legal (play p m) s) →
      ∃ s, Legal (play p m) s ∧ Survives 1 (play (play p m) s)) := by
  obtain ⟨can,layout,king,all⟩ := board_cert m.dst h.here unshut full
  obtain ⟨lm,_,ep,fit,trace⟩ := Local.take (shell_ok .black 0 false) h can
  let q := play (play p m) ⟨firstFrom m.dst,m.dst,none⟩
  have w : Local.Ready .black (after m.dst) q :=
    ⟨congrArg Color.other h.turn,ep,fit,layout,king⟩
  refine answered lm (last ?_)
  intro r lr
  by_cases n : inside .black r.dst
  · obtain ⟨hit,openSq,_⟩ := Local.inbound w lr n
    rcases all _ n with crown | closed | harmless | ⟨risk,danger⟩ | reply
    · exact (Local.noKing w lr crown).elim
    · exact (openSq closed).elim
    · exact Local.benign w lr hit harmless
    · have old : p.board m.dst ≠ none := by
        rw [← (TwoCapture.init g.1).fit.eq _ h.here]
        exact full
      exact (no_pair g l old risk (q := q) w.turn (zone layout w.fit.eq) trace lr danger).elim
    · obtain ⟨take,_⟩ := Local.take layout hit reply
      exact fun mat => mat.2 ⟨_,take⟩
  · obtain ⟨_,fits⟩ := Local.outside w lr n
    have noc := TwoCapture.safe (one layout fits) (zone layout fits.eq)
      (blocked_congr fits.eq layout.2.2)
    have turn : (play q r).turn = .black := congrArg Color.other w.turn
    intro mate
    have check := mate.1
    change InCheck (play q r).board (play q r).turn at check
    rw [turn] at check
    exact noc check

theorem two_more {p} (g : Screen p) : Survives 2 p := by
  have st := TwoCapture.init g.1
  have gate : gates .black 0 p :=
    ⟨fun h => by contradiction,fun _ m l land r lr => noD g.1 g.2.1 l land lr⟩
  rw [Survives]
  intro m l
  by_cases n : inside .black m.dst
  · obtain ⟨h,u,_⟩ := TwoCapture.inbound st l n
    by_cases full : startBoard m.dst ≠ none
    · exact finish g l h u full
    have trig : trigger .black 0 false m.dst :=
      ⟨n,noKing st l,u,fun late => by contradiction,fun stop => full stop.2.1⟩
    have how := table _ _ _ _ trig
    obtain ⟨lm,_⟩ := TwoCapture.take h how.1
    obtain ⟨_,next,guarded⟩ :=
      TwoCapture.advance st gate l h how.1 (how.2 rfl (Classical.byContradiction full))
    exact answered lm (from_state next guarded)
  · obtain ⟨_,fit⟩ := TwoCapture.outside st l n
    have turn : (play p m).turn = .black := congrArg Color.other st.turn
    obtain ⟨r,w,j,leg,_,_,state,late,nz⟩ := quiet turn fit
    exact answered leg (from_state state ⟨fun e => (late e).elim,fun e => (nz e).elim⟩)

#print axioms two_more
end BlackFour
