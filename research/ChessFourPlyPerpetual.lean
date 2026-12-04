import OMAStatements.S_wp_first_move_advantage_in_chess

/-! A four-ply perpetual check with forced replies yields an exact draw
in at most eight plies, regardless of earlier positions and the quiet clock. -/
namespace ChessFourPlyPerpetual
open OMA.S_wp_first_move_advantage_in_chess

/-- An outcome certificate that also bounds the moves before the draw or its claim. -/
inductive DrawWithin (c : Color) : Nat → Game → Prop where
  | ended {n g} : Ended g .draw → DrawWithin c n g
  | claim {n g} : (∀ o, ¬ Ended g o) → g.pos.turn = c → CanClaimDraw g → DrawWithin c n g
  | own {n g} (m : Move) : (∀ o, ¬ Ended g o) → g.pos.turn = c → Legal g.pos m →
      DrawWithin c n (g.next m) → DrawWithin c (n+1) g
  | reply {n g} : (∀ o, ¬ Ended g o) → g.pos.turn ≠ c →
      (∀ m, Legal g.pos m → DrawWithin c n (g.next m)) → DrawWithin c (n+1) g

theorem DrawWithin.sound {n g c} (h : DrawWithin c n g) : Guarantees c (fun o => o = .draw) g := by
  induction h with
  | ended e => exact .ended e rfl
  | claim l t a => exact .claim l t a rfl
  | own m l t hm _ ih => exact .move m l t hm ih
  | reply l t _ ih => exact .reply l t (fun _ => rfl) ih

private theorem terminal_draw {g : Game} {m : Move} (hm : Legal g.pos m)
    (e : ∃ o, Ended g o) : Ended g .draw := by
  obtain ⟨o,he⟩ := e
  rcases he with ⟨mate,_⟩ | ⟨nm,rfl,how⟩
  · exact (mate.2 ⟨m,hm⟩).elim
  · exact .inr ⟨nm,rfl,how⟩

private theorem own {g c n m} (t : g.pos.turn = c) (hm : Legal g.pos m)
    (h : DrawWithin c n (g.next m)) : DrawWithin c (n+1) g := by
  by_cases e : ∃ o, Ended g o
  · exact .ended (terminal_draw hm e)
  · exact .own m (fun o ho => e ⟨o,ho⟩) t hm h

private theorem forced {g c n m} (t : g.pos.turn ≠ c) (hm : Legal g.pos m)
    (only : ∀ a, Legal g.pos a → a = m) (h : DrawWithin c n (g.next m)) :
    DrawWithin c (n+1) g := by
  by_cases e : ∃ o, Ended g o
  · exact .ended (terminal_draw hm e)
  · exact .reply (fun o ho => e ⟨o,ho⟩) t (fun a ha => (only a ha) ▸ h)

structure Cycle (c : Color) where
  p : Position
  q : Position
  r : Position
  s : Position
  a : Move
  b : Move
  d : Move
  e : Move
  t₁ : p.turn = c
  t₂ : q.turn ≠ c
  t₃ : r.turn = c
  t₄ : s.turn ≠ c
  l₁ : Legal p a
  l₂ : Legal q b
  l₃ : Legal r d
  l₄ : Legal s e
  h₁ : play p a = q
  h₂ : play q b = r
  h₃ : play r d = s
  h₄ : play s e = p
  only₂ : ∀ a', Legal q a' → a' = b
  only₄ : ∀ a', Legal s a' → a' = e

def Cycle.lap {c} (w : Cycle c) (g : Game) := (((g.next w.a).next w.b).next w.d).next w.e

theorem Cycle.endPos {c} (w : Cycle c) {g : Game} (start : g.pos = w.p) :
    (w.lap g).pos = w.p := by simp [Cycle.lap,Game.next,start,w.h₁,w.h₂,w.h₃,w.h₄]

theorem Cycle.past {c} (w : Cycle c) {g : Game} (start : g.pos = w.p) :
    (w.lap g).earlier = w.s :: w.r :: w.q :: w.p :: g.earlier := by
  simp [Cycle.lap,Game.next,start,w.h₁,w.h₂,w.h₃]

private theorem lap_back {c n} (w : Cycle c) {g : Game} (start : g.pos = w.p)
    (h : DrawWithin c n (w.lap g)) : DrawWithin c (n+4) g := by
  have q : (g.next w.a).pos = w.q := by simp [Game.next,start,w.h₁]
  have r : ((g.next w.a).next w.b).pos = w.r := by change play (g.next w.a).pos _ = _; rw [q,w.h₂]
  have s : (((g.next w.a).next w.b).next w.d).pos = w.s := by
    change play ((g.next w.a).next w.b).pos _ = _; rw [r,w.h₃]
  apply own (start ▸ w.t₁) (start ▸ w.l₁)
  apply forced (q ▸ w.t₂) (q ▸ w.l₂) (q ▸ w.only₂)
  apply own (r ▸ w.t₃) (r ▸ w.l₃)
  exact forced (s ▸ w.t₄) (s ▸ w.l₄) (s ▸ w.only₄) h

theorem Cycle.repeats {c} (w : Cycle c) {g : Game} (start : g.pos = w.p) :
    Repeated 3 (w.lap (w.lap g)) := by
  let z := w.lap (w.lap g)
  have pz : z.pos = w.p := w.endPos (w.endPos start)
  have past := w.past (w.endPos start)
  rw [w.past start] at past
  change Repeated 3 z
  refine ⟨[w.p,w.p,w.p],?_,rfl,?_⟩
  · change [w.p,w.p,w.p].Sublist (z.pos :: (w.lap (w.lap g)).earlier)
    rw [pz,past]
    exact .cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (List.nil_sublist _)))))))))
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hx
    rw [hx,pz]
    exact ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩

theorem Cycle.drawWithinEight {c} (w : Cycle c) {g : Game} (start : g.pos = w.p) :
    DrawWithin c 8 g := by
  apply lap_back (n := 4) w start
  apply lap_back (n := 0) w (w.endPos start)
  have pos := w.endPos (w.endPos start)
  by_cases e : ∃ o, Ended (w.lap (w.lap g)) o
  · exact .ended (terminal_draw (pos ▸ w.l₁) e)
  · exact .claim (fun o ho => e ⟨o,ho⟩) (pos ▸ w.t₁) (.inl (w.repeats start))

#print axioms Cycle.drawWithinEight
#print axioms DrawWithin.sound
end ChessFourPlyPerpetual
