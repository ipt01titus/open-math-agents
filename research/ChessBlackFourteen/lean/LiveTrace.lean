import Rules

/-! A legal route to mate whose positions have distinct projected keys and
whose halfmove clock stays below 100 has neither an early terminal state
nor a draw claim (including a claim with an announced move). -/
namespace ChessB7Live
open ChessB7Rules

def route (p : Position) : List Move → Prop
  | [] => p.turn = .black ∧ Checkmate p
  | m::ms => Legal p m ∧ route (play p m) ms

theorem route_mate {p : Position} {ms : List Move} (h : route p ms) :
    ∃ q, Reach p q ∧ Checkmate q := by
  induction ms generalizing p with
  | nil => exact ⟨p,Reach.refl p,h.2⟩
  | cons m ms ih =>
    obtain ⟨q,hq,hm⟩ := ih h.2
    exact ⟨q,Reach.head ⟨m,h.1,rfl⟩ hq,hm⟩

def trace (p : Position) : List Move → List Position
  | [] => [p]
  | m::ms => p :: trace (play p m) ms

def history (g : Game) : List Position := g.pos :: g.earlier

theorem trace_history (g : Game) (ms : List Move) :
    history (ms.foldl Game.next g) = (trace g.pos ms).reverse ++ g.earlier := by
  induction ms generalizing g with
  | nil => simp [history,trace]
  | cons m ms ih =>
    rw [List.foldl_cons,ih]
    simp [trace, Game.next, List.reverse_cons,List.append_assoc]

theorem history_extension (g : Game) (ms : List Move) :
    (history g).Sublist (history (ms.foldl Game.next g)) := by
  induction ms generalizing g with
  | nil => exact List.Sublist.refl _
  | cons m ms ih =>
    exact (List.sublist_cons_self (play g.pos m) (history g)).trans (ih (g.next m))

theorem clock_le (g : Game) (m : Move) : (g.next m).clock ≤ g.clock + 1 := by
  simp only [Game.next]
  split <;> omega

theorem filter_one {α : Type} [DecidableEq α] (a : α) (l : List α)
    (hn : l.Nodup) : (l.filter (fun b => decide (b = a))).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hnot,hl⟩ := List.nodup_cons.mp hn
    by_cases h : b = a
    · subst b
      have hh : l.filter (fun b => decide (b = a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq h
        have hqa := of_decide_eq_true h
        exact hnot (hqa ▸ hq)
      simp [hh]
    · simpa [List.filter_cons,h] using ih hl

theorem repeated_le {α : Type} [DecidableEq α] (key : Position → α)
    (hsame : ∀ {p q}, Same p q → key p = key q)
    (g : Game) (n : Nat) (h : Repeated n g) :
    n ≤ ((history g).map key |>.filter (fun b => decide (b = key g.pos))).length := by
  obtain ⟨l,hsub,hlen,hs⟩ := h
  have hh : (l.map key).filter (fun b => decide (b = key g.pos)) = l.map key := by
    apply List.filter_eq_self.mpr
    intro b hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    exact decide_eq_true (hsame (hs q hq)).symm
  have hf := (hsub.map key).filter (fun b => decide (b = key g.pos))
  rw [hh] at hf
  simpa only [List.length_map,hlen,history] using hf.length_le

theorem no_claim {α : Type} [DecidableEq α] (key : Position → α)
    (hsame : ∀ {p q}, Same p q → key p = key q)
    (g : Game) (hn : ((history g).map key).Nodup) (hc : g.clock + 1 < 100) :
    ¬ CanClaimDraw g := by
  have nrep (n : Nat) (h : Repeated n g) : n ≤ 1 :=
    Nat.le_trans (repeated_le key hsame g n h) (filter_one _ _ hn)
  have nextRep (m : Move) (n : Nat) (h : Repeated n (g.next m)) : n ≤ 2 := by
    have H := repeated_le key hsame (g.next m) n h
    change n ≤ ((key (play g.pos m) :: (history g).map key).filter
        (fun b => decide (b = key (play g.pos m)))).length at H
    have B := filter_one (key (play g.pos m)) _ hn
    simp at H
    omega
  rintro (h | h | ⟨m,_,h | h⟩)
  · have := nrep 3 h; omega
  · omega
  · have := nextRep m 3 h; omega
  · have := clock_le g m; omega

inductive Live : Game → List Move → Prop where
  | done {g} : Ended g .whiteWins → Live g []
  | step {g m ms} : (∀ o, ¬ Ended g o) → ¬ CanClaimDraw g → Legal g.pos m →
      Live (g.next m) ms → Live g (m::ms)

theorem certify {α : Type} [DecidableEq α] (key : Position → α)
    (hsame : ∀ {p q}, Same p q → key p = key q)
    (g : Game) (ms : List Move) (hr : route g.pos ms)
    (hd : ((history (ms.foldl Game.next g)).map key).Nodup)
    (hc : g.clock + ms.length < 100) : Live g ms := by
  induction ms generalizing g with
  | nil =>
    apply Live.done
    exact Or.inl ⟨hr.2, by rw [hr.1]; rfl⟩
  | cons m ms ih =>
    have hn : ((history g).map key).Nodup :=
      List.Nodup.sublist ((history_extension g (m::ms)).map key) hd
    have nrep : ¬ Repeated 5 g := by
      intro h
      have := Nat.le_trans (repeated_le key hsame g 5 h) (filter_one _ _ hn)
      omega
    have live : ¬ Dead g.pos := by
      intro h
      exact h (route_mate hr)
    have hne : ∀ o, ¬ Ended g o := by
      intro o h
      rcases h with ⟨hm,_⟩ | ⟨_,_,h|h|h|h⟩
      · exact hm.2 ⟨m,hr.1⟩
      · exact h.2 ⟨m,hr.1⟩
      · exact live h
      · exact nrep h
      · simp at hc; omega
    apply Live.step hne (no_claim key hsame g hn (by simp at hc; omega)) hr.1
    apply ih (g.next m) hr.2 hd
    have := clock_le g m
    simp at hc
    omega

#print axioms certify
end ChessB7Live
