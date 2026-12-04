import ChessGuardedFortress

/-! A finite policy graph can certify entry into a guarded endgame within a
bounded number of plies while preserving the original draw clock and history. -/
namespace ChessGuardedEntry
open OMA.S_wp_first_move_advantage_in_chess ChessGuardedFortress
open ChessBoundedSearch ChessPrunedSearch ChessCompactSearch

variable {I J : Type}

inductive Route (F : Policy I) : Nat → Position → Prop where
  | hit {p n} : Region F p → Route F n p
  | own {p n} (m : Move) : p.turn = F.defender → Legal p m → Route F n (play p m) → Route F (n+1) p
  | reply {p n} : p.turn ≠ F.defender → (∀ m, Legal p m → Route F n (play p m)) → Route F (n+1) p

theorem nonloss (F : Policy I) (cert : ∀ i, ChessGuardedFortress.check F i = true)
    {p n} (route : Route F n p) (g : Game) (pos : g.pos = p) :
    Guarantees F.defender (ChessBoundedSearch.nonloss F.defender) g := by
  have draw : ChessBoundedSearch.nonloss F.defender .draw := by
    cases t : F.defender <;> simp [ChessBoundedSearch.nonloss,Color.other,winOf]
  have terminal {u : Game} (safe : Checkmate u.pos → u.pos.turn ≠ F.defender)
      {o} (e : Ended u o) : ChessBoundedSearch.nonloss F.defender o := by
    rcases e with ⟨mat,rfl⟩ | ⟨_,rfl,_⟩
    · have h := safe mat
      cases t : u.pos.turn <;> cases c : F.defender <;> simp_all [ChessBoundedSearch.nonloss,winOf,Color.other]
    · exact draw
  induction route generalizing g with
  | hit reg => exact ChessGuardedFortress.nonloss F cert g (pos ▸ reg)
  | own m turn hm _ ih =>
    cases pos
    by_cases done : ∃ o, Ended g o
    · obtain ⟨o,he⟩ := done
      exact .ended he (terminal (fun h => (h.2 ⟨m,hm⟩).elim) he)
    · exact .move m (fun o he => done ⟨o,he⟩) turn hm (ih _ rfl)
  | reply turn _ ih =>
    cases pos
    by_cases done : ∃ o, Ended g o
    · obtain ⟨o,he⟩ := done
      exact .ended he (terminal (fun _ => turn) he)
    · exact .reply (fun o he => done ⟨o,he⟩) turn (fun _ => draw) (fun m hm => ih m hm _ rfl)

structure Table (I J : Type) where
  state : J → Position
  leaf : J → Option I
  depth : J → Nat
  choice : J → Move
  next : J → Move → J

def checkEdge (T : Table I J) (j : J) (m : Move) : Bool :=
  let v := T.next j m
  decide (T.depth v < T.depth j) && equalPosition (play (T.state j) m) (T.state v)

def check (F : Policy I) (T : Table I J) (j : J) : Bool :=
  match T.leaf j with
  | some i => F.allowed i && equalPosition (T.state j) (F.state i)
  | none => decide (0 < T.depth j) &&
      (if (T.state j).turn = F.defender then decide (Legal (T.state j) (T.choice j)) && checkEdge T j (T.choice j)
       else allMoves (T.state j) (checkEdge T j))

theorem sound (F : Policy I) (T : Table I J) (yes : ∀ j, check F T j = true)
    (n : Nat) (j : J) (bound : T.depth j ≤ n) : Route F n (T.state j) := by
  induction n generalizing j with
  | zero =>
    have h := yes j
    cases leaf : T.leaf j with
    | some i =>
      simp only [check,leaf,Bool.and_eq_true] at h
      exact .hit ⟨i,h.1,equalPosition_sound h.2⟩
    | none =>
      simp only [check,leaf,Bool.and_eq_true,decide_eq_true_eq] at h
      omega
  | succ n ih =>
    have h := yes j
    cases leaf : T.leaf j with
    | some i =>
      simp only [check,leaf,Bool.and_eq_true] at h
      exact .hit ⟨i,h.1,equalPosition_sound h.2⟩
    | none =>
      simp only [check,leaf,Bool.and_eq_true,decide_eq_true_eq] at h
      have child (m : Move) (edge : checkEdge T j m = true) : Route F n (play (T.state j) m) := by
        obtain ⟨lt,eq⟩ := Bool.and_eq_true_iff.mp edge
        have lower := of_decide_eq_true lt
        rw [equalPosition_sound eq]
        apply ih
        omega
      by_cases turn : (T.state j).turn = F.defender
      · obtain ⟨legal,edge⟩ := Bool.and_eq_true_iff.mp (by simpa only [if_pos turn] using h.2)
        exact .own _ turn (of_decide_eq_true legal) (child _ edge)
      · have edges : (moves (T.state j)).all (checkEdge T j) = true := by
          simpa only [if_neg turn,all_spec] using h.2
        exact .reply turn (fun m hm => child m (List.all_eq_true.mp edges m ((mem_moves _ _).mpr hm)))

#print axioms sound
#print axioms nonloss
end ChessGuardedEntry
