import Segments

/-! A formal composition principle for the new C++ two-phase shuttle
certificates. There is NO limit on the number of uncharged White
moves. This theorem concerns the true chess rules, not an assertion
that each abstract C++ premise has been formally transferred. -/
namespace ChessStaticThreshold
open ChessB7Rules

def landing (m : Move) : Nat := if 4 ≤ m.dst.2.val then 1 else 0
def landingCapture (p : Position) (m : Move) : Nat :=
  if 4 ≤ m.dst.2.val ∧
    (p.board m.dst ≠ none ∨
      (p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧
        p.enPassant = some m.dst)) then 1 else 0

-- Starts on White's turn; one round is one White move and (if still
-- required and possible) a Black reply. Actual mate on the final
-- charged move is explicitly forbidden.
def Rounds : Nat → Position → Nat → Nat → Prop
  | 0, _, _, _ => True
  | n+1, p, d, q => 0 < d → ∀ m, Legal p m → landingCapture p m ≤ q →
    NotLost (play p m) ∧
    (0 < d - landing m → (∃ r, Legal (play p m) r) →
      ∃ r, Legal (play p m) r ∧
        Rounds n (play (play p m) r) (d-landing m) (q-landingCapture p m))

def AllRounds (p : Position) (d q : Nat) : Prop :=
  p.turn = .white ∧ ∀ n, Rounds n p d q

-- For every possible charged, departing or exterior White move,
-- either an independently closed certificate applies, or the same
-- budgets are preserved and the next phase of the shuttle is reached.
def PairRule (A B : Position → Prop) (d q : Nat) : Prop :=
  ∀ p, A p → p.turn = .white ∧
    (0 < d → ∀ m, Legal p m → landingCapture p m ≤ q →
      NotLost (play p m) ∧
      (0 < d - landing m → (∃ r, Legal (play p m) r) →
        ∃ r, Legal (play p m) r ∧
          (AllRounds (play (play p m) r) (d-landing m) (q-landingCapture p m) ∨
            (d-landing m = d ∧ q-landingCapture p m = q ∧
              B (play (play p m) r)))))

theorem pair_closed (A B : Position → Prop) (d q : Nat)
    (ab : PairRule A B d q) (ba : PairRule B A d q) :
    ∀ p, (A p ∨ B p) → AllRounds p d q := by
  have inv (n : Nat) : ∀ p, (A p ∨ B p) → Rounds n p d q := by
    induction n with
    | zero => intro p hp; trivial
    | succ n ih =>
      intro p hp
      have advance (X Y : Position → Prop) (rule : PairRule X Y d q)
          (hx : X p) (inside : ∀ v, Y v → A v ∨ B v) :
          Rounds (n+1) p d q := by
        intro positive m hm charge
        obtain ⟨safe,reply⟩ := (rule p hx).2 positive m hm charge
        refine ⟨safe,fun more has => ?_⟩
        obtain ⟨r,hr,done⟩ := reply more has
        refine ⟨r,hr,?_⟩
        rcases done with ok | ⟨sameD,sameQ,hy⟩
        · exact ok.2 n
        · rw [sameD,sameQ]
          exact ih _ (inside _ hy)
      exact hp.elim (fun ha => advance A B ab ha (fun _ => Or.inr))
        (fun hb => advance B A ba hb (fun _ => Or.inl))
  intro p h
  exact ⟨h.elim (fun a => (ab p a).1) (fun b => (ba p b).1),fun n => inv n p h⟩

-- A more general ANY-sized finite or infinite family of mutually
-- closed phases. A nested pair may use a separately established
-- AllRounds result as its exit without assuming that result cyclically.
def HubRule (A : Position → Prop) (d q : Nat) : Prop := PairRule A A d q
theorem hub_closed (A : Position → Prop) (d q : Nat) (h : HubRule A d q) :
    ∀ p, A p → AllRounds p d q :=
  fun p hp => pair_closed A A d q h h p (.inl hp)

#print axioms pair_closed
#print axioms hub_closed
end ChessStaticThreshold
