import FifthSplit

/-! Conservative superset of the remaining cases. We must close the
exceptional tails under the SAME preceding Black policy. -/
namespace BlackE6
open OMA.S_wp_first_move_advantage_in_chess BlackFour BlackFive FirstCapture
open ChessBoundedSearch ChessExecutable ChessMoveDecisions

/-- n is the number of landings left before reaching the cut. -/
def matchesStep (n : Nat) (p : Position) (m : Move) : Bool :=
  let x := (p.board m.src).map Piece.kind
  let e6 : Square := (4,5)
  match n with
  | 4 => m.dst == e6 && (x == some .rook || x == some .knight)
  | 3 => m.dst == e6 && x == some .knight
  | 2 => m.dst == e6
  | 1 => m.dst == (3,5) || m.dst == e6 || m.dst == (5,5)
  | _ => false

def track (n : Nat) (b : Bool) (p : Position) (m : Move) : Bool :=
  if 4 ≤ m.dst.2.val then b && matchesStep n p m else b

/-- c counts captures independently. The fourth position is only
exceptional when the marker survived AND all four moves captured. -/
def bonus (c : Nat) (b : Bool) : Nat :=
  if c ≤ 3 ∨ (c = 4 ∧ b = false) then 1 else 0

abbrev Table := Nat → Nat → Bool → Game → Prop
def Marked (V : Table) :=
  V 4 0 true initial ∧
    ∀ n c b g, V n c b g → 0 < n →
      (Checkmate g.pos → g.pos.turn ≠ .black) ∧
      ((∀ o, ¬ Ended g o) →
        if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ V n c b (g.next m)
        else ∀ m, Legal g.pos m →
          V (spend n m) (addHit c g.pos m) (track n b g.pos m) (g.next m))

def PartialPolicy (V : Table) :=
  Marked V ∧ ∀ c b g, V 0 c b g → Tail (bonus c b) g

theorem project {V : Table} (h : Marked V) :
    Prefix (fun n c g => ∃ b, V n c b g) := by
  refine ⟨⟨true,h.1⟩,?_⟩
  rintro n c g ⟨b,here⟩ pos
  obtain ⟨safe,next⟩ := h.2 _ _ _ _ here pos
  refine ⟨safe,fun live => ?_⟩
  specialize next live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at next ⊢
    rcases next with claim|⟨m,l,r⟩
    · exact .inl claim
    · exact .inr ⟨m,l,b,r⟩
  rw [if_neg t] at next ⊢
  exact fun m l => ⟨_,next m l⟩

theorem three {V : Table} (h : PartialPolicy V) : Split 3 := by
  refine ⟨_,project h.1,?_⟩
  rintro c g ⟨b,v⟩
  apply shorter _ (h.2 _ _ _ v)
  unfold extra bonus
  split <;> split <;> omega

theorem exact_remainder : Landings 5 ↔
    ∃ V, PartialPolicy V ∧ ∀ g, V 0 4 true g → Tail 1 g := by
  constructor
  · intro full
    obtain ⟨S,h,t⟩ := cut 4 full
    refine ⟨fun n c _ g => S n c g,⟨⟨h.1,?_⟩,?_⟩,?_⟩
    · exact fun n c _ g v => h.2 n c g v
    · intro c b g v
      apply shorter _ (t c g v)
      unfold bonus extra
      split <;> split <;> omega
    · intro g v
      exact t 4 g v
  · rintro ⟨V,h,last⟩
    apply glue (b:=1) (project h.1)
    rintro c g le ⟨b,v⟩
    by_cases ok : c ≤ 3 ∨ (c = 4 ∧ b = false)
    · simpa only [bonus,if_pos ok] using h.2 _ _ _ v
    have e : c = 4 := by omega
    have z : b = true := by cases b <;> simp_all
    subst c b
    exact last _ v

#print axioms project
#print axioms three
#print axioms exact_remainder
end BlackE6
