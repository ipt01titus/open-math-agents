import FiniteChecker
import Handoffs

/-! A concrete, executable closed-graph certificate. No C++ move
generator, abstract simulation hypothesis, or supplied fixed policy
is trusted. The checker enumerates every actual legal White move and
finds a legal Black reply. Domination allows a row to cover all easier
clocks or smaller landing/capture budgets. -/
namespace ChessStaticThreshold
open ChessB7Rules ChessB7Decisions

def posEqB (p q : Position) : Bool :=
  decide (allSq22.map p.board = allSq22.map q.board ∧
    p.turn = q.turn ∧
    p.castleShort .white = q.castleShort .white ∧
    p.castleShort .black = q.castleShort .black ∧
    p.castleLong .white = q.castleLong .white ∧
    p.castleLong .black = q.castleLong .black ∧
    p.enPassant = q.enPassant)

theorem posEqB_iff (p q : Position) : posEqB p q = true ↔ p = q := by
  simp only [posEqB,decide_eq_true_eq]
  constructor
  · rintro ⟨hb,ht,hsw,hsb,hlw,hlb,he⟩
    have bd : p.board = q.board := funext fun s =>
      List.map_eq_map_iff.mp hb s (mem_sq22 s)
    have sh : p.castleShort = q.castleShort := by
      funext col
      cases col
      · exact hsw
      · exact hsb
    have lo : p.castleLong = q.castleLong := by
      funext col
      cases col
      · exact hlw
      · exact hlb
    cases p
    cases q
    rw [Position.mk.injEq]
    exact ⟨bd,ht,sh,lo,he⟩
  · intro h
    subst q
    simp

structure ClockRow where
  p : Position
  c : Nat

def ClockCovers (rows : List ClockRow) (p : Position) (c : Nat) : Prop :=
  ∃ a ∈ rows, a.p = p ∧ a.c ≤ c

def clockCoverB (rows : List ClockRow) (p : Position) (c : Nat) : Bool :=
  rows.any fun a => posEqB a.p p && decide (a.c ≤ c)

theorem clockCoverB_iff (rows : List ClockRow) (p : Position) (c : Nat) :
    clockCoverB rows p c = true ↔ ClockCovers rows p c := by
  simp only [clockCoverB,ClockCovers,List.any_eq_true,Bool.and_eq_true,posEqB_iff,decide_eq_true_eq]

theorem clockCover_mono (rows : List ClockRow) (p : Position) {c e : Nat}
    (h : c ≤ e) : ClockCovers rows p c → ClockCovers rows p e := by
  rintro ⟨a,ha,eq,le⟩
  exact ⟨a,ha,eq,Nat.le_trans le h⟩

def clockRowB (rows : List ClockRow) (a : ClockRow) : Bool :=
  notLostB a.p && (if a.c < 100 then
    let step := fun m => clockCoverB rows (play a.p m) (afterClock a.p a.c m)
    if a.p.turn = .black then replyB a.p step else everyMove a.p step
  else true)

def ClockRowRule (rows : List ClockRow) (a : ClockRow) : Prop :=
  NotLost a.p ∧ (a.c < 100 →
    if a.p.turn = .black then (∃ m, Legal a.p m) →
      ∃ m, Legal a.p m ∧ ClockCovers rows (play a.p m) (afterClock a.p a.c m)
    else ∀ m, Legal a.p m → ClockCovers rows (play a.p m) (afterClock a.p a.c m))

theorem clockRowB_iff (rows : List ClockRow) (a : ClockRow) :
    clockRowB rows a = true ↔ ClockRowRule rows a := by
  by_cases small : a.c < 100
  · by_cases turn : a.p.turn = .black
    · simp [clockRowB,ClockRowRule,small,turn,notLostB_iff,replyB_iff,clockCoverB_iff]
    · simp [clockRowB,ClockRowRule,small,turn,notLostB_iff,everyMove_iff,clockCoverB_iff]
  · simp [clockRowB,ClockRowRule,small,notLostB_iff]

def clockGraphB (rows : List ClockRow) : Bool := rows.all (clockRowB rows)

theorem clockGraph_sound (rows : List ClockRow) (good : clockGraphB rows = true)
    (p : Position) (c : Nat) (cover : ClockCovers rows p c) : Safe p c := by
  have inv (n : Nat) : ∀ p c, ClockCovers rows p c → SafeN n p c := by
    induction n with
    | zero => intro p c h; trivial
    | succ n ih =>
      intro p c h
      obtain ⟨a,ha,eq,le⟩ := h
      subst p
      obtain ⟨nm,rule⟩ := (clockRowB_iff rows a).mp
        (List.all_eq_true.mp good a ha)
      refine (safeN_step _ _ _).mpr ⟨nm,fun small => ?_⟩
      specialize rule (by omega)
      by_cases turn : a.p.turn = .black <;> simp only [turn,↓reduceIte] at rule ⊢
      · intro has
        obtain ⟨m,hm,co⟩ := rule has
        exact ⟨m,hm,ih _ _ (clockCover_mono rows _ (clock_mono a.p m le) co)⟩
      · intro m hm
        exact ih _ _ (clockCover_mono rows _ (clock_mono a.p m le) (rule m hm))
  exact fun n => inv n p c cover

theorem concrete_graph_H2 (rows : List ClockRow) (good : clockGraphB rows = true)
    (root : clockCoverB rows initial.pos 0 = true) : H2 := by
  have safe := clockGraph_sound rows good initial.pos 0 ((clockCoverB_iff _ _ _).mp root)
  obtain ⟨T,lab,mem⟩ := (all_depths_iff initial.pos 0 (by decide)).mp safe
  exact sufficient T lab (Nat.eq_zero_of_le_zero mem)

structure LandingRow where
  p : Position
  d : Nat
  q : Nat

def LandingCovers (rows : List LandingRow) (p : Position) (d q : Nat) : Prop :=
  ∃ a ∈ rows, a.p = p ∧ d ≤ a.d ∧ q ≤ a.q

def landingCoverB (rows : List LandingRow) (p : Position) (d q : Nat) : Bool :=
  rows.any fun a => posEqB a.p p && decide (d ≤ a.d ∧ q ≤ a.q)

theorem landingCoverB_iff (rows : List LandingRow) (p : Position) (d q : Nat) :
    landingCoverB rows p d q = true ↔ LandingCovers rows p d q := by
  simp only [landingCoverB,LandingCovers,List.any_eq_true,Bool.and_eq_true,posEqB_iff,decide_eq_true_eq]

theorem landingCover_mono (rows : List LandingRow) (p : Position) {d e q r : Nat}
    (de : d ≤ e) (qr : q ≤ r) : LandingCovers rows p e r → LandingCovers rows p d q := by
  rintro ⟨a,ha,eq,hd,hq⟩
  exact ⟨a,ha,eq,Nat.le_trans de hd,Nat.le_trans qr hq⟩

def landingRowB (rows : List LandingRow) (a : LandingRow) : Bool :=
  decide (a.p.turn = .white) && (if 0 < a.d then
    everyMove a.p fun m =>
      if landingCapture a.p m ≤ a.q then
        blackStepB (play a.p m) (a.d-landing m) fun r =>
          landingCoverB rows (play (play a.p m) r) (a.d-landing m) (a.q-landingCapture a.p m)
      else true
  else true)

def LandingRowRule (rows : List LandingRow) (a : LandingRow) : Prop :=
  a.p.turn = .white ∧ (0 < a.d → ∀ m, Legal a.p m → landingCapture a.p m ≤ a.q →
    NotLost (play a.p m) ∧
      (0 < a.d-landing m → (∃ r, Legal (play a.p m) r) →
        ∃ r, Legal (play a.p m) r ∧
          LandingCovers rows (play (play a.p m) r) (a.d-landing m) (a.q-landingCapture a.p m)))

theorem landingRowB_iff (rows : List LandingRow) (a : LandingRow) :
    landingRowB rows a = true ↔ LandingRowRule rows a := by
  by_cases pos : 0 < a.d
  · simp only [landingRowB,if_pos pos,Bool.and_eq_true,decide_eq_true_eq,everyMove_iff]
    constructor
    · intro ⟨turn,all⟩
      refine ⟨turn,fun _ m hm cap => ?_⟩
      have step := all m hm
      rw [if_pos cap,blackStepB_iff] at step
      simpa only [landingCoverB_iff] using step
    · intro ⟨turn,all⟩
      refine ⟨turn,fun m hm => ?_⟩
      by_cases cap : landingCapture a.p m ≤ a.q
      · rw [if_pos cap,blackStepB_iff]
        simp only [landingCoverB_iff]
        exact all pos m hm cap
      · simp [cap]
  · simp [landingRowB,LandingRowRule,pos]

def landingGraphB (rows : List LandingRow) : Bool := rows.all (landingRowB rows)

theorem landingGraph_sound (rows : List LandingRow) (good : landingGraphB rows = true)
    (p : Position) (d q : Nat) (cover : LandingCovers rows p d q) : AllRounds p d q := by
  apply budget_hub_closed (LandingCovers rows) _ p d q cover
  intro t e r h
  obtain ⟨a,ha,eq,hd,hq⟩ := h
  subst t
  obtain ⟨turn,rule⟩ := (landingRowB_iff rows a).mp (List.all_eq_true.mp good a ha)
  refine ⟨turn,fun pos m hm cap => ?_⟩
  obtain ⟨nm,step⟩ := rule (Nat.lt_of_lt_of_le pos hd) m hm (Nat.le_trans cap hq)
  refine ⟨nm,fun more has => ?_⟩
  obtain ⟨b,hb,co⟩ := step (by omega) has
  exact ⟨b,hb,landingCover_mono rows _ (Nat.sub_le_sub_right hd _) (Nat.sub_le_sub_right hq _) co⟩

#print axioms posEqB_iff
#print axioms clockGraph_sound
#print axioms concrete_graph_H2
#print axioms landingGraph_sound
end ChessStaticThreshold
