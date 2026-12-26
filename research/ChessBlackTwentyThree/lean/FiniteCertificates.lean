import ClosedGraphs
import MateChecker

/-! Indexed concrete strategy certificates. Unlike minimax, the
positive checker reads a supplied legal Black move (and child index)
for every relevant White move. A row is not trusted by its index:
the exact entire successor position and all budgets are rechecked. -/
namespace ChessStaticThreshold
open ChessB7Rules ChessB7Decisions
structure ReplyEdge where
  attack : Move
  reply : Move
  child : Nat
structure FinRow where
  p : Position
  d : Nat
  q : Nat
  w : Nat
  edges : List ReplyEdge

def FinCover (rows : Array FinRow) (p : Position) (d q w : Nat) : Prop :=
  ∃ a ∈ rows.toList, a.p = p ∧ d ≤ a.d ∧ q ≤ a.q ∧ w ≤ a.w

def finCoverAtB (rows : Array FinRow) (i : Nat) (p : Position) (d q w : Nat) : Bool :=
  match rows[i]? with
  | none => false
  | some a => posEqB a.p p && decide (d ≤ a.d ∧ q ≤ a.q ∧ w ≤ a.w)

theorem finCoverAt_sound (rows : Array FinRow) (i : Nat) (p : Position) (d q w : Nat)
    (h : finCoverAtB rows i p d q w = true) : FinCover rows p d q w := by
  unfold finCoverAtB at h
  split at h
  · contradiction
  · rename_i a ha
    simp only [Bool.and_eq_true,posEqB_iff,decide_eq_true_eq] at h
    obtain ⟨eq,de,qe,we⟩ := h
    have mem : a ∈ rows.toList := by
      have hh := Array.getElem?_eq_some_iff.mp ha
      obtain ⟨hi,he⟩ := hh
      subst a
      exact List.getElem_mem (by simpa using hi)
    exact ⟨a,mem,eq,de,qe,we⟩

def finEdgeB (rows : Array FinRow) (a : FinRow) (m : Move) : Bool :=
  let p := play a.p m
  let d := a.d-landing m
  let q := a.q-landingCapture a.p m
  let w := a.w-lowerCharge m
  if d = 0 then notLostB p
  else
    (a.edges.any fun e => decide (e.attack = m) &&
        decide (Legal p e.reply) &&
        finCoverAtB rows e.child (play p e.reply) d q w) ||
      (notLostB p && (legalMoves p).isEmpty)

theorem legal_notLost (p : Position) (m : Move) (h : Legal p m) : NotLost p := by
  intro mate _
  exact mate.2 ⟨m,h⟩

theorem finEdge_sound (rows : Array FinRow) (a : FinRow) (m : Move)
    (h : finEdgeB rows a m = true) :
    NotLost (play a.p m) ∧ (0 < a.d-landing m → (∃ r, Legal (play a.p m) r) →
      ∃ r, Legal (play a.p m) r ∧
        FinCover rows (play (play a.p m) r) (a.d-landing m)
          (a.q-landingCapture a.p m) (a.w-lowerCharge m)) := by
  unfold finEdgeB at h
  dsimp only at h
  split at h
  · rename_i exhausted
    exact ⟨(notLostB_iff _).mp h,fun pos => (by omega : False).elim⟩
  · rw [Bool.or_eq_true] at h
    rcases h with edge | stopped
    · simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at edge
      obtain ⟨e,_,⟨⟨_,legal⟩,child⟩⟩ := edge
      exact ⟨legal_notLost _ _ legal, fun _ _ =>
        ⟨e.reply,legal,finCoverAt_sound _ _ _ _ _ _ child⟩⟩
    · simp only [Bool.and_eq_true,notLostB_iff,legal_empty] at stopped
      exact ⟨stopped.1,fun _ has => (stopped.2 has).elim⟩

-- Check charge restrictions before running the expensive legality test.
def everyAllowed (p : Position) (q w : Nat) (f : Move → Bool) : Bool :=
  (candidates p).all fun m =>
    if lowerCharge m ≤ w ∧ landingCapture p m ≤ q ∧ Legal p m then f m else true

theorem everyAllowed_iff (p : Position) (q w : Nat) (f : Move → Bool) :
    everyAllowed p q w f = true ↔ ∀ m, Legal p m → landingCapture p m ≤ q →
      lowerCharge m ≤ w → f m = true := by
  constructor
  · intro h m hm cap low
    have t := List.all_eq_true.mp h m (legal_candidate p m hm)
    have cond : lowerCharge m ≤ w ∧ landingCapture p m ≤ q ∧ Legal p m := ⟨low,cap,hm⟩
    rw [if_pos cond] at t
    exact t
  · intro h
    apply List.all_eq_true.mpr
    intro m _
    by_cases cond : lowerCharge m ≤ w ∧ landingCapture p m ≤ q ∧ Legal p m
    · simp [cond,h m cond.2.2 cond.2.1 cond.1]
    · simp [cond]

def finRowB (rows : Array FinRow) (a : FinRow) : Bool :=
  decide (a.p.turn = .white) && (if 0 < a.d then
    everyAllowed a.p a.q a.w (finEdgeB rows a)
  else true)

def finGraphB (rows : Array FinRow) : Bool := rows.toList.all (finRowB rows)

theorem finGraph_sound (rows : Array FinRow) (good : finGraphB rows = true)
    (p : Position) (d q w : Nat) (cover : FinCover rows p d q w) : FiniteRounds p d q w := by
  have inv (n : Nat) : ∀ p d q w, FinCover rows p d q w → BRounds n p d q w := by
    induction n with
    | zero => intro p d q w h; trivial
    | succ n ih =>
      intro p d q w ⟨a,mem,eq,hd,hq,hw⟩ pos m hm cap low
      subst p
      have goodrow := List.all_eq_true.mp good a mem
      have ad : 0 < a.d := by omega
      simp only [finRowB,if_pos ad,Bool.and_eq_true,decide_eq_true_eq,everyAllowed_iff] at goodrow
      have alive := goodrow.2 m hm (Nat.le_trans cap hq) (Nat.le_trans low hw)
      obtain ⟨nm,rule⟩ := finEdge_sound rows a m alive
      refine ⟨nm,fun more has => ?_⟩
      obtain ⟨r,hr,⟨b,hb,eq,bd,bq,bw⟩⟩ := rule (by omega) has
      exact ⟨r,hr,ih _ _ _ _ ⟨b,hb,eq,
        Nat.le_trans (Nat.sub_le_sub_right hd _) bd,
        Nat.le_trans (Nat.sub_le_sub_right hq _) bq,
        Nat.le_trans (Nat.sub_le_sub_right hw _) bw⟩⟩
  exact inv (d+w) p d q w cover

theorem finCertificate (rows : Array FinRow) (i : Nat)
    (p : Position) (d q w : Nat) (good : finGraphB rows = true)
    (root : finCoverAtB rows i p d q w = true) : FiniteRounds p d q w :=
  finGraph_sound rows good p d q w (finCoverAt_sound rows i p d q w root)

#print axioms finCoverAt_sound
#print axioms finEdge_sound
#print axioms finGraph_sound
#print axioms finCertificate
end ChessStaticThreshold
