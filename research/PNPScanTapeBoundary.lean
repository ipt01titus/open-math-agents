import PNPScanHalfVisits
/-! One ordinary tape step writes on its current half and moves to an adjacent cell.
Individual local steps compress to complete visits with the same crossing messages. -/
namespace ScanTapeBoundary
open ScanHalfVisits

inductive Dir | left | right | stay
def addr (left : Bool) (dist : ℕ) : ℤ := if left then .negSucc dist else .ofNat dist
def next : Bool → ℕ → Dir → Bool × ℕ
  | s,x,.stay => (s,x)
  | true,x,.left => (true,x+1)
  | false,x,.right => (false,x+1)
  | true,0,.right => (false,0)
  | false,0,.left => (true,0)
  | true,x+1,.right => (true,x)
  | false,x+1,.left => (false,x)

theorem unit_step (s : Bool) (i : ℕ) (d : Dir) :
    addr (next s i d).1 (next s i d).2 = addr s i + (match d with
      | .left => -1 | .right => 1 | .stay => 0) := by
  cases s <;> cases i <;> cases d <;> simp [addr,next] <;> omega

def join {A : Type} (l r : ℕ → A) : ℤ → A
  | .negSucc i => l i
  | .ofNat i => r i

theorem read_here {A : Type} (l r : ℕ → A) (s : Bool) (i : ℕ) :
    join l r (addr s i) = if s then l i else r i := by cases s <;> rfl

theorem write_here {A : Type} (l r : ℕ → A) (s : Bool) (i : ℕ) (v : A) :
    Function.update (join l r) (addr s i) v =
    if s then join (Function.update l i v) r else join l (Function.update r i v) := by
  funext z
  cases s <;> cases z with
  | ofNat j => by_cases h : j=i <;> simp_all [addr,join,Function.update_apply]
  | negSucc j => by_cases h : j=i <;> simp_all [addr,join,Function.update_apply]

variable {L R Q : Type} (lp : L → Q → Local L Q → Prop) (rp : R → Q → Local R Q → Prop)

inductive Steps : Bool → L → R → Q → List (Option Q) → Bool → Prop
  | stopL {a b q z} : lp a q (.stop z) → Steps true a b q [] z
  | stopR {a b q z} : rp b q (.stop z) → Steps false a b q [] z
  | stayL {a b q a' q' rest z} : lp a q (.stay q' a') →
      Steps true a' b q' rest z → Steps true a b q (none::rest) z
  | stayR {a b q b' q' rest z} : rp b q (.stay q' b') →
      Steps false a b' q' rest z → Steps false a b q (none::rest) z
  | crossL {a b q a' q' rest z} : lp a q (.cross q' a') →
      Steps false a' b q' rest z → Steps true a b q (some q'::rest) z
  | crossR {a b q b' q' rest z} : rp b q (.cross q' b') →
      Steps true a b' q' rest z → Steps false a b q (some q'::rest) z

theorem compress {s a b q events z} (h : Steps lp rp s a b q events z) :
    Runs lp rp s a b q (events.filterMap id) z := by
  induction h with
  | stopL h => exact Visit.stop h
  | stopR h => exact Visit.stop h
  | stayL h _ ih =>
    simp only [List.filterMap_cons_none (by rfl : id (none : Option Q) = none)]
    generalize hg : List.filterMap id _ = ms at ih ⊢
    cases ms with
    | nil => exact Visit.stay h ih
    | cons t ts =>
      obtain ⟨a',seg,rest⟩ := ih
      exact ⟨a',Visit.stay h seg,rest⟩
  | stayR h _ ih =>
    simp only [List.filterMap_cons_none (by rfl : id (none : Option Q) = none)]
    generalize hg : List.filterMap id _ = ms at ih ⊢
    cases ms with
    | nil => exact Visit.stay h ih
    | cons t ts =>
      obtain ⟨b',seg,rest⟩ := ih
      exact ⟨b',Visit.stay h seg,rest⟩
  | crossL h _ ih => exact ⟨_,Visit.cross h,ih⟩
  | crossR h _ ih => exact ⟨_,Visit.cross h,ih⟩

#print axioms unit_step
#print axioms write_here
#print axioms compress
end ScanTapeBoundary
