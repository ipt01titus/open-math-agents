import Separation
namespace ClockTree
open Separation WordOffsets
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def scale := 2^22
def low (r : Row) := r.base+minC r.pop
def high (r : Row) := r.base+maxC r.slots r.pop
def fitsLeft (r : Row) (cut : Nat) := high r*scale<cut*r.den
def fitsRight (r : Row) (cut : Nat) := cut*r.den≤low r*scale
instance (r : Row) (cut : Nat) : Decidable (fitsLeft r cut) := Nat.decLt _ _
instance (r : Row) (cut : Nat) : Decidable (fitsRight r cut) := Nat.decLe _ _

inductive Tree where
  | leaf (rs : List Row) (cert : rs.all (fun r=>rs.all (audit r))=true)
  | fork (cut : Nat) (left right : Tree)

/-- The check follows at most one path of the interval tree for each row. -/
def accepts : Tree → Row → Bool
  | .leaf rs _, r => decide (r∈rs)
  | .fork cut a b, r =>
    if fitsLeft r cut then accepts a r
    else if fitsRight r cut then accepts b r else false

private theorem apart {g h : Row} {cut : Nat} (a : fitsLeft g cut) (b : fitsRight h cut)
    (hp : 0<h.den) : h.den*(g.base+maxC g.slots g.pop)<g.den*(h.base+minC h.pop) := by
  have one := Nat.mul_lt_mul_of_pos_left a hp
  have two := Nat.mul_le_mul_left g.den b
  apply Nat.lt_of_mul_lt_mul_right (a:=scale)
  change h.den*high g*scale<g.den*low h*scale
  calc
    _ = h.den*(high g*scale) := by ac_rfl
    _ < h.den*(cut*g.den) := one
    _ = g.den*(cut*h.den) := by ac_rfl
    _ ≤ g.den*(low h*scale) := two
    _ = _ := by ac_rfl

theorem sound (tr : Tree) (g h : Row) (gp : 0<g.den) (hp : 0<h.den)
    (ac : accepts tr g=true) (bc : accepts tr h=true) : audit g h=true := by
  induction tr with
  | leaf rs cert =>
    exact List.all_eq_true.mp (List.all_eq_true.mp cert g (of_decide_eq_true ac)) h (of_decide_eq_true bc)
  | fork cut left right il ir =>
    by_cases gl : fitsLeft g cut <;> by_cases hl : fitsLeft h cut
    · exact il (by simpa [accepts,gl] using ac) (by simpa [accepts,hl] using bc)
    · by_cases hr : fitsRight h cut
      · simp [audit,apart gl hr hp]
      · simp [accepts,hl,hr] at bc
    · by_cases gr : fitsRight g cut
      · simp [audit,apart hl gr gp]
      · simp [accepts,gl,gr] at ac
    · by_cases gr : fitsRight g cut <;> by_cases hr : fitsRight h cut
      · exact ir (by simpa [accepts,gl,gr] using ac) (by simpa [accepts,hl,hr] using bc)
      · simp [accepts,hl,hr] at bc
      all_goals simp [accepts,gl,gr] at ac

def singleton (r : Row) : Tree :=
  .leaf [r] (by simp [audit])
end ClockTree
