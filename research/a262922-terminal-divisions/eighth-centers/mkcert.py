"""Generate the Lean table for the class 0, r=5, C=7, j=-3..41."""
from math import gcd


def admissible(y,t):
    return y != 0 and 6*min(t-48,0)-48 < y < 6*max(t-8,0)


def successors(t,j,y,x):
    f = gcd(abs(y), abs(t))
    k = 7+3*j
    M = k & -k
    for h in (1,2,4,8,16,32,64,128):
        if M%h or y%h or (h>1) != (M>1 and x==0):
            continue
        if h*f==1:
            yield y+t,(x+7+j)%2
        elif h==1:
            yield y//f,x
        elif h<M:
            yield y//(h*f),1
        else:
            yield y//(h*f),0
            yield y//(h*f),1


def mask(S):
    return sum(1 << (2*(y+450)+x) for y,x in S)


S = {(y,x) for y in range(-449,0) for x in (0,1)}
masks = [mask(S)]
for j in range(-3,42):
    t = 8*j+5
    S = {v for y,x in S for v in successors(t,j,y,x) if admissible(v[0],t+8)}
    masks.append(mask(S))
assert not S
print("""import Mathlib

/-! Local finite certificate for the zero residue, with r=5 and C=7.
Row k is j=k-3. Integers y are stored by the index y+450. -/
namespace A262922.ZeroClass

def validY (t y : ℤ) : Bool :=
  decide (y ≠ 0 ∧ 6 * min (t-48) 0 - 48 < y ∧ y < 6 * max (t-8) 0)

def present (out : ℕ) (t y : ℤ) (x : ℕ) : Bool :=
  !(validY (t+8) y) || out.testBit (2*(y+450).toNat+x)

def cell (k x out : ℕ) (y : ℤ) : Bool :=
  let t : ℤ := 8*(k : ℤ)-19
  let M := Nat.gcd (Nat.dist (3*k) 2) 256
  let f := Nat.gcd y.natAbs t.natAbs
  [1,2,4,8,16,32,64,128].all fun h =>
    if M%h != 0 || y.natAbs%h != 0 || decide (h>1) != (decide (M>1) && (x==0)) then true
    else
      let g := f*h
      let z := y / (g : ℤ)
      if g == 1 then present out t (y+t) ((x+k)%2)
      else if h == 1 then present out t z x
      else if h < M then present out t z 1
      else present out t z 0 && present out t z 1

def row (k input out : ℕ) : Bool :=
  let t : ℤ := 8*(k : ℤ)-19
  (List.range (450 + 6*(8*k-27))).all fun i =>
    let y := (i : ℤ)-450
    !(validY t y) || [0,1].all fun x =>
      !(input.testBit (2*i+x)) || cell k x out y

def table : List ℕ := [""")
print(",\n".join("  "+str(n) for n in masks)+"]")
print("""
def certificate : Bool :=
  table.length == 46 && table[45]! == 0 &&
    ((List.range 449).all fun i =>
     (table[0]!).testBit (2*(i+1)) && (table[0]!).testBit (2*(i+1)+1)) &&
    (List.range 45).all fun k => row k table[k]! table[k+1]!

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem checked : certificate = true := by decide +kernel

#print axioms checked
end A262922.ZeroClass""")
