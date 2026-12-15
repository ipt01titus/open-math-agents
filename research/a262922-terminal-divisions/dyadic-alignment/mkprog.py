from math import gcd
P = 19635
K = 31
def code(states):
    return sum(1 << (2*z+b) for z,b in states)
def advance(j,z,b):
    M=abs(5-3*j)
    M&=-M
    for g in range(1,z+1):
        if z%g or gcd(g,P)!=gcd(z,gcd(12284+j,P)):
            continue
        h=g & -g
        if M%h or ((h>1)!=(M>1 and b==0)):
            continue
        if g==1:
            yield z+j,(b+1+j)%2
        elif h==1:
            yield z//g,b
        elif h<M:
            yield z//g,1
        else:
            yield z//g,0
            yield z//g,1

S={(z,b) for z in range(1,6*K+42) for b in (0,1)}
masks=[code(S)]
for j in range(K,0,-1):
    S={s for z,b in S for s in advance(j,z,b) if s[0]<=6*(j-1)+41}
    masks.append(code(S))
assert not S
print("""import Mathlib

/-! Finite certificate at R = 12284 mod 39270. Bit (2*z+b) represents
the signed magnitude z and the parity b of the actual input. The written
argument supplies the projection, bounds and meaning of each transition. -/
namespace A262922.Progression

def allowed (j z x g : ℕ) : Bool :=
  let m := Nat.gcd (Nat.dist 5 (3*j)) 512
  let h := Nat.gcd g 512
  z % g == 0 && Nat.gcd g 19635 == Nat.gcd z (Nat.gcd (12284+j) 19635) &&
    m % h == 0 && (decide (h > 1) == (decide (m > 1) && (x == 0)))

def imageOK (j z x g out : ℕ) : Bool :=
  let m := Nat.gcd (Nat.dist 5 (3*j)) 512
  let h := Nat.gcd g 512
  let y := if g == 1 then z+j else z/g
  if y > 6*(j-1)+41 then true
  else if g == 1 then out.testBit (2*y+(x+1+j)%2)
  else if h == 1 then out.testBit (2*y+x)
  else if h < m then out.testBit (2*y+1)
  else out.testBit (2*y) && out.testBit (2*y+1)

def rowOK (j input out : ℕ) : Bool :=
  (List.range (6*j+41)).all fun i =>
    let z := i+1
    [0,1].all fun x =>
      !(input.testBit (2*z+x)) || (List.range z).all fun k =>
        !allowed j z x (k+1) || imageOK j z x (k+1) out

def masks : List ℕ := [""")
print(",\n".join("  "+str(n) for n in masks)+"]")
print("""
def certificate : Bool :=
  masks.length == 32 && masks[31]! == 0 &&
    ((List.range (6*31+41)).all fun k =>
      (masks[0]!).testBit (2*(k+1)) && (masks[0]!).testBit (2*(k+1)+1)) &&
    (List.range 31).all fun k => rowOK (31-k) masks[k]! masks[k+1]!

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked : certificate = true := by decide +kernel

#print axioms checked
end A262922.Progression""")
