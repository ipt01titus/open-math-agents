import Pool

/-! A branch certificate for enumerating profiles, allowing repeated rows.
An operation either filters all remaining rows, requires one hit, branches
on a row, verifies a full profile, or continues in a smaller block. -/
namespace TwoContacts.Kernel
open Finset RamseyCensus

def packed (r : Pool) : List Nat → Nat
  | [] => 0
  | i :: rest => row r i ||| (packed r rest <<< 17)

def misses (p : List Nat) (m : Nat) := (p.filter (fun i => !(m.testBit i))).length
def removeBit (c i : Nat) := c ^^^ (c &&& 2^i)

def walk (j : Fin seven.size) (d : Book) (r : Pool) (blocks : Array Nat) :
    Nat → List Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | h+1, p, c, w, z =>
    let op := z % 8
    let l := z >>> 32
    let k := (z >>> 3) % 1024
    let m := hits r k
    if op = 0 then decide (p.length < 7) && (w == 0)
    else if op = 1 then
      decide (k < d.len) && decide (7 ≤ weight d k + misses p m) &&
        walk j d r blocks h p (c &&& m) (w &&& m) l
    else if op = 2 then
      decide (k < d.len) && decide (p.length < weight d k + misses p m) &&
        walk j d r blocks h p c (c &&& m) l
    else if op = 3 then
      let i := (z >>> 3) % 128
      let rest := z >>> (32 * ((z >>> 10) % 4194304))
      walk j d r blocks h (i::p) c c l &&
        walk j d r blocks h p (removeBit c i) (removeBit w i) rest
    else if op = 4 then (p.length == 7) && accepted j d (packed r p) k l
    else walk j d r blocks h p c w (blocks[(z >>> 3) % 536870912]?.getD 0)

def verified (j : Fin seven.size) (d : Book) (r : Pool)
    (blocks : Array Nat) (z : Nat) (h : Nat) :=
  walk j d r blocks h [] (2^r.size - 1) (2^r.size - 1) z

end TwoContacts.Kernel
