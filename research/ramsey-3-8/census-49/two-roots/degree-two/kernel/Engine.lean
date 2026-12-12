import Mask

/-! A certificate tree tests one of 24 membership decisions at a time.
Each leaf presents a small obstruction or a covering mask. -/
namespace TwoContacts.Kernel
open Finset RamseyCensus

def obstruction (d : Book) (t x a p q k j tag : Nat) : Bool :=
  let s := tile (points d k)
  let r := byRow j
  let hit := t &&& s &&& r
  let n := weight d k + rowSize j
  decide (k < d.len) &&
    (if tag = 25 then decide (7 ≤ n) && small r a && small hit x
     else if tag = 26 then decide (8 ≤ n) && small hit (x &&& a)
     else decide (7 ≤ n) && small r q && small s p && (hit == 0))

def close (g : Code) (d : Book) (ms : List Nat) (t x a p q w : Nat) : Bool :=
  let b := w % 32
  if b = 24 then
    let i := (w >>> 5) % 32
    let j := (w >>> 10) % 32
    decide (i < 17) && decide (j < 17) && (i != j) &&
      x.testBit i && x.testBit j && edge g i j
  else if b = 28 then
    let m := (w >>> 5) % 131072
    decide (m ∈ ms) && small 131071 (m ||| p)
  else obstruction d t x a p q ((w >>> 5) % 1024) ((w >>> 15) % 128) b

def run (g : Code) (d : Book) (ms : List Nat) (t : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => false
  | h+1, x, a, p, q, z =>
    let b := z % 32
    let l := z >>> 32
    let r := z >>> (32 * ((z >>> 5) % 512))
    if b < 17 then
      let u := tile (2^b)
      run g d ms t h (x ||| u) a p q l && run g d ms t h x a (p ||| u) q r
    else if b < 24 then
      let v := byRow (2^(b-17))
      run g d ms t h x (a ||| v) p q l && run g d ms t h x a p (q ||| v) r
    else close g d ms t x a p q z

def accepted (j : Fin seven.size) (d : Book) (t choice z : Nat) : Bool :=
  match (family j)[choice]? with
  | none => false
  | some ms => run seven[j] d ms t 25 0 0 0 0 z

end TwoContacts.Kernel
