"""Generate the Lean table from the solver's JSON. Each row is checked in Lean."""
from pathlib import Path
import json
from chess import Move, parse_square
source=Path(__file__).with_name('cert.json')
data=json.loads(source.read_text())
index={key:i for i,key in enumerate(data)}
def play(key,m,depth):
    b=list(key[1:]); b[m.to_square]=b[m.from_square]; b[m.from_square]='.'
    return index[str(depth)+''.join(b)]
print('''import FortressReply

/-!
Certificate data, generated from cert.json. Squares are indexed from a1
through h3 from White's perspective, and reflected in rank for Black.
A row stores the budget minus one, the board in three-bit digits, a waiting
move and a packed list of responses indexed by the landing square. The
kernel checks these values independently of the search and the generator.
-/
namespace Fortress
open OMA.S_wp_first_move_advantage_in_chess FirstCapture

abbrev Mode := Fin %d
private def block (i : Nat) : Nat :=
  match i with'''%len(data))
groups=[]
for i,(key,val) in enumerate(data.items()):
    d=int(key[0])
    board=sum('.PNBRQK'.index(c)<<(3*j) for j,c in enumerate(key[1:]))
    m=Move.from_uci(val['quiet'])
    q=m.from_square+32*m.to_square+1024*play(key,m,d)
    row=0
    for target,r in val['replies'].items():
        t=parse_square(target)
        if r=='safe':code=1
        elif r=='e1d1':code=2
        else:
            m=Move.from_uci(r)
            left=d-1-int(key[1+t]!='.')
            code=3+m.from_square+32*(play(key,m,left) if left>0 else 0)
        assert 0<code<65536
        row|=code<<(16*t)
    if i%8==0:groups.append(0)
    groups[-1]|=((d-1)+(board<<2)+(q<<74)+(row<<96))<<(480*(i%8))
for i,block in enumerate(groups):
    tag='_' if i==len(groups)-1 else str(i)
    print(f'  | {tag} => {hex(block)}')
print('''
private def data (v : Mode) : Nat × Nat × Nat × Nat :=
  let r := block (v.val / 8) >>> (480 * (v.val % 8))
  (r % 4, (r >>> 2) % (2^72), (r >>> 74) % (2^22), (r >>> 96) % (2^384))

def extra (v : Mode) := (data v).1

def indexOf (d : Color) (s : Square) : Nat :=
  s.1.val + (if s.2 = homeRank d then 0 else if s.2 = pawnRank d then 8
    else if s.2 = passedRank d then 16 else 24)

def square (d : Color) (n : Nat) : Square :=
  let f := Fin.ofNat 8 n
  if n < 8 then home d f else if n < 16 then row d f else third d f

def layout (d : Color) (v : Mode) (s : Square) : Option Piece :=
  match ((data v).2.1 >>> (3 * indexOf d s)) % 8 with
  | 0 => none
  | 1 => some ⟨d,.pawn⟩
  | 2 => some ⟨d,.knight⟩
  | 3 => some ⟨d,.bishop⟩
  | 4 => some ⟨d,.rook⟩
  | 5 => some ⟨d,.queen⟩
  | _ => some ⟨d,.king⟩

def kindAt (d : Color) (v : Mode) (s : Square) :=
  ((layout d v s).map Piece.kind).getD .king

def waitFrom (d : Color) (v : Mode) := square d ((data v).2.2.1 % 32)
def waitTo (d : Color) (v : Mode) := square d (((data v).2.2.1 / 32) % 32)
def nextWait (v : Mode) : Mode := Fin.ofNat _ ((data v).2.2.1 / 1024)

-- Response codes 0,1,2 correspond to sealed, harmless and king escape.
-- The other entries encode 3 + the source square + 32 times the next mode.
def response (d : Color) (v : Mode) (s : Square) : Nat :=
  ((data v).2.2.2 >>> (16 * indexOf d s)) % 65536
def fromCode (d : Color) (r : Nat) := square d ((r - 3) % 32)
def nextCode (r : Nat) : Mode := Fin.ofNat _ ((r - 3) / 32)
end Fortress''')
