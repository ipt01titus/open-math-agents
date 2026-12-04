import ChessGuardedFortress

/-! A king policy for a second pawn structure. White keeps its knight on e2
and bishop on b5. Only its king moves, among e3, f3, g3 and f2. -/
namespace ChessGuardedMixed
open OMA.S_wp_first_move_advantage_in_chess ChessGuardedFortress

abbrev Index := Square × Fin 4 × Bool

def king : Fin 4 → Square
  | 0 => (4,2)
  | 1 => (5,2)
  | 2 => (6,2)
  | 3 => (5,1)

def fixed (s : Square) : Option Piece :=
  match s.1.val, s.2.val with
  | 0,3 | 2,2 | 6,4 | 7,3 => some ⟨.white,.pawn⟩
  | 0,4 | 2,3 | 7,4 => some ⟨.black,.pawn⟩
  | 4,1 => some ⟨.white,.knight⟩
  | 1,4 => some ⟨.white,.bishop⟩
  | _,_ => none

def state (i : Index) : Position where
  board := fun s => if s = i.1 then some ⟨.black,.king⟩ else
    if s = king i.2.1 then some ⟨.white,.king⟩ else fixed s
  turn := if i.2.2 then .white else .black
  castleShort := fun _ => false
  castleLong := fun _ => false
  enPassant := none

/-- Two rows for each white king square (Black to move, then White). Within
each row the black king runs a1 through h8. Dots exclude a state, x accepts
a Black node, and digits 1–4 name the destination of the white king. -/
def table : Array (Array Char) := #[
  "x...x...x.x.....x........x........xxx...xxxxxxxxxxxxxxxxxxxxxxxx".toList.toArray,
  "22.2.2..22......22................2222...2.22.2.222.22222222.222".toList.toArray,
  "xx.x.x..xx......xx.x.....x........xxxx..xxxxxxxxxxxxxxxxxxxxxxxx".toList.toArray,
  "34..1..33434....34................3333...3.33.3.333.33333333.333".toList.toArray,
  "x......xx.x.....x........x........xxxx..xxxxxxxxxxxxxxxxxxxxxxxx".toList.toArray,
  "22.2.2..22.4....22.2........4.....2222...2.22.2.222.22222222.222".toList.toArray,
  "xx......xx.x....xx.......x..x.....x.....xxxxxxxxxxxxxxxxxxxxxxxx".toList.toArray,
  "32.2...3323.....32.2..............3333...3.33.3.333.33333333.333".toList.toArray]

def label (i : Index) : Char :=
  (table[2*i.2.1.val + i.2.2.toNat]!)[i.1.1.val + 8*i.1.2.val]!

def choice (i : Index) : Fin 4 :=
  match label i with
  | '1' => 0
  | '2' => 1
  | '3' => 2
  | _ => 3

def policy : Policy Index where
  defender := .white
  state := state
  allowed := fun i => label i != '.'
  choice := fun i => ⟨king i.2.1,king (choice i),none⟩
  successor := fun i m => if i.2.2 then (i.1,choice i,false) else (m.dst,i.2.1,true)

theorem nonloss_of_checked (g : Game) {i : Index} (cert : ∀ j, check policy j = true)
    (ok : policy.allowed i = true) (pos : g.pos = state i) :
    Guarantees .white (ChessBoundedSearch.nonloss .white) g :=
  ChessGuardedFortress.nonloss policy cert g ⟨i,ok,pos⟩

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem file0 : ∀ r : Fin 8, ∀ k : Fin 4, ∀ t : Bool,
    check policy ((0,r),k,t) = true := by decide

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem file1 : ∀ r : Fin 8, ∀ k : Fin 4, ∀ t : Bool,
    check policy ((1,r),k,t) = true := by decide

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem file2 : ∀ r : Fin 8, ∀ k : Fin 4, ∀ t : Bool,
    check policy ((2,r),k,t) = true := by decide

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem file3 : ∀ r : Fin 8, ∀ k : Fin 4, ∀ t : Bool,
    check policy ((3,r),k,t) = true := by decide

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem file4 : ∀ r : Fin 8, ∀ k : Fin 4, ∀ t : Bool,
    check policy ((4,r),k,t) = true := by decide

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem file5 : ∀ r : Fin 8, ∀ k : Fin 4, ∀ t : Bool,
    check policy ((5,r),k,t) = true := by decide

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem file6 : ∀ r : Fin 8, ∀ k : Fin 4, ∀ t : Bool,
    check policy ((6,r),k,t) = true := by decide

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem file7 : ∀ r : Fin 8, ∀ k : Fin 4, ∀ t : Bool,
    check policy ((7,r),k,t) = true := by decide

theorem certified (i : Index) : check policy i = true := by
  obtain ⟨⟨f,r⟩,k,t⟩ := i
  fin_cases f
  · exact file0 r k t
  · exact file1 r k t
  · exact file2 r k t
  · exact file3 r k t
  · exact file4 r k t
  · exact file5 r k t
  · exact file6 r k t
  · exact file7 r k t

theorem nonloss (g : Game) {i : Index} (ok : policy.allowed i = true) (pos : g.pos = state i) :
    Guarantees .white (ChessBoundedSearch.nonloss .white) g :=
  nonloss_of_checked g certified ok pos

#print axioms certified
#print axioms nonloss
end ChessGuardedMixed
