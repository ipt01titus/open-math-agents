import PNPScanMajority

/-! Four synchronous runs recognize a violation in some restriction to a mask.
Coordinates are numbered in the order of the single read-once scan. -/
namespace ScanFiberMonitor
open ScanMajority
variable {Q : Type*}

def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Word n

abbrev Layer (Q : Type*) := (Q → Bool → Q) × Bool
abbrev Quad (Q : Type*) := Q × Q × Q × Q
abbrev Bits := Bool × Bool × Bool
def allowed (pin : Bool) (b : Bits) : Prop :=
  pin = true → (b.1 = b.2.1 ∧ b.1 = b.2.2)

def move (f : Q → Bool → Q) (q : Quad Q) (b : Bits) : Quad Q :=
  (f q.1 b.1, f q.2.1 b.2.1, f q.2.2.1 b.2.2, f q.2.2.2 (maj b.1 b.2.1 b.2.2))

def run (ps : List (Layer Q)) (q : Q) : Word ps.length → Q :=
  match ps with
  | [] => fun _ => q
  | p::rest => fun w => run rest (p.1 q w.1) w.2

def median : (n : ℕ) → Word n → Word n → Word n → Word n
  | 0, _, _, _ => ()
  | n+1, x, y, z => (maj x.1 y.1 z.1, median n x.2 y.2 z.2)

def sync (ps : List (Layer Q)) : Word ps.length → Word ps.length → Word ps.length → Prop :=
  match ps with
  | [] => fun _ _ _ => True
  | p::rest => fun x y z => allowed p.2 (x.1,y.1,z.1) ∧ sync rest x.2 y.2 z.2

def violation (bad : Quad Q → Prop) (ps : List (Layer Q)) (q : Quad Q) :=
  ∃ x y z : Word ps.length, sync ps x y z ∧
    bad (run ps q.1 x,run ps q.2.1 y,run ps q.2.2.1 z,run ps q.2.2.2 (median ps.length x y z))

def search (bad : Quad Q → Prop) : List (Layer Q) → Quad Q → Prop
  | [], q => bad q
  | p::ps, q => ∃ b : Bits, allowed p.2 b ∧ search bad ps (move p.1 q b)

theorem word_witness (bad : Quad Q → Prop) (ps : List (Layer Q)) (q : Quad Q) :
    search bad ps q ↔ violation bad ps q := by
  induction ps generalizing q with
  | nil =>
    constructor
    · exact fun h => ⟨(),(),(),trivial,h⟩
    · exact fun ⟨_,_,_,_,h⟩ => h
  | cons p ps ih =>
    constructor
    · rintro ⟨⟨a,b,c⟩,ok,h⟩
      obtain ⟨x,y,z,al,fail⟩ := (ih _).mp h
      exact ⟨(a,x),(b,y),(c,z),⟨ok,al⟩,fail⟩
    · rintro ⟨⟨a,x⟩,⟨b,y⟩,⟨c,z⟩,⟨ok,al⟩,fail⟩
      exact ⟨(a,b,c),ok,(ih _).mpr ⟨x,y,z,al,fail⟩⟩

def stepSet [DecidableEq Q] (p : Layer Q) (s : Finset (Quad Q)) : Finset (Quad Q) := by
  letI (b : Bits) : Decidable (allowed p.2 b) := by unfold allowed; infer_instance
  exact s.biUnion (fun q => (Finset.univ.filter (allowed p.2)).image (move p.1 q))

theorem lifted [DecidableEq Q] (bad : Quad Q → Prop) (ps : List (Layer Q)) (s : Finset (Quad Q)) :
    (∃ q ∈ ps.foldl (fun u p => stepSet p u) s, bad q) ↔ ∃ q ∈ s, violation bad ps q := by
  classical
  suffices hh : ∀ (ls : List (Layer Q)) (t : Finset (Quad Q)),
      (∃ q ∈ ls.foldl (fun u p => stepSet p u) t, bad q) ↔ ∃ q ∈ t, search bad ls q by
    simpa only [word_witness] using hh ps s
  intro ls
  induction ls with
  | nil => intro t; rfl
  | cons p ls ih =>
    intro t
    rw [List.foldl_cons,ih]
    simp only [stepSet,Finset.mem_biUnion,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,search]
    constructor
    · rintro ⟨u,⟨q,hq,b,hb,rfl⟩,hf⟩
      exact ⟨q,hq,b,hb,hf⟩
    · rintro ⟨q,hq,b,hb,hf⟩
      exact ⟨_,⟨q,hq,b,hb,rfl⟩,hf⟩

#print axioms word_witness
#print axioms lifted
end ScanFiberMonitor
