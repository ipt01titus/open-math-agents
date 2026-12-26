import ConcreteEquivalence
import MateChecker

/-! Small, real chess sanity checks of the certificate format.
The graph is not a certificate covering the initial chess position. -/
namespace ChessStaticThreshold
open ChessB7Rules ChessB7Decisions
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def kingPair (w b : Square) : Position :=
  ⟨(fun s => if s = w then some ⟨.white,.king⟩
              else if s = b then some ⟨.black,.king⟩ else none),
    .white,(fun _ => false),(fun _ => false),none⟩

def clockDemoRoot : Position := kingPair (4,0) (4,7)
def clockDemo : List ClockRow :=
  ⟨clockDemoRoot,99⟩ :: (legalMoves clockDemoRoot).map fun m =>
    ⟨play clockDemoRoot m,100⟩

theorem clock_demo_checked : clockGraphB clockDemo = true := by decide

theorem clock_demo_safe : Safe clockDemoRoot 99 := by
  apply clockGraph_sound clockDemo clock_demo_checked
  exact ⟨⟨clockDemoRoot,99⟩,by simp [clockDemo],rfl,by decide⟩

-- Arbitrarily many lower-half moves: the 64 rows are all placements
-- of the White king on ranks 1..4 and the Black king on d8/e8.
-- After a White landing on rank 5 the last landing is spent; otherwise
-- the checker finds a Black king move between d8 and e8.
def kingLandingDemo : List LandingRow :=
  (allSq22.filter fun s => decide (s.2.val < 4)).flatMap fun w =>
    [⟨kingPair w (3,7),1,0⟩,⟨kingPair w (4,7),1,0⟩]

#eval IO.println ("clock graph rows=" ++ toString clockDemo.length ++
  " checked=" ++ toString (clockGraphB clockDemo))
#eval IO.println ("landing graph rows=" ++ toString kingLandingDemo.length ++
  " checked=" ++ toString (landingGraphB kingLandingDemo))

#print axioms clock_demo_safe
end ChessStaticThreshold
