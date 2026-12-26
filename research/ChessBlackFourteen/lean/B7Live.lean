import B7Final
import LiveTrace

namespace ChessB7Counterexample
open ChessB7Rules ChessB7Decisions ChessB7Live
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem all_moves_legal : route initial.pos moves := by
  rw [initial_eq]
  simp only [moves,route,step00, step01, step02, step03, step04, step05, step06, step07, step08, step09, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19, step20, step21, step22, step23, step24, step25, step26, step27, step28, step29, step30, step31, step32, step33, step34, step35, step36, step37, step38]
  exact ⟨legal00, legal01, legal02, legal03, legal04, legal05, legal06, legal07, legal08, legal09, legal10, legal11, legal12, legal13, legal14, legal15, legal16, legal17, legal18, legal19, legal20, legal21, legal22, legal23, legal24, legal25, legal26, legal27, legal28, legal29, legal30, legal31, legal32, legal33, legal34, legal35, legal36, legal37, legal38, rfl, final_mate⟩

def charged (p : Position) : List Move → Prop
  | [] => True
  | m::ms => (landed p m ↔ ms.length ∈ [4,2,0]) ∧ (hit p m ↔ ms.length ∈ [4,2,0]) ∧ charged (play p m) ms

theorem all_charges : moves.length = 39 ∧ charged initial.pos moves := by
  refine ⟨rfl,?_⟩
  rw [initial_eq]
  simp only [charged,moves,step00, step01, step02, step03, step04, step05, step06, step07, step08, step09, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19, step20, step21, step22, step23, step24, step25, step26, step27, step28, step29, step30, step31, step32, step33, step34, step35, step36, step37]
  exact ⟨charge00.1, charge00.2, charge01.1, charge01.2, charge02.1, charge02.2, charge03.1, charge03.2, charge04.1, charge04.2, charge05.1, charge05.2, charge06.1, charge06.2, charge07.1, charge07.2, charge08.1, charge08.2, charge09.1, charge09.2, charge10.1, charge10.2, charge11.1, charge11.2, charge12.1, charge12.2, charge13.1, charge13.2, charge14.1, charge14.2, charge15.1, charge15.2, charge16.1, charge16.2, charge17.1, charge17.2, charge18.1, charge18.2, charge19.1, charge19.2, charge20.1, charge20.2, charge21.1, charge21.2, charge22.1, charge22.2, charge23.1, charge23.2, charge24.1, charge24.2, charge25.1, charge25.2, charge26.1, charge26.2, charge27.1, charge27.2, charge28.1, charge28.2, charge29.1, charge29.2, charge30.1, charge30.2, charge31.1, charge31.2, charge32.1, charge32.2, charge33.1, charge33.2, charge34.1, charge34.2, charge35.1, charge35.2, charge36.1, charge36.2, charge37.1, charge37.2, charge38.1, charge38.2, trivial⟩

theorem trace_eq : trace initial.pos moves = positions ++ [p39] := by
  simp only [initial_eq,trace,moves,positions,step00, step01, step02, step03, step04, step05, step06, step07, step08, step09, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19, step20, step21, step22, step23, step24, step25, step26, step27, step28, step29, step30, step31, step32, step33, step34, step35, step36, step37, step38,List.cons_append,List.nil_append]

theorem distinct_all : (((positions ++ [p39]).reverse).map key).Nodup := by decide

theorem live_example : Live initial moves := by
  apply certify key (fun h => key_same h) initial moves all_moves_legal
  · rw [trace_history,trace_eq]
    simpa [initial] using distinct_all
  · decide

#print axioms all_moves_legal
#print axioms all_charges
#print axioms distinct_all
#print axioms live_example
end ChessB7Counterexample
