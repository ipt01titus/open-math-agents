import RCValid
import RCD5
namespace RamseyCensus
def seven : Array Code := #[#[8784,4512,22848,13952,7425,11778,33797,18442,40982,49193,16504,32948,65566,65833,67204,68416,61440],#[21072,49568,19264,34432,11521,7682,41989,14346,4118,8237,16504,32948,65953,66256,66567,67658,61440],#[41552,37280,34624,6784,17665,11778,22533,25610,10262,16429,180,33128,65610,65953,66256,67591,61440],#[41552,37280,10048,39552,21761,11778,22533,25610,2070,16429,32948,360,65626,65701,66256,66571,61440],#[41552,37280,10048,6784,21761,11778,22533,25610,2070,16429,32948,33128,65626,65701,66256,68611,61440],#[21072,49568,19264,34688,11521,7682,41989,14346,4126,8237,16504,32948,65953,66256,66567,67658,61440],#[17104,37280,23104,6016,7425,11778,41989,10251,24602,32813,16504,32948,65566,66016,66821,68162,61440]]
theorem concrete13 : Checks 5 13 c5_13[0] := by unfold Checks; decide +kernel
theorem concrete17 : ∀ i : Fin seven.size, Checks 6 17 seven[i] := by unfold Checks; decide +kernel
theorem distinct17 : ∀ i j : Fin seven.size, i ≠ j → signature 17 seven[i] ≠ signature 17 seven[j] := by
  decide +kernel
theorem no_duplicate17 {i j : Fin seven.size} (ne : i ≠ j) (p : Equiv.Perm (Fin 17)) :
    ¬ (∀ a b : Fin 17, edge seven[i] a b = edge seven[j] (p a) (p b)) :=
  fun eq => distinct17 i j ne (signature_perm p eq)
#print axioms concrete13
#print axioms concrete17
#print axioms no_duplicate17
end RamseyCensus
