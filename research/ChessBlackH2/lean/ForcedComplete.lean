import ForcedHistory
import ForcedBlack
import ForcedWhite
import ForcedBlackKey
import ForcedWhiteKey
namespace OwnCaptures.Forced
open OMA.S_wp_first_move_advantage_in_chess

/-- Both games in ForcedRecapture.pgn are certified, including the prefixes.
The forced loss is at the indicated check. The prefix is cooperative. -/
theorem complete (d : Color) : Result d := by
  cases d with
  | black => exact realize .black movesBlack posBlack keysBlack
  | white => exact realize .white movesWhite posWhite keysWhite

#print axioms complete
end OwnCaptures.Forced
