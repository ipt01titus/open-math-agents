import SharpOwn
namespace OwnCaptures.Sharp
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
theorem distinctBlack :
    (((endpoint .black).pos :: (endpoint .black).earlier).map (key .black)).Nodup := by
  decide +kernel
#print axioms distinctBlack
end OwnCaptures.Sharp
