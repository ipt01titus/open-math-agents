import SharpOwn
namespace OwnCaptures.Sharp
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
theorem distinctWhite :
    (((endpoint .white).pos :: (endpoint .white).earlier).map (key .white)).Nodup := by
  decide +kernel
#print axioms distinctWhite
end OwnCaptures.Sharp
