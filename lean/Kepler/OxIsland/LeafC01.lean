-- Island-only c01 leaf: kernel `decide` on the 449-node pi4 certificate.
import Kepler.OxIsland.FastDataC01

namespace Kepler.OxIslandBridge

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- c01 real leaf (worst-slack corner), island checker, kernel decision. -/
theorem leaf_c01 : OxI.pCheckFuseTPS OxI.lit7P (OxI.wOf OxI.cert_c01_pi4) OxI.cert_c01_pi4
    = true := by
  decide +kernel

#print axioms leaf_c01

end Kepler.OxIslandBridge
