-- Island-only c00 leaf: kernel `decide` on the 449-node pi4 certificate.
import Kepler.OxIsland.FastData

namespace Kepler.OxIslandBridge

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- c00 real leaf, island checker, kernel decision (449 nodes). -/
theorem leaf_c00 : OxI.pCheckFuseTPS OxI.lit7P (OxI.wOf OxI.cert_c00_pi4) OxI.cert_c00_pi4
    = true := by
  decide +kernel

#print axioms leaf_c00

end Kepler.OxIslandBridge
