/-
  Packed semantic-bridge terminal `P7` — per-graph data
  (lane `lp-data-leaf-pack-w1`, 2026-12-02).

  The hypermap literal (`P7g`) is shared by every terminal of the same graph
  (19,715 graphs for 42,889 terminals).  Hoisting it keeps the per-terminal
  semantic data leaf at ~43 KB instead of ~145 KB (measured: the literal
  costs ~101 KB of olean, far above the recon's 3 KB estimate).
-/
import Kepler.Text.LP.LPRecipeG5Bridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Kepler.Text.LP.G5

def P7g : GraphData :=
  { faces := [[0, 1, 2, 3, 4],
    [0, 4, 5, 6, 7],
    [5, 4, 3],
    [1, 0, 8],
    [8, 0, 7],
    [5, 3, 9],
    [9, 3, 2],
    [9, 2, 10],
    [10, 2, 11],
    [11, 2, 1],
    [11, 1, 8],
    [6, 5, 9],
    [8, 7, 12],
    [12, 7, 6],
    [6, 9, 10],
    [11, 8, 12],
    [10, 11, 12],
    [12, 6, 10]] }



end Kepler.Text.LP.G5
