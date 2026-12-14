/-
  PackingAuto22: port of `scripts/packing/counting_spheres.hl` (Flyspeck chapter
  HOL provenance: Ysskqoy.hl, fan_defs.hl, pack1.hl, scripts/packing/counting_spheres.hl, sphere.hl
-/

import Kepler.Text.PackingAuto2
import Kepler.Text.PackingAuto3
import Kepler.Text.PackingAuto5
import Kepler.Text.PackingAuto6
import Kepler.Text.PackingAuto7
import Kepler.Text.PackingAuto8
import Kepler.Text.PackingAuto10
import Kepler.Text.PackingAuto11
import Kepler.Text.PackingAuto12
import Kepler.Text.PackingAuto13
import Kepler.Text.PackingAuto15
import Kepler.Text.Polytope
import Kepler.Text.P22EdgeCount
import Kepler.Text.IneqClosureDefs
import Kepler.Text.PolyAuto7
import Kepler.Text.Fan.GaussBonnet.ConformingBridge
import Mathlib
import Kepler.Text.PackingAuto22.Part01
import Kepler.Text.PackingAuto22.Part02
import Kepler.Text.PackingAuto22.Part03

set_option maxHeartbeats 5000000
set_option linter.unusedVariables false

