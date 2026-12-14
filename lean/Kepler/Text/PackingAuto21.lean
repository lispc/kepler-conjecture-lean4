/-
`Kepler.Text.PackingAuto21` — Thin re-exporting facade for the TSKAJXY packing chapter
(split into 8 cohesive submodules under `Kepler/Text/Packing/PA21/`, each ≤ 1,750 LOC
and ≤ 4 GiB peak RSS, replacing the legacy 16.5 GiB / 160 MiB `mi_p21e_euler` monolith).

All exported declaration names and types in `namespace Kepler.Text` remain 100% verbatim identical.
-/
import Kepler.Text.Packing.PA21.Defs
import Kepler.Text.Packing.PA21.GrkCell3
import Kepler.Text.Packing.PA21.EulerGamma3
import Kepler.Text.Packing.PA21.ConvexBisector
import Kepler.Text.Packing.PA21.Mcell2Split
import Kepler.Text.Packing.PA21.WedgeClosedForm
import Kepler.Text.Packing.PA21.Mcell2VolSol
import Kepler.Text.Packing.PA21.Tsk034Capstone
