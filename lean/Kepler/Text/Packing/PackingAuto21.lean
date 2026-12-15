/-
`Kepler.Text.PackingAuto21` — Thin re-exporting facade for the TSKAJXY packing chapter
(split into 8 cohesive submodules under `Kepler/Text/Packing/PA21/`, each ≤ 1,750 LOC
and ≤ 4 GiB peak RSS, replacing the legacy 16.5 GiB / 160 MiB `mi_p21e_euler` monolith).

All exported declaration names and types in `namespace Kepler.Text` remain 100% verbatim identical.
-/
module

public import Kepler.Text.Packing.PA21.Defs
public import Kepler.Text.Packing.PA21.GrkCell3
public import Kepler.Text.Packing.PA21.EulerGamma3
public import Kepler.Text.Packing.PA21.ConvexBisector
public import Kepler.Text.Packing.PA21.Mcell2Split
public import Kepler.Text.Packing.PA21.WedgeClosedForm
public import Kepler.Text.Packing.PA21.Mcell2VolSol
public import Kepler.Text.Packing.PA21.Tsk034Capstone

@[expose] public section
