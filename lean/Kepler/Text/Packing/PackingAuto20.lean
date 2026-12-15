/-
Kepler.Text.Packing.PackingAuto20 — Thin compatibility facade re-exporting the
3 semantic modules under `Kepler.Text.Packing.Tskajxy.*` for remaining external
(`Nli/*`) consumers. All `Kepler.Text.*` callers import `Tskajxy.*` directly.
-/
module

public import Kepler.Text.Packing.Tskajxy.SolidTriangle
public import Kepler.Text.Packing.Tskajxy.Cell4Gamma
public import Kepler.Text.Packing.Tskajxy.Cell3Gamma

@[expose] public section
