/-
Kepler.Text.Packing.PackingAuto2 — Thin compatibility facade re-exporting the
4 semantic modules under `Kepler.Text.Packing.PackDefs.*` for remaining external
(`Nli/*`, `LP/*`) consumers. All `Kepler.Text.*` callers import `PackDefs.*` directly.
-/
module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.PackDefs.VoronoiHalfspace
public import Kepler.Text.Packing.PackDefs.PolytopeGltvhum
public import Kepler.Text.Packing.PackDefs.DuunhorOapvion

@[expose] public section
