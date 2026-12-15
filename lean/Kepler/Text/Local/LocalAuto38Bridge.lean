/-
Kepler.Text.Local.LocalAuto38Bridge — Thin compatibility facade re-exporting
`Kepler.Text.Local.DihedralBridge` for remaining external (`LP/GeoCore/*`)
consumers. All `Kepler.Text.*` callers import `Kepler.Text.Local.DihedralBridge` directly.
-/
module

public import Kepler.Text.Local.DihedralBridge

@[expose] public section
