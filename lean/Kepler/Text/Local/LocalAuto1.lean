/-
Kepler.Text.Local.LocalAuto1 — Thin compatibility facade re-exporting the
4 semantic modules under `Kepler.Text.Local.Scs.*` for remaining external
(`Nli/*`) consumers. All `Kepler.Text.*` callers import `Scs.*` directly.
-/
module

public import Kepler.Text.Local.Scs.Defs
public import Kepler.Text.Local.Scs.MainEstimate
public import Kepler.Text.Local.Scs.ConcreteSystems
public import Kepler.Text.Local.Scs.AppendixConcl

@[expose] public section
