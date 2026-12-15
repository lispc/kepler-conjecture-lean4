module

public import Kepler.Text.Hypermap.Defs
public import Kepler.Text.Hypermap.Walkup
public import Kepler.Text.Hypermap.WalkupOrbits
public import Kepler.Text.Hypermap.Planarity
public import Kepler.Text.Hypermap.Moebius
public import Kepler.Text.Hypermap.Loops
public import Kepler.Text.Hypermap.Quotient

@[expose] public section

/-!
# Combinatorial Hypermaps (`Kepler.Text.Hypermap.Part01` Facade)

Thin compatibility re-export facade for the modularized combinatorial hypermap
library (`Defs`, `Walkup`, `WalkupOrbits`, `Planarity`, `Moebius`, `Loops`,
`Quotient`), preserving import compatibility for all downstream modules.
-/
