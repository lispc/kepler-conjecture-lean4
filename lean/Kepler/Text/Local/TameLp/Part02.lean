module

public import Kepler.Text.Local.TameLp.LpFanYKit
public import Kepler.Text.Local.TameLp.RestrictedCycle
public import Kepler.Text.Local.TameLp.RestrictedDih2k
public import Kepler.Text.Local.TameLp.ConvexLocalAssembly

@[expose] public section

/-!
# Tame Hypermap and LP Bridge Part 2 (`Kepler.Text.Local.TameLp.Part02` Facade)

Thin compatibility re-export facade for the modularized `TameLp` Part 2 library
(`LpFanYKit`, `RestrictedCycle`, `RestrictedDih2k`, `ConvexLocalAssembly`),
preserving import compatibility for all downstream `Text` and `LP` consumers.
-/
