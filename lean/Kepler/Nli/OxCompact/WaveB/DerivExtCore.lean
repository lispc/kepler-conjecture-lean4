/-
Kepler.Nli.OxCompact.WaveB.DerivExtCore — Zero-Mathlib Core Extension for Linear-Region
`y4` (`lmMask 3 = true`) and `y1` (`lmMask 0 = true`) Euclidean Schläfli Derivative Checkers.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.OxCompact.Y4MonoCore`.
All Wave B `d4Lin` / `d1Lin` derivative shards import ONLY this module (via `Cfg.lean`),
keeping shard startup at ~0.2 s / <400 MiB RSS.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Engines.OxCompact.Y4MonoCore

namespace Kepler.Nli.OxCompact.WaveB

open Kepler.Nli.Engines.OxCompact
open OxI

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-- Extended derivative modes for linear `lmfun` regions (`y4 <= 2*h0` and `y1 <= 2*h0`):
- `d4Lin`: `sqrt(Delta) * ∂F/∂y4` when `lmMask 3 = true` (1 sqrt, 1 atan via `pi/2 + atan(-dX_0 / (2*y3*sqrt(Delta)))`)
- `d1Lin`: `sqrt(Delta) * ∂F/∂y1` when `lmMask 0 = true` (1 sqrt, 1 atan via `pi/2 + atan(-dX_3 / (2*y0*sqrt(Delta)))`) -/
inductive OxDerivExtMode where
  | d4Lin
  | d1Lin
  deriving DecidableEq

/-- Append the 11-node exact `dih_3` or `dih_0` linear-`lmfun` derivative term onto
`mkOxDerivNodes .d4Full` (for `.d4Lin`) or `mkOxDerivNodes .d1` (for `.d1Lin`).
Uses only ops `{0..7, 11}` and pre-packed tag-7 constants `{0, 5}` already in `OxCompact.Core`. -/
def mkOxDerivExtNodes (mode : OxDerivExtMode) (cfg : OxDebtCfg) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let cG : QR := if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩
  match mode with
  | .d4Lin =>
      let base := mkOxDerivNodes .d4Full cfg s0 s1 s2 s3
      let t := base.length
      base ++ [
        mkc cG,                  -- t+0: gR
        mk2 4 47 t,              -- t+1: alpha = gchi1 * gR
        mk2 3 12 57,             -- t+2: 0 - dX_0
        mk2 4 3 48,              -- t+3: den = y3 * (2 * sqrt(Delta))
        mk2 5 (t + 3) 0,         -- t+4: inv(den)
        mk2 4 (t + 2) (t + 4),   -- t+5: (-dX_0) * inv(den)
        mk2 11 (t + 5) 0,        -- t+6: atan((-dX_0) / den)
        mk2 2 43 (t + 6),        -- t+7: dih_3 = pi/2 + atan(...)
        mk2 4 (t + 7) (t + 1),   -- t+8: dih_3 * alpha
        mk2 4 (t + 8) 38,        -- t+9: (dih_3 * alpha) * sqrt(Delta)
        mk2 3 (t - 1) (t + 9)    -- t+10: d4Full - (dih_3 * alpha) * sqrt(Delta)
      ]
  | .d1Lin =>
      let base := mkOxDerivNodes .d1 cfg s0 s1 s2 s3
      let t := base.length
      base ++ [
        mkc cG,                  -- t+0: gR
        mk2 4 47 t,              -- t+1: alpha = gchi1 * gR
        mk2 3 12 84,             -- t+2: 0 - dX_3
        mk2 4 0 48,              -- t+3: den = y0 * (2 * sqrt(Delta))
        mk2 5 (t + 3) 0,         -- t+4: inv(den)
        mk2 4 (t + 2) (t + 4),   -- t+5: (-dX_3) * inv(den)
        mk2 11 (t + 5) 0,        -- t+6: atan((-dX_3) / den)
        mk2 2 43 (t + 6),        -- t+7: dih_0 = pi/2 + atan(...)
        mk2 4 (t + 7) (t + 1),   -- t+8: dih_0 * alpha
        mk2 4 (t + 8) 38,        -- t+9: (dih_0 * alpha) * sqrt(Delta)
        mk2 3 (t - 1) (t + 9)    -- t+10: d1 - (dih_0 * alpha) * sqrt(Delta)
      ]

def mkOxDerivExtCert (mode : OxDerivExtMode) (cfg : OxDebtCfg) (lf : CompactLeaf) : NLICert 6 :=
  ⟨lf.lo, lf.hi, fun i => qrMid (lf.lo i) (lf.hi i), fun i => qrRad (lf.lo i) (lf.hi i),
   mkOxDerivExtNodes mode cfg lf.s0 lf.s1 lf.s2 lf.s3⟩

noncomputable def checkDerivExtLeaf (mode : OxDerivExtMode) (cfg : OxDebtCfg) (root : CBox6)
    (lf : CompactLeaf) : Bool :=
  boxSubB ⟨lf.lo, lf.hi⟩ root &&
  boxValidB lf.lo lf.hi &&
  SymK2.pCheckFuseSymK2S oxLit7P (wpOfLeaf lf) (mkOxDerivExtCert mode cfg lf)

noncomputable def checkDerivExtBatch (mode : OxDerivExtMode) (cfg : OxDebtCfg) (root : CBox6)
    (leaves : List CompactLeaf) : Bool :=
  leaves.all (checkDerivExtLeaf mode cfg root)

end Kepler.Nli.OxCompact.WaveB
