/-
Kepler.Nli.OxCompact.WaveA.ExtCore — Zero-Mathlib Core Extension for `d4Lm` (`y4 <= 2*h0`, `hasBump = false`)
and Full-Wing Pinning Box Helper.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.OxCompact.Y4MonoCore`
(passes `forbid_heavy_imports=True`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Engines.OxCompact.Y4MonoCore

namespace Kepler.Nli.OxCompact.WaveA

open Kepler.Nli.Engines.OxCompact
open OxI

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-- Euclidean Schläfli DAG for `sqrt(Delta) * ∂F/∂y4` when `lmMask 3 = true` (`y4 <= 2*h0`)
and `hasBump = false`:
`oxDerivAlg4 cfg x - (pi/2 + atan(-dX_0 / (y3 * 2*sqrt(Delta)))) * (gchi1 * gcoef) * sqrt(Delta)`. -/
def mkOxD4LmNodes (cfg : OxDebtCfg) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let pre := derivPreludeNodes true s0 s1 s2 s3 ++ dxAllNodes -- 0..102 (103 nodes)
  let cNegG : QR := if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩
  let head : List (NNode 6) := [mkc cNegG, mkc cfg.cB]       -- 103: negG, 104: B
  let b0 := 105
  let k0 := derivCoefBlock (cfg.lmMask 0) true  0 103 104 b0; let c0 := b0 + k0.length - 1
  let b1 := b0 + k0.length
  let k1 := derivCoefBlock (cfg.lmMask 1) false 1 103 104 b1; let c1 := b1 + k1.length - 1
  let b2 := b1 + k1.length
  let k2 := derivCoefBlock (cfg.lmMask 2) false 2 103 104 b2; let c2 := b2 + k2.length - 1
  let b3 := b2 + k2.length
  let k3 := derivCoefBlock (cfg.lmMask 3) false 3 103 104 b3; let c3 := b3 + k3.length - 1
  let b4 := b3 + k3.length
  let k4 := derivCoefBlock (cfg.lmMask 4) false 4 103 104 b4; let c4 := b4 + k4.length - 1
  let b5 := b4 + k4.length
  let k5 := derivCoefBlock (cfg.lmMask 5) false 5 103 104 b5; let c5 := b5 + k5.length - 1
  let bAlg := b5 + k5.length
  let prefixNodes := pre ++ head ++ k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5
  let alg := derivAlgBody cfg 3 0 84 1 2 102 93 4 5 75 66 c0 c1 c2 c4 c5 c3 bAlg
  let idxAlg := bAlg + alg.length - 1
  let t := bAlg + alg.length
  let cG : QR := if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩
  let tail : List (NNode 6) := [
    mkc cG,                      -- t+0: gcoef
    mk2 4 47 t,                  -- t+1: alpha = gchi1 * gcoef
    mk2 4 3 48,                  -- t+2: den = y3 * (2*sqrt(Delta))
    mkc ⟨0, 0⟩,                  -- t+3: 0
    mk2 3 (t+3) 57,              -- t+4: -dX_0
    mk2 5 (t+2) 0,               -- t+5: inv(den)
    mk2 4 (t+4) (t+5),           -- t+6: v = -dX_0 / den
    mk2 11 (t+6) 0,              -- t+7: atan(v)
    mk7 0,                       -- t+8: pi/2
    mk2 2 (t+8) (t+7),           -- t+9: dih_3 = pi/2 + atan(v)
    mk2 4 (t+9) (t+1),           -- t+10: dih_3 * alpha
    mk2 4 (t+10) 38,             -- t+11: (dih_3 * alpha) * sqrt(Delta)
    mk2 3 idxAlg (t+11)          -- t+12: alg4 - (dih_3 * alpha) * sqrt(Delta)
  ]
  prefixNodes ++ alg ++ tail

def mkOxD4LmCert (cfg : OxDebtCfg) (lf : CompactLeaf) : NLICert 6 :=
  ⟨lf.lo, lf.hi, fun i => qrMid (lf.lo i) (lf.hi i), fun i => qrRad (lf.lo i) (lf.hi i),
   mkOxD4LmNodes cfg lf.s0 lf.s1 lf.s2 lf.s3⟩

noncomputable def checkD4LmLeaf (cfg : OxDebtCfg) (root : CBox6) (lf : CompactLeaf) : Bool :=
  boxSubB ⟨lf.lo, lf.hi⟩ root &&
  boxValidB lf.lo lf.hi &&
  SymK2.pCheckFuseSymK2S oxLit7P (wpOfLeaf lf) (mkOxD4LmCert cfg lf)

noncomputable def checkD4LmBatch (cfg : OxDebtCfg) (root : CBox6) (leaves : List CompactLeaf) : Bool :=
  leaves.all (checkD4LmLeaf cfg root)

/-- Pin all 4 wing coordinates (`1, 2, 4, 5`) of `b` to `2` (for `W7_6D(FULL)`). -/
def pinAllWingsBox (b : CBox6) : CBox6 :=
  wingOrbitBox b (b.hi 1) false false false false

end Kepler.Nli.OxCompact.WaveA
