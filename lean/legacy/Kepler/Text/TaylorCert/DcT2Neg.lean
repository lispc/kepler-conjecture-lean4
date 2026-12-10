/-
Kepler.Text.TaylorCert.DcT2Neg — lane `wt1-dcjet-adapter-w1` (2026-12-03).

**Negative controls for the `DcT2` checker on the W1DC15873 pilot.**

Each control corrupts one certificate feature and the kernel rejects it:

1. `ncCoord` — a coordinate node out of range (`coord 3` in a 3D certificate);
2. `ncSwap`  — a `mul` node's derivative slots wired to the wrong children;
3. `ncMatan` — the `MtA` `matan` literal replaced by the `MtB` arm bracket;
4. `ncSlack` — the terminal slack forged (one width unit added: the integer
   slack flips sign);
5. `ncScale` — the value scale guard forged (`V.k ≤ 100` with `V.k = 206`);
6. `ncWidth` — the width scale forged (`w 0 = wz0 · 2^-200` instead of `2^-201`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.DcT2W1DC15873

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 4096

namespace Kepler.Text.TaylorCert
namespace DcT2Neg

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.W1DC15873
open Kepler.Text.TaylorCert.DcT2
open Kepler.Text.TaylorCert.DcT2W1DC15873

/-- NC1: coordinate node 13 forced to coordinate `3` (out of range). -/
theorem ncCoord :
    t2RunIs ⟨Bbox, nodesB.set 13 ⟨1, 3, 0, none⟩⟩ Box.JTop = false := by
  decide +kernel

/-- NC2: the `JX4` `mul` node (16) wired to children `Y5`/`Y6` instead of
`Y4`/`Y4` (wrong derivative slots downstream). -/
theorem ncSwap :
    t2RunIs ⟨Bbox, nodesB.set 16 ⟨4, 14, 15, none⟩⟩ Box.JTop = false := by
  decide +kernel

/-- NC3: the `MtA` `matan` literal (node 84) replaced by the `MtB` arm bracket
(wrong `matan` arm / value bracket). -/
theorem ncMatan :
    t2RunIs ⟨Bbox, nodesB.set 84
      ⟨0, 0, 0, some (⟨Box.JMtB, fMtB, Box.JMtB_mem⟩ : T2Lit D)⟩⟩ Box.JTop = false := by
  decide +kernel

/-- NC4: the terminal slack forged — the first width scaled by `10^12` (the
integer slack flips sign: the honest slack is `1.86e182` at scale `2^-1024`). -/
theorem ncSlack :
    ¬ (0 < t2SlackZ V (G 0) (G 1) (G 2) (wz0 * 1000000000000) wz1 wz2
        DcT2W1DC15873.KW DcT2W1DC15873.KZ) := by
  decide

/-- NC5: the value scale guard forged. -/
theorem ncScale : ¬ (Pt.JTop.value.k ≤ 100) := by
  rw [Pt.ev_Top]
  norm_num

/-- NC6: the width scale forged (`2^-200` instead of `2^-201`). -/
theorem ncWidth : ¬ (w 0 = ((wz0 : ℤ) : ℝ) * (2 : ℝ) ^ (-(200 : ℤ))) := by
  norm_num [w, w0, wz0, s2]

#print axioms ncCoord
#print axioms ncSwap
#print axioms ncMatan
#print axioms ncSlack
#print axioms ncScale
#print axioms ncWidth

end DcT2Neg
end Kepler.Text.TaylorCert
