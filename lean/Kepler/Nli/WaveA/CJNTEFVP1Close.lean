/-
Kepler.Nli.WaveA.CJNTEFVP1Close — lane `kc-wave-a-w1` (2026-12-01). Item 1b asset.

Re-homes the G4 certificate assembly of the in-repo 43-shard JNTEFVP 1 case
(`lean/Kepler/Interval/Cases/CJNTEFVP_1/`, 3,142 inline kernel-`decide` leaves)
from the legacy module `Kepler.Interval.Cases.CJNTEFVP_1`
(`lean/legacy/.../CJNTEFVP_1.lean`, not compiled in any cone): the Tree/covers/
box-sub/end-to-end block is extracted VERBATIM (byte-identical modulo the four
declaration renames cTree/cCovers/cSub/cPos and the namespace re-homing;
generator `gen_cjnt_close.py` asserts the extraction spans), and a bridge to
the `lp_ineqs` #126 box statement (`lpIneqStatement_126`, `deltaX4 > 0` on
`[4, (2*h0)^2]^5 × [8, (4*h0)^2]`) is appended.

Dyadic endpoints of `CJNTEFVP_1Box` are outward roundings of the decimal box:
4 = 4 exact, `213084065 * 2^(-25) = 6.35040000081...` ≥ `(2.52)^2 = 6.3504`,
`27274760317 * 2^(-30) = 25.40160000045...` ≥ `(5.04)^2 = 25.4016`, and
`evalReal CJNTEFVP_1Expr ρ = deltaX4 (ρ 0) … (ρ 5)` (ring; `deltaX4` body is
`-x2*x3 - x1*x4 + x2*x5 + x3*x6 - x5*x6 + x1*(-x1+x2+x3-x4+x5+x6)`, identical
to the RPN prog).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; the only `set_option`s
are the two inherited verbatim from the legacy assembly (heartbeat/recdepth
headroom for the 3,142-leaf literal, same values the legacy file used).
-/
import Kepler.Interval.Cases.CJNTEFVP_1.Shard1
import Kepler.Interval.Cases.CJNTEFVP_1.Shard2
import Kepler.Interval.Cases.CJNTEFVP_1.Shard3
import Kepler.Interval.Cases.CJNTEFVP_1.Shard4
import Kepler.Interval.Cases.CJNTEFVP_1.Shard5
import Kepler.Interval.Cases.CJNTEFVP_1.Shard6
import Kepler.Interval.Cases.CJNTEFVP_1.Shard7
import Kepler.Interval.Cases.CJNTEFVP_1.Shard8
import Kepler.Interval.Cases.CJNTEFVP_1.Shard9
import Kepler.Interval.Cases.CJNTEFVP_1.Shard10
import Kepler.Interval.Cases.CJNTEFVP_1.Shard11
import Kepler.Interval.Cases.CJNTEFVP_1.Shard12
import Kepler.Interval.Cases.CJNTEFVP_1.Shard13
import Kepler.Interval.Cases.CJNTEFVP_1.Shard14
import Kepler.Interval.Cases.CJNTEFVP_1.Shard15
import Kepler.Interval.Cases.CJNTEFVP_1.Shard16
import Kepler.Interval.Cases.CJNTEFVP_1.Shard17
import Kepler.Interval.Cases.CJNTEFVP_1.Shard18
import Kepler.Interval.Cases.CJNTEFVP_1.Shard19
import Kepler.Interval.Cases.CJNTEFVP_1.Shard20
import Kepler.Interval.Cases.CJNTEFVP_1.Shard21
import Kepler.Interval.Cases.CJNTEFVP_1.Shard22
import Kepler.Interval.Cases.CJNTEFVP_1.Shard23
import Kepler.Interval.Cases.CJNTEFVP_1.Shard24
import Kepler.Interval.Cases.CJNTEFVP_1.Shard25
import Kepler.Interval.Cases.CJNTEFVP_1.Shard26
import Kepler.Interval.Cases.CJNTEFVP_1.Shard27
import Kepler.Interval.Cases.CJNTEFVP_1.Shard28
import Kepler.Interval.Cases.CJNTEFVP_1.Shard29
import Kepler.Interval.Cases.CJNTEFVP_1.Shard30
import Kepler.Interval.Cases.CJNTEFVP_1.Shard31
import Kepler.Interval.Cases.CJNTEFVP_1.Shard32
import Kepler.Interval.Cases.CJNTEFVP_1.Shard33
import Kepler.Interval.Cases.CJNTEFVP_1.Shard34
import Kepler.Interval.Cases.CJNTEFVP_1.Shard35
import Kepler.Interval.Cases.CJNTEFVP_1.Shard36
import Kepler.Interval.Cases.CJNTEFVP_1.Shard37
import Kepler.Interval.Cases.CJNTEFVP_1.Shard38
import Kepler.Interval.Cases.CJNTEFVP_1.Shard39
import Kepler.Interval.Cases.CJNTEFVP_1.Shard40
import Kepler.Interval.Cases.CJNTEFVP_1.Shard41
import Kepler.Interval.Cases.CJNTEFVP_1.Shard42
import Kepler.Interval.Cases.CJNTEFVP_1.Shard43
import Kepler.Text.SphereKit
import Kepler.Text.PackingAuto2

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Kepler.Nli.WaveA.CJNT

open Kepler.Interval.Cases Kepler.Interval BBTree Kepler.Text

/-- The certificate tree, assembled from 43 shard subtrees. -/
def cTree : BBTree 6 CJNTEFVP_1Expr :=
  (.node ![⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨27274760317, -30⟩⟩] 5 (.node ![⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨35864694909, -31⟩⟩] 5 (.node ![⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨53044564093, -32⟩⟩] 5 (.node ![⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 0 (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 1 (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 2 (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 3 CJNTEFVP_1Shard1Tree (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 4 (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 5 (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨8, 0⟩, ⟨156123779197, -34⟩⟩] 0 CJNTEFVP_1Shard2Tree CJNTEFVP_1Shard3Tree) CJNTEFVP_1Shard4Tree) (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 5 (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨156123779197, -34⟩⟩] 0 CJNTEFVP_1Shard5Tree CJNTEFVP_1Shard6Tree) CJNTEFVP_1Shard7Tree))) CJNTEFVP_1Shard8Tree) (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 2 (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 3 CJNTEFVP_1Shard9Tree (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 4 CJNTEFVP_1Shard10Tree CJNTEFVP_1Shard11Tree)) CJNTEFVP_1Shard12Tree)) (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 1 (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 2 (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 3 CJNTEFVP_1Shard13Tree (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 4 (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 5 (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨8, 0⟩, ⟨156123779197, -34⟩⟩] 0 CJNTEFVP_1Shard14Tree (.node ![⟨⟨773469923, -27⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨8, 0⟩, ⟨156123779197, -34⟩⟩] 1 (.node ![⟨⟨773469923, -27⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨615737249, -27⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨8, 0⟩, ⟨156123779197, -34⟩⟩] 2 (.node ![⟨⟨773469923, -27⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨615737249, -27⟩⟩, ⟨⟨4, 0⟩, ⟨615737249, -27⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨8, 0⟩, ⟨156123779197, -34⟩⟩] 3 CJNTEFVP_1Shard15Tree CJNTEFVP_1Shard16Tree) CJNTEFVP_1Shard17Tree) CJNTEFVP_1Shard18Tree)) CJNTEFVP_1Shard19Tree) (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 5 (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨156123779197, -34⟩⟩] 0 CJNTEFVP_1Shard20Tree (.node ![⟨⟨773469923, -27⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨156123779197, -34⟩⟩] 1 CJNTEFVP_1Shard21Tree CJNTEFVP_1Shard22Tree)) CJNTEFVP_1Shard23Tree))) CJNTEFVP_1Shard24Tree) (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 2 (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 3 CJNTEFVP_1Shard25Tree (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨8, 0⟩, ⟨87404302461, -33⟩⟩] 4 CJNTEFVP_1Shard26Tree CJNTEFVP_1Shard27Tree)) CJNTEFVP_1Shard28Tree))) (.node ![⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨87404302461, -33⟩, ⟨53044564093, -32⟩⟩] 0 (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨87404302461, -33⟩, ⟨53044564093, -32⟩⟩] 1 (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨87404302461, -33⟩, ⟨53044564093, -32⟩⟩] 2 (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨87404302461, -33⟩, ⟨53044564093, -32⟩⟩] 3 CJNTEFVP_1Shard29Tree (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨87404302461, -33⟩, ⟨53044564093, -32⟩⟩] 4 CJNTEFVP_1Shard30Tree CJNTEFVP_1Shard31Tree)) CJNTEFVP_1Shard32Tree) CJNTEFVP_1Shard33Tree) (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨87404302461, -33⟩, ⟨53044564093, -32⟩⟩] 1 (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨87404302461, -33⟩, ⟨53044564093, -32⟩⟩] 2 (.node ![⟨⟨347301793, -26⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨87404302461, -33⟩, ⟨53044564093, -32⟩⟩] 3 CJNTEFVP_1Shard34Tree CJNTEFVP_1Shard35Tree) CJNTEFVP_1Shard36Tree) CJNTEFVP_1Shard37Tree))) (.node ![⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨53044564093, -32⟩, ⟨35864694909, -31⟩⟩] 5 (.node ![⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨53044564093, -32⟩, ⟨124773953911, -33⟩⟩] 0 (.node ![⟨⟨4, 0⟩, ⟨347301793, -26⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨53044564093, -32⟩, ⟨124773953911, -33⟩⟩] 1 CJNTEFVP_1Shard38Tree CJNTEFVP_1Shard39Tree) CJNTEFVP_1Shard40Tree) CJNTEFVP_1Shard41Tree)) (.node ![⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩, ⟨⟨35864694909, -31⟩, ⟨27274760317, -30⟩⟩] 5 CJNTEFVP_1Shard42Tree CJNTEFVP_1Shard43Tree))


/-- Covering: per-shard `coversB` certificates glued by `splitOKB`
on the 43-way skeleton. -/
theorem cCovers : cTree.covers :=
  ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard1Covers, ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard2Covers, CJNTEFVP_1Shard3Covers⟩, CJNTEFVP_1Shard4Covers⟩, ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard5Covers, CJNTEFVP_1Shard6Covers⟩, CJNTEFVP_1Shard7Covers⟩⟩⟩, CJNTEFVP_1Shard8Covers⟩, ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard9Covers, ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard10Covers, CJNTEFVP_1Shard11Covers⟩⟩, CJNTEFVP_1Shard12Covers⟩⟩, ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard13Covers, ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard14Covers, ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard15Covers, CJNTEFVP_1Shard16Covers⟩, CJNTEFVP_1Shard17Covers⟩, CJNTEFVP_1Shard18Covers⟩⟩, CJNTEFVP_1Shard19Covers⟩, ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard20Covers, ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard21Covers, CJNTEFVP_1Shard22Covers⟩⟩, CJNTEFVP_1Shard23Covers⟩⟩⟩, CJNTEFVP_1Shard24Covers⟩, ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard25Covers, ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard26Covers, CJNTEFVP_1Shard27Covers⟩⟩, CJNTEFVP_1Shard28Covers⟩⟩⟩, ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard29Covers, ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard30Covers, CJNTEFVP_1Shard31Covers⟩⟩, CJNTEFVP_1Shard32Covers⟩, CJNTEFVP_1Shard33Covers⟩, ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard34Covers, CJNTEFVP_1Shard35Covers⟩, CJNTEFVP_1Shard36Covers⟩, CJNTEFVP_1Shard37Covers⟩⟩⟩, ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard38Covers, CJNTEFVP_1Shard39Covers⟩, CJNTEFVP_1Shard40Covers⟩, CJNTEFVP_1Shard41Covers⟩⟩, ⟨splitOKB_sound (by decide), CJNTEFVP_1Shard42Covers, CJNTEFVP_1Shard43Covers⟩⟩


/-- Box containment is reflexive here (tree root = target box). -/
theorem cSub : boxSub CJNTEFVP_1Box cTree.box := by
  intro i
  fin_cases i <;> exact ⟨by decide, by decide⟩


/-- End-to-end: the case expression is strictly positive on the whole box. -/
theorem cPos (ρ : Fin 6 → ℝ) (hρ : boxMem CJNTEFVP_1Box ρ) :
    0 < (CJNTEFVP_1Expr).evalReal ρ :=
  bb_sound cTree CJNTEFVP_1Box cCovers cSub ρ hρ



/-! ## Statement-126 bridge (`lpIneqStatement_126` shape) -/

/-- `lpIneqStatement_126`-shaped discharge: leaf positivity implies
`deltaX4 > 0` on the decimal box.  The bank wiring instantiates this at
`cPos`; the bank module itself is deliberately not imported here. -/
theorem cjnt_bridge_126
    (hpos : ∀ ρ : Fin 6 → ℝ, boxMem CJNTEFVP_1Box ρ →
      0 < (CJNTEFVP_1Expr).evalReal ρ) :
    ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      ((4 : ℝ) ≤ x1 ∧ x1 ≤ ((2 : ℝ) * Kepler.Text.h0) ^ (2 : ℕ)) →
      ((4 : ℝ) ≤ x2 ∧ x2 ≤ ((2 : ℝ) * Kepler.Text.h0) ^ (2 : ℕ)) →
      ((4 : ℝ) ≤ x3 ∧ x3 ≤ ((2 : ℝ) * Kepler.Text.h0) ^ (2 : ℕ)) →
      ((4 : ℝ) ≤ x4 ∧ x4 ≤ ((2 : ℝ) * Kepler.Text.h0) ^ (2 : ℕ)) →
      ((4 : ℝ) ≤ x5 ∧ x5 ≤ ((2 : ℝ) * Kepler.Text.h0) ^ (2 : ℕ)) →
      ((8 : ℝ) ≤ x6 ∧ x6 ≤ ((4 : ℝ) * Kepler.Text.h0) ^ (2 : ℕ)) →
      ((Kepler.Text.deltaX4 x1 x2 x3 x4 x5 x6) > (0 : ℝ)) := by
  intro x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6
  have h52 : ((2 : ℝ) * Kepler.Text.h0) = 2.52 := by norm_num [Kepler.Text.h0]
  have h504 : ((4 : ℝ) * Kepler.Text.h0) = 5.04 := by norm_num [Kepler.Text.h0]
  rw [h52] at h1 h2 h3 h4 h5
  rw [h504] at h6
  have hub : ((2.52 : ℝ) ^ (2 : ℕ) = 6.3504) := by norm_num
  have hub6 : ((5.04 : ℝ) ^ (2 : ℕ) = 25.4016) := by norm_num
  rw [hub] at h1 h2 h3 h4 h5
  rw [hub6] at h6
  have heval : ∀ ρ : Fin 6 → ℝ,
      (CJNTEFVP_1Expr).evalReal ρ
        = Kepler.Text.deltaX4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) := by
    intro ρ
    dsimp only [CJNTEFVP_1Expr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX4]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have hloD : ∀ (n : Int) (e : ℤ),
      ((⟨n, e⟩ : Kepler.Interval.Dyadic).toReal : ℝ) = (n : ℝ) * (2 : ℝ) ^ e := by
    intro n e
    rw [Kepler.Interval.Dyadic.toReal_def]
  have hhi25 : (6.3504 : ℝ) ≤ ((⟨(213084065 : Int), (-25 : ℤ)⟩ : Kepler.Interval.Dyadic).toReal : ℝ) := by
    rw [hloD]
    norm_num
  have hhi30 : (25.4016 : ℝ) ≤ ((⟨(27274760317 : Int), (-30 : ℤ)⟩ : Kepler.Interval.Dyadic).toReal : ℝ) := by
    rw [hloD]
    norm_num
  have hmem : boxMem CJNTEFVP_1Box ![x1, x2, x3, x4, x5, x6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem x1
      have h1' : ((⟨(4 : Int), (0 : ℤ)⟩ : Kepler.Interval.Dyadic).toReal : ℝ) = 4 := by rw [hloD]; norm_num
      exact ⟨by rw [h1']; exact h1.1, le_trans h1.2 hhi25⟩
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem x2
      have h2' : ((⟨(4 : Int), (0 : ℤ)⟩ : Kepler.Interval.Dyadic).toReal : ℝ) = 4 := by rw [hloD]; norm_num
      exact ⟨by rw [h2']; exact h2.1, le_trans h2.2 hhi25⟩
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem x3
      have h3' : ((⟨(4 : Int), (0 : ℤ)⟩ : Kepler.Interval.Dyadic).toReal : ℝ) = 4 := by rw [hloD]; norm_num
      exact ⟨by rw [h3']; exact h3.1, le_trans h3.2 hhi25⟩
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem x4
      have h4' : ((⟨(4 : Int), (0 : ℤ)⟩ : Kepler.Interval.Dyadic).toReal : ℝ) = 4 := by rw [hloD]; norm_num
      exact ⟨by rw [h4']; exact h4.1, le_trans h4.2 hhi25⟩
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem x5
      have h5' : ((⟨(4 : Int), (0 : ℤ)⟩ : Kepler.Interval.Dyadic).toReal : ℝ) = 4 := by rw [hloD]; norm_num
      exact ⟨by rw [h5']; exact h5.1, le_trans h5.2 hhi25⟩
    · show (⟨⟨8, 0⟩, ⟨27274760317, -30⟩⟩ : Kepler.Interval.DInterval).mem x6
      have h6' : ((⟨(8 : Int), (0 : ℤ)⟩ : Kepler.Interval.Dyadic).toReal : ℝ) = 8 := by rw [hloD]; norm_num
      exact ⟨by rw [h6']; exact h6.1, le_trans h6.2 hhi30⟩
  have hp := hpos ![x1, x2, x3, x4, x5, x6] hmem
  rw [heval] at hp
  exact hp

#print axioms cCovers
#print axioms cPos
#print axioms cjnt_bridge_126

end Kepler.Nli.WaveA.CJNT
