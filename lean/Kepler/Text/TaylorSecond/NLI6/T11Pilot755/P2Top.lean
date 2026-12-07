/-
P2Top — lane `t11-222-land-w1` (2026-12-06).

**The 55-cell supertree and the frozen statement.**  The 54 guillotine
splits (reconstructed from the 55 cell boxes; multiset-identical to
`supertree-splits.tsv`) carry the 55 cell covers; `covers_point` gives
`P` on the top box `[4, 3969/625]^3 x [90601/10000, 613089/40000]^3`,
which is `mainEstimate_7550003505_2_2_2` at `x = y^2`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT9
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT12
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT13
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT14
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT15
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT16
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT17
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT18
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT19
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT20
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT21
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT22
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT23
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT24
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT25
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT26
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT27
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT28
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT29
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT30
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT31
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT32
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT33
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT34
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT35
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT36
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT37
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT38
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT39
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT40
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT41
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT42
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT43
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT44
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT45
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT46
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT47
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT48
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT49
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT50
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT51
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT52
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT53
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2RT54
import Kepler.Text.LocalAuto1

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace P2Top

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

def mkBox (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR) : Box6 :=
  ⟨![l0, l1, l2, l3, l4, l5], ![h0, h1, h2, h3, h4, h5]⟩

/-- The top box `[4, 3969/625]^3 x [90601/10000, 613089/40000]^3` (x = y^2). -/
def topBox : Box6 :=
  (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩)

/-- The 55-cell supertree (54 internal nodes). -/
def topTree : PosTree6 SB755.P :=
(PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩)
  3 ⟨(975493 : Int), 79999⟩
  (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩)
    4 ⟨(975493 : Int), 79999⟩
    (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(613089 : Int), 39999⟩)
      5 ⟨(1700301 : Int), 159999⟩
      (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
        3 ⟨(1700301 : Int), 159999⟩
        (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
          0 ⟨(6469 : Int), 1249⟩
          (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
            1 ⟨(6469 : Int), 1249⟩
            (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
              2 ⟨(6469 : Int), 1249⟩
              (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
                3 ⟨(3149917 : Int), 319999⟩
                (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(3149917 : Int), 319999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
                  4 ⟨(3149917 : Int), 319999⟩
                  (PosTree6.leaf (SB755.cellBox 53) (RT755Cell53.cell_cover))
                  (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(3149917 : Int), 319999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(3149917 : Int), 319999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
                    4 ⟨(1700301 : Int), 159999⟩
                    (PosTree6.leaf (SB755.cellBox 54) (RT755Cell54.cell_cover))
                    (PosTree6.leaf (SB755.cellBox 43) (RT755Cell43.cell_cover))))
                (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(3149917 : Int), 319999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
                  4 ⟨(1700301 : Int), 159999⟩
                  (PosTree6.leaf (SB755.cellBox 52) (RT755Cell52.cell_cover))
                  (PosTree6.leaf (SB755.cellBox 42) (RT755Cell42.cell_cover))))
              (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(6469 : Int), 1249⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
                4 ⟨(1700301 : Int), 159999⟩
                (PosTree6.leaf (SB755.cellBox 51) (RT755Cell51.cell_cover))
                (PosTree6.leaf (SB755.cellBox 41) (RT755Cell41.cell_cover))))
            (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
              4 ⟨(1700301 : Int), 159999⟩
              (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩)
                2 ⟨(6469 : Int), 1249⟩
                (PosTree6.leaf (SB755.cellBox 50) (RT755Cell50.cell_cover))
                (PosTree6.leaf (SB755.cellBox 49) (RT755Cell49.cell_cover)))
              (PosTree6.leaf (SB755.cellBox 40) (RT755Cell40.cell_cover))))
          (PosTree6.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
            1 ⟨(6469 : Int), 1249⟩
            (PosTree6.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
              2 ⟨(6469 : Int), 1249⟩
              (PosTree6.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
                4 ⟨(1700301 : Int), 159999⟩
                (PosTree6.leaf (SB755.cellBox 48) (RT755Cell48.cell_cover))
                (PosTree6.leaf (SB755.cellBox 39) (RT755Cell39.cell_cover)))
              (PosTree6.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(6469 : Int), 1249⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
                4 ⟨(1700301 : Int), 159999⟩
                (PosTree6.leaf (SB755.cellBox 47) (RT755Cell47.cell_cover))
                (PosTree6.leaf (SB755.cellBox 38) (RT755Cell38.cell_cover))))
            (PosTree6.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
              4 ⟨(1700301 : Int), 159999⟩
              (PosTree6.leaf (SB755.cellBox 46) (RT755Cell46.cell_cover))
              (PosTree6.leaf (SB755.cellBox 37) (RT755Cell37.cell_cover)))))
        (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(1700301 : Int), 159999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩)
          4 ⟨(1700301 : Int), 159999⟩
          (PosTree6.leaf (SB755.cellBox 28) (RT755Cell28.cell_cover))
          (PosTree6.leaf (SB755.cellBox 18) (RT755Cell18.cell_cover))))
      (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(613089 : Int), 39999⟩)
        5 ⟨(975493 : Int), 79999⟩
        (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
          3 ⟨(1700301 : Int), 159999⟩
          (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
            0 ⟨(6469 : Int), 1249⟩
            (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
              4 ⟨(1700301 : Int), 159999⟩
              (PosTree6.leaf (SB755.cellBox 45) (RT755Cell45.cell_cover))
              (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
                1 ⟨(6469 : Int), 1249⟩
                (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
                  2 ⟨(6469 : Int), 1249⟩
                  (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
                    3 ⟨(3149917 : Int), 319999⟩
                    (PosTree6.leaf (SB755.cellBox 35) (RT755Cell35.cell_cover))
                    (PosTree6.leaf (SB755.cellBox 36) (RT755Cell36.cell_cover)))
                  (PosTree6.leaf (SB755.cellBox 34) (RT755Cell34.cell_cover)))
                (PosTree6.leaf (SB755.cellBox 33) (RT755Cell33.cell_cover))))
            (PosTree6.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
              4 ⟨(1700301 : Int), 159999⟩
              (PosTree6.leaf (SB755.cellBox 44) (RT755Cell44.cell_cover))
              (PosTree6.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
                1 ⟨(6469 : Int), 1249⟩
                (PosTree6.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
                  2 ⟨(6469 : Int), 1249⟩
                  (PosTree6.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
                    3 ⟨(3149917 : Int), 319999⟩
                    (PosTree6.leaf (SB755.cellBox 31) (RT755Cell31.cell_cover))
                    (PosTree6.leaf (SB755.cellBox 32) (RT755Cell32.cell_cover)))
                  (PosTree6.leaf (SB755.cellBox 30) (RT755Cell30.cell_cover)))
                (PosTree6.leaf (SB755.cellBox 29) (RT755Cell29.cell_cover)))))
          (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(1700301 : Int), 159999⟩ ⟨(90601 : Int), 9999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
            4 ⟨(1700301 : Int), 159999⟩
            (PosTree6.leaf (SB755.cellBox 27) (RT755Cell27.cell_cover))
            (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
              0 ⟨(6469 : Int), 1249⟩
              (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
                1 ⟨(6469 : Int), 1249⟩
                (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
                  2 ⟨(6469 : Int), 1249⟩
                  (PosTree6.leaf (SB755.cellBox 26) (RT755Cell26.cell_cover))
                  (PosTree6.leaf (SB755.cellBox 25) (RT755Cell25.cell_cover)))
                (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
                  2 ⟨(6469 : Int), 1249⟩
                  (PosTree6.leaf (SB755.cellBox 24) (RT755Cell24.cell_cover))
                  (PosTree6.leaf (SB755.cellBox 23) (RT755Cell23.cell_cover))))
              (PosTree6.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
                1 ⟨(6469 : Int), 1249⟩
                (PosTree6.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
                  2 ⟨(6469 : Int), 1249⟩
                  (PosTree6.leaf (SB755.cellBox 22) (RT755Cell22.cell_cover))
                  (PosTree6.leaf (SB755.cellBox 21) (RT755Cell21.cell_cover)))
                (PosTree6.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩)
                  2 ⟨(6469 : Int), 1249⟩
                  (PosTree6.leaf (SB755.cellBox 20) (RT755Cell20.cell_cover))
                  (PosTree6.leaf (SB755.cellBox 19) (RT755Cell19.cell_cover)))))))
        (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(975493 : Int), 79999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(613089 : Int), 39999⟩)
          5 ⟨(60993381 : Int), 4999999⟩
          (PosTree6.leaf (SB755.cellBox 17) (RT755Cell17.cell_cover))
          (PosTree6.leaf (SB755.cellBox 16) (RT755Cell16.cell_cover)))))
    (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(975493 : Int), 79999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩)
      5 ⟨(975493 : Int), 79999⟩
      (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(975493 : Int), 79999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(613089 : Int), 39999⟩ ⟨(975493 : Int), 79999⟩)
        4 ⟨(2153489343 : Int), 159999999⟩
        (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(975493 : Int), 79999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(2153489343 : Int), 159999999⟩ ⟨(975493 : Int), 79999⟩)
          3 ⟨(1700301 : Int), 159999⟩
          (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(975493 : Int), 79999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(2153489343 : Int), 159999999⟩ ⟨(975493 : Int), 79999⟩)
            5 ⟨(1700301 : Int), 159999⟩
            (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(975493 : Int), 79999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(2153489343 : Int), 159999999⟩ ⟨(1700301 : Int), 159999⟩)
              0 ⟨(17108253 : Int), 3124999⟩
              (PosTree6.leaf (SB755.cellBox 14) (RT755Cell14.cell_cover))
              (PosTree6.leaf (SB755.cellBox 15) (RT755Cell15.cell_cover)))
            (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(2153489343 : Int), 159999999⟩ ⟨(975493 : Int), 79999⟩)
              0 ⟨(33768461 : Int), 6249999⟩
              (PosTree6.leaf (SB755.cellBox 11) (RT755Cell11.cell_cover))
              (PosTree6.node (mkBox ⟨(33768461 : Int), 6249999⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(975493 : Int), 79999⟩ ⟨(1700301 : Int), 159999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(1700301 : Int), 159999⟩ ⟨(2153489343 : Int), 159999999⟩ ⟨(975493 : Int), 79999⟩)
                1 ⟨(30289869 : Int), 6249999⟩
                (PosTree6.leaf (SB755.cellBox 13) (RT755Cell13.cell_cover))
                (PosTree6.leaf (SB755.cellBox 12) (RT755Cell12.cell_cover)))))
          (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(2153489343 : Int), 159999999⟩ ⟨(975493 : Int), 79999⟩)
            5 ⟨(35359719 : Int), 3199999⟩
            (PosTree6.leaf (SB755.cellBox 7) (RT755Cell7.cell_cover))
            (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(35359719 : Int), 3199999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(2153489343 : Int), 159999999⟩ ⟨(975493 : Int), 79999⟩)
              0 ⟨(33254311 : Int), 6249999⟩
              (PosTree6.leaf (SB755.cellBox 8) (RT755Cell8.cell_cover))
              (PosTree6.node (mkBox ⟨(33254311 : Int), 6249999⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(1700301 : Int), 159999⟩ ⟨(975493 : Int), 79999⟩ ⟨(35359719 : Int), 3199999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(2153489343 : Int), 159999999⟩ ⟨(975493 : Int), 79999⟩)
                1 ⟨(6469 : Int), 1249⟩
                (PosTree6.leaf (SB755.cellBox 10) (RT755Cell10.cell_cover))
                (PosTree6.leaf (SB755.cellBox 9) (RT755Cell9.cell_cover))))))
        (PosTree6.leaf (SB755.cellBox 6) (RT755Cell6.cell_cover)))
      (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩)
        4 ⟨(32527239 : Int), 2499999⟩
        (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(975493 : Int), 79999⟩ ⟨(32527239 : Int), 2499999⟩ ⟨(613089 : Int), 39999⟩)
          5 ⟨(2023534239 : Int), 159999999⟩
          (PosTree6.leaf (SB755.cellBox 5) (RT755Cell5.cell_cover))
          (PosTree6.leaf (SB755.cellBox 4) (RT755Cell4.cell_cover)))
        (PosTree6.leaf (SB755.cellBox 3) (RT755Cell3.cell_cover)))))
  (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(975493 : Int), 79999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩)
    4 ⟨(975493 : Int), 79999⟩
    (PosTree6.leaf (SB755.cellBox 0) (RT755Cell0.cell_cover))
    (PosTree6.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(975493 : Int), 79999⟩ ⟨(975493 : Int), 79999⟩ ⟨(90601 : Int), 9999⟩
      ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩)
      5 ⟨(130359641 : Int), 9999999⟩
      (PosTree6.leaf (SB755.cellBox 1) (RT755Cell1.cell_cover))
      (PosTree6.leaf (SB755.cellBox 2) (RT755Cell2.cell_cover)))))

theorem topTree_covers : topTree.coversB = true := by rfl

/-- `P` holds on the whole top box. -/
theorem top_cover (x : Fin 6 → ℝ) (hx : topBox.mem x) : SB755.P x :=
  PosTree6.covers_point topTree topTree_covers hx

/-- **The frozen statement `mainEstimate_7550003505_2_2_2`**, proved. -/
theorem mainEstimate_7550003505_2_2_2_proved :
    Kepler.Text.mainEstimate_7550003505_2_2_2 := by
  unfold Kepler.Text.mainEstimate_7550003505_2_2_2 Kepler.Text.r755Ineq_t11
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have hx : topBox.mem ![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2] := by
    intro i
    fin_cases i
    · constructor
      · simp only [topBox, mkBox, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, QR.toQ]; push_cast; nlinarith
      · simp only [topBox, mkBox, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, QR.toQ]; push_cast; nlinarith
    · constructor
      · simp only [topBox, mkBox, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, QR.toQ]; push_cast; nlinarith
      · simp only [topBox, mkBox, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, QR.toQ]; push_cast; nlinarith
    · constructor
      · simp only [topBox, mkBox, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, QR.toQ]; push_cast; nlinarith
      · simp only [topBox, mkBox, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, QR.toQ]; push_cast; nlinarith
    · constructor
      · simp only [topBox, mkBox, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, QR.toQ]; push_cast; nlinarith
      · simp only [topBox, mkBox, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, QR.toQ]; push_cast; nlinarith
    · constructor
      · simp only [topBox, mkBox, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, QR.toQ]; push_cast; nlinarith
      · simp only [topBox, mkBox, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, QR.toQ]; push_cast; nlinarith
    · constructor
      · simp only [topBox, mkBox, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, QR.toQ]; push_cast; nlinarith
      · simp only [topBox, mkBox, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, QR.toQ]; push_cast; nlinarith
  have hP := top_cover ![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2] hx
  have hs0 : Real.sqrt ((![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2] : Fin 6 → ℝ) (0 : Fin 6)) = y1 := by
    simp [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ y1)]
  have hs1 : Real.sqrt ((![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2] : Fin 6 → ℝ) (1 : Fin 6)) = y2 := by
    simp [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ y2)]
  have hs2 : Real.sqrt ((![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2] : Fin 6 → ℝ) (2 : Fin 6)) = y3 := by
    simp [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ y3)]
  have hs3 : Real.sqrt ((![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2] : Fin 6 → ℝ) (3 : Fin 6)) = y4 := by
    simp [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ y4)]
  have hs4 : Real.sqrt ((![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2] : Fin 6 → ℝ) (4 : Fin 6)) = y5 := by
    simp [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ y5)]
  have hs5 : Real.sqrt ((![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2] : Fin 6 → ℝ) (5 : Fin 6)) = y6 := by
    simp [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ y6)]
  simp only [SB755.P, hs0, hs1, hs2, hs3, hs4, hs5] at hP
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hP

end

#print axioms mainEstimate_7550003505_2_2_2_proved

end P2Top
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
