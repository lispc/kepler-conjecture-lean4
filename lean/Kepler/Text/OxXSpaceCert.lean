/-
Kepler.Text.OxXSpaceCert — lane `ox-xspace-bridge-pilot-w1` (2026-12-04).

**The x-space value DAG of `nliOx3q1h_n1_i30` on the HOL prep box, and the
kernel-checked verdict that the S1/NLI6 value channel cannot build it in one
box.**

`nliOx3q1h_n1_i30` is HOL `prep-OXLZLEZ 6346351218 1 30`
(`reference/flyspeck/azure/ineqs.txt:5053`), a **single** prep leaf whose x box
is `x1[6.3504, 6.433071] x4[6.854448, 7.026741]`, `x2/x3/x5/x6 in [4, 6.068931]`
(recon `ox-xspace-prep-recon-w1`, `out/prep_tree_4.tsv`; `hminus` rationalised
to `[1.23175, 1.23176]`).

The DAG below is the head of the x-space expression (`xOxF` in
`Kepler.Text.OxXSpaceBridge`): `Delta = deltaX x`, then the six `4 * x_i * Delta`
products and their six `sqrt`s.  Node `202` is the `sqrt` of `4 * x_2 * Delta`; on this box
the S1 box enclosure of `4 * x_2 * Delta` (node 201) has a **negative lower
end**, so `dSqrtOK` fails and `evalStep` returns `none`: the certificate cannot
be built **at all** on the recon x box, let alone certified positive.

`xbox_fold_none` below is the machine-checked form of that statement (one
kernel decision over the 203-node prefix).  This is the pilot's NO-GO witness
for the single-box x-space value channel; it is *not* a statement about the
mathematics (the y-space minimum of the target on this box is `+4.18e-4`,
`ox-valuedag-pilot-w1` Evidence §A).

Trust: data + one kernel decision; no `axiom` / `sorry` / `admit` /
`native_decide`; `maxRecDepth` is elaboration-only.
-/
import Kepler.Text.TaylorSecond.NLI6.Sound
import Kepler.Text.TaylorSecond.NLI6.Jet6

namespace Kepler.Text.OxXSpaceCert

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero)
open Kepler.Text.TaylorSecond.NLI6 (dZeroJet dCst)

set_option autoImplicit false
set_option maxRecDepth 100000

/-- The box (recon `n1_i30` rational superset): `lo`, `hi`, centre `cq`,
half-widths `wq`. -/
def xLo : Fin 6 → QR := ![⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(428403 : Int), 62499⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def xHi : Fin 6 → QR := ![⟨(6433071 : Int), 999999⟩, ⟨(6068931 : Int), 999999⟩, ⟨(6068931 : Int), 999999⟩, ⟨(7026741 : Int), 999999⟩, ⟨(6068931 : Int), 999999⟩, ⟨(6068931 : Int), 999999⟩]

def xCq : Fin 6 → QR := ![⟨(12783471 : Int), 1999999⟩, ⟨(10068931 : Int), 1999999⟩, ⟨(10068931 : Int), 1999999⟩, ⟨(13881189 : Int), 1999999⟩, ⟨(10068931 : Int), 1999999⟩, ⟨(10068931 : Int), 1999999⟩]

def xWq : Fin 6 → QR := ![⟨(82671 : Int), 1999999⟩, ⟨(2068931 : Int), 1999999⟩, ⟨(2068931 : Int), 1999999⟩, ⟨(172293 : Int), 1999999⟩, ⟨(2068931 : Int), 1999999⟩, ⟨(2068931 : Int), 1999999⟩]

/-- The `203`-node head of the x-space DAG (`Delta`, the six `4 x_i Delta`
products, the six `sqrt`s). -/
def xNodes : List (NNode 6) := [
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 0
  ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 1
  ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 2
  ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 3
  ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 4
  ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 5
  ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 6
  ⟨3, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 7
  ⟨2, 7, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 8
  ⟨3, 8, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 9
  ⟨2, 9, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 10
  ⟨2, 10, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 11
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 12
  ⟨4, 1, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 13
  ⟨3, 11, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 14
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 15
  ⟨4, 2, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 16
  ⟨2, 14, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 17
  ⟨4, 1, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 18
  ⟨4, 18, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 19
  ⟨3, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 20
  ⟨2, 20, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 21
  ⟨2, 21, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 22
  ⟨3, 22, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 23
  ⟨2, 23, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 24
  ⟨4, 2, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 25
  ⟨4, 25, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 26
  ⟨2, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 27
  ⟨3, 27, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 28
  ⟨2, 28, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 29
  ⟨2, 29, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 30
  ⟨3, 30, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 31
  ⟨4, 3, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 32
  ⟨4, 32, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 33
  ⟨4, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 34
  ⟨4, 34, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 35
  ⟨4, 1, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 36
  ⟨4, 36, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 37
  ⟨4, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 38
  ⟨4, 38, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 39
  ⟨4, 4, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 40
  ⟨4, 40, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 41
  ⟨2, 19, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 42
  ⟨2, 42, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 43
  ⟨3, 43, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 44
  ⟨3, 44, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 45
  ⟨3, 45, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 46
  ⟨3, 46, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 47
  ⟨3, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 48
  ⟨2, 48, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 49
  ⟨3, 49, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 50
  ⟨2, 50, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 51
  ⟨2, 51, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 52
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 53
  ⟨4, 1, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 54
  ⟨3, 52, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 55
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 56
  ⟨4, 2, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 57
  ⟨2, 55, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 58
  ⟨4, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 59
  ⟨3, 0, 59, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 60
  ⟨4, 1, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 61
  ⟨3, 60, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 62
  ⟨4, 2, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 63
  ⟨2, 62, 63, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 64
  ⟨4, 3, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 65
  ⟨2, 64, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 66
  ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 67
  ⟨3, 66, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 68
  ⟨4, 1, 58, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 69
  ⟨2, 68, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 70
  ⟨3, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 71
  ⟨2, 71, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 72
  ⟨3, 72, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 73
  ⟨2, 73, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 74
  ⟨2, 74, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 75
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 76
  ⟨4, 2, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 77
  ⟨3, 75, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 78
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 79
  ⟨4, 3, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 80
  ⟨2, 78, 80, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 81
  ⟨4, 3, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 82
  ⟨3, 0, 82, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 83
  ⟨4, 2, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 84
  ⟨3, 83, 84, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 85
  ⟨4, 3, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 86
  ⟨2, 85, 86, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 87
  ⟨4, 1, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 88
  ⟨2, 87, 88, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 89
  ⟨4, 6, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 90
  ⟨3, 89, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 91
  ⟨4, 2, 81, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 92
  ⟨2, 91, 92, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 93
  ⟨3, 3, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 94
  ⟨2, 94, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 95
  ⟨3, 95, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 96
  ⟨2, 96, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 97
  ⟨2, 97, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 98
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 99
  ⟨4, 3, 99, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 100
  ⟨3, 98, 100, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 101
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 102
  ⟨4, 1, 102, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 103
  ⟨2, 101, 103, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 104
  ⟨4, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 105
  ⟨3, 0, 105, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 106
  ⟨4, 3, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 107
  ⟨3, 106, 107, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 108
  ⟨4, 1, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 109
  ⟨2, 108, 109, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 110
  ⟨4, 2, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 111
  ⟨2, 110, 111, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 112
  ⟨4, 4, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 113
  ⟨3, 112, 113, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 114
  ⟨4, 3, 104, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 115
  ⟨2, 114, 115, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 116
  ⟨3, 4, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 117
  ⟨2, 117, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 118
  ⟨3, 118, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 119
  ⟨2, 119, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 120
  ⟨2, 120, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 121
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 122
  ⟨4, 4, 122, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 123
  ⟨3, 121, 123, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 124
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 125
  ⟨4, 2, 125, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 126
  ⟨2, 124, 126, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 127
  ⟨4, 2, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 128
  ⟨3, 0, 128, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 129
  ⟨4, 4, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 130
  ⟨3, 129, 130, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 131
  ⟨4, 2, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 132
  ⟨2, 131, 132, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 133
  ⟨4, 6, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 134
  ⟨2, 133, 134, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 135
  ⟨4, 5, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 136
  ⟨3, 135, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 137
  ⟨4, 4, 127, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 138
  ⟨2, 137, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 139
  ⟨3, 5, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 140
  ⟨2, 140, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 141
  ⟨3, 141, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 142
  ⟨2, 142, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 143
  ⟨2, 143, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 144
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 145
  ⟨4, 5, 145, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 146
  ⟨3, 144, 146, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 147
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 148
  ⟨4, 3, 148, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 149
  ⟨2, 147, 149, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 150
  ⟨4, 3, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 151
  ⟨3, 0, 151, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 152
  ⟨4, 5, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 153
  ⟨3, 152, 153, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 154
  ⟨4, 3, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 155
  ⟨2, 154, 155, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 156
  ⟨4, 4, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 157
  ⟨2, 156, 157, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 158
  ⟨4, 6, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 159
  ⟨3, 158, 159, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 160
  ⟨4, 5, 150, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 161
  ⟨2, 160, 161, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 162
  ⟨3, 6, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 163
  ⟨2, 163, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 164
  ⟨3, 164, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 165
  ⟨2, 165, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 166
  ⟨2, 166, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 167
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 168
  ⟨4, 6, 168, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 169
  ⟨3, 167, 169, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 170
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 171
  ⟨4, 1, 171, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 172
  ⟨2, 170, 172, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 173
  ⟨4, 1, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 174
  ⟨3, 0, 174, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 175
  ⟨4, 6, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 176
  ⟨3, 175, 176, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 177
  ⟨4, 1, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 178
  ⟨2, 177, 178, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 179
  ⟨4, 5, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 180
  ⟨2, 179, 180, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 181
  ⟨4, 4, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 182
  ⟨3, 181, 182, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 183
  ⟨4, 6, 173, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 184
  ⟨2, 183, 184, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 185
  ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 186
  ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 187
  ⟨0, 0, 0, ⟨(-1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 188
  ⟨6, 47, 0, ⟨(502988055761991661211266287242196373827370773209747807247482926527820709737317 : Int), 28948022309329048855892746252171976963317496166410141009864396001978282409983⟩, ⟨(2011952223047966644845065148968785495309483092838991228989931706111282838949313 : Int), 115792089237316195423570985008687907853269984665640564039457584007913129639935⟩, ⟨(761527807103530456950430632501166585111411520563612789228642694114579946485591 : Int), 115792089237316195423570985008687907853269984665640564039457584007913129639935⟩, ⟨(2741528569003685935548434554730328064044966022883704558109140934006338953712147 : Int), 115792089237316195423570985008687907853269984665640564039457584007913129639935⟩, 0, 0, dZeroJet 6⟩, -- 189 sqrt Delta
  ⟨4, 1, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 190
  ⟨4, 190, 186, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 191
  ⟨6, 191, 0, ⟨(1271648459895586421104156987642510632828947400563581903889662256255818754826105 : Int), 14474011154664524427946373126085988481658748083205070504932198000989141204991⟩, ⟨(5086593839582345684416627950570042531315789602254327615558649025023275019304535 : Int), 57896044618658097711785492504343953926634992332820282019728792003956564819967⟩, ⟨(3640417126912130088117257230207294450398165505659873556647434076945795188431539 : Int), 115792089237316195423570985008687907853269984665640564039457584007913129639935⟩, ⟨(13918866988842927765237881569898228040880320238931422891919769115114574911513603 : Int), 115792089237316195423570985008687907853269984665640564039457584007913129639935⟩, 0, 0, dZeroJet 6⟩, -- 192 sqrt4x1D
  ⟨5, 191, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 193
  ⟨4, 192, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 194
  ⟨4, 70, 188, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 195
  ⟨4, 195, 194, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 196
  ⟨11, 196, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 197
  ⟨7, 0, 0, ⟨(157079632679489661923 : Int), 99999999999999999999⟩, ⟨(314159265358979323847 : Int), 199999999999999999999⟩, dZero, dZero, 0, 0, dCst (n := 6) ⟨⟨(157079632679489661923 : Int), 99999999999999999999⟩, ⟨(314159265358979323847 : Int), 199999999999999999999⟩⟩⟩, -- 198 pi/2+d1|1.5707963267948966
  ⟨2, 197, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 199
  ⟨4, 2, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 200
  ⟨4, 200, 186, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 201
  ⟨6, 201, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩, -- 202 sqrt4x2D (guard already fails on the argument)
]

/-- The certificate. -/
def xCert : NLICert 6 where
  lo := xLo
  hi := xHi
  cq := xCq
  wq := xWq
  nodes := xNodes

/-- **The checker rejects the single-box x-space certificate**: the fold hits
the `sqrt` node of `4 * x_2 * Delta` (node 202) whose box enclosure is not
positive, so `evalStep` returns `none`. -/
theorem xbox_fold_none : Fold (evalStep xCert) xCert.nodes [] = none := by
  decide +kernel

/-- **Localisation control**: the first 202 nodes (everything before the
failing `sqrt`) fold successfully, so the rejection is exactly the `sqrt` guard
of `4 * x_2 * Delta` and not a malformed DAG. -/
theorem prefix_fold_some :
    (Fold (evalStep xCert) (xCert.nodes.take 202) []).isSome = true := by
  decide +kernel

#print axioms xbox_fold_none
#print axioms prefix_fold_some

end Kepler.Text.OxXSpaceCert
