/-
Kepler.Text.OxPrepCoverInstances — lane `ox-prep-cover-pilot-w1` (2026-12-04).

**Two prep-tree → cover-tree transliterations with end-to-end statements.**

The connection proved here, in the x space of HOL's `prep` trees:

```
HOL ineqm path (frac/bisect ops)  --PrepOp.cutQR-->  rational outer cover tree
        y in statement y-box  --y^2-->  x in root x-box  --cover_point-->  leaf
        leaf: 0 < xExpr x   --xExpr_sq-->  0 < statement LHS y
```

Instances (HOL ids `prep-OXLZLEZ 6346351218 c r`, c = 1 halfwt simplex):

* **`n1_i30`** (`c r = 1 30`, `azure/results/ineqs/ineqs0.txt:5053`) — `ROOT`,
  1 prep leaf (recon `out/prep_tree_4.tsv`).  Sanity instance: the cover tree is
  a single leaf, and the bridge is the landed `Kepler.Text.OxXSpaceBridge.xOxF_sq`
  (`xOxF (y1^2..y6^2) = n1_i30 LHS` on the statement box).
* **`n1_i7`** (`c r = 1 7`, `ineqs0.txt:1572-1573`) — **2 prep leaves**, one
  split `frac_right 1 #0.3512` / `frac_left 1 #0.3512` (`#0.3512 = 439/1250`,
  0-based `EL 1` = `x2`).  This is the main instance: the translator computes
  the cut `a*(1-r)+b*r` on the *rationalized* root box, so both leaves are
  outer enclosures of HOL's leaves (whose exact cut `1622/625 + 878/625 h^2`
  is irrational, recon §3 — the reason a y-space re-split is impossible and the
  replay must be x space + square-variable bridge).

The statement LHSs are *not* re-derived: `FnI30` / `FnI7` are the statement
LHSs (`lean/Kepler/Nli/Assembly/Nli.lean:2458` / `:1885`) verbatim as functions
of `Fin 6 → ℝ`, and the e2e theorems prove them under the stated box bounds and
**explicit x-space leaf certificates** (no `sorry`/`axiom`, no `ValidA`
evasion: the leaf certificate is the only assumption, exactly as in the HOL
`result_tree` where `fs.taylor` is the trusted channel).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no statement edited.
-/
import Kepler.Text.OxPrepCover
import Kepler.Text.OxXSpaceBridge

set_option autoImplicit false

namespace Kepler.Text

open Kepler.Text

noncomputable section

/-! ## 1. The `n1_i7` x-space expression (HOL `ineqs0.txt:1572`, negated) -/

/-- The x-space expression of HOL `prep-OXLZLEZ 6346351218 1 7`
(`ineqs0.txt:1572`), negated: HOL proves `E < 0`, the statement proves
`-E > 0`.  This is the statement's LHS with `x_i = y_i ^ 2` substituted; all six
`gchi` arms are present (all six `lmfun` branches are linear on the `n1_i7`
box), the `dihatn_x` coefficient is `0.114872` and the constant row is
`unit6 * 0.725145 = 0.725145` (`unit6 = 1` on the box; `C0/2 = 4 mm1` with
`C0 = 8 pi sol0/pi sqrt8 / (4 pi + 20 pi (-sol0/pi))`, checked numerically in
`probe/prepnums.py`). -/
noncomputable def xOxI7 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
    (1 / 2) * volXf x1 x2 x3 x4 x5 x6
  + 4 * mm1
  - (1 / 2) * (gchi (Real.sqrt x1) * xDih1 x1 x2 x3 x4 x5 x6
             + gchi (Real.sqrt x2) * xDih2 x1 x2 x3 x4 x5 x6
             + gchi (Real.sqrt x3) * xDih3 x1 x2 x3 x4 x5 x6
             + gchi (Real.sqrt x4) * xDih4 x1 x2 x3 x4 x5 x6
             + gchi (Real.sqrt x5) * xDih5 x1 x2 x3 x4 x5 x6
             + gchi (Real.sqrt x6) * xDih6 x1 x2 x3 x4 x5 x6)
  + bump (Real.sqrt x1 / 2) - bump (Real.sqrt x4 / 2)
  - 0.114872 * xDih1 x1 x2 x3 x4 x5 x6
  + 0.116669 * Real.sqrt x1
  + 0.080919 * (Real.sqrt x2 + Real.sqrt x3 + Real.sqrt x5 + Real.sqrt x6)
  - 0.7251449999999999

/-- **The `n1_i7` bridge**: on the statement box (`y1,y4 in [2 hminus, 2 h0]`,
`y2,y3,y5,y6 in [2, 2 hminus]`) the x-space expression at `x_i = y_i * y_i` is
the statement's LHS. -/
theorem xOxI7_sq (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 * hminus ≤ y4) (h4h : y4 ≤ 2 * h0)
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    xOxI7 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2))
        + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.116669 * y1
        + 0.080919 * (y2 + y3 + y5 + y6) + (-0.7251449999999999) := by
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hh0 : hminus ≤ h0 := by
    have hp : h0 = 1.26 := rfl
    linarith [hmn.2, hp]
  -- positivity (`Real.sqrt (y * y) = y`)
  have h1p : (0 : ℝ) < y1 := by linarith [hmn.1]
  have h2p : (0 : ℝ) < y2 := by linarith
  have h3p : (0 : ℝ) < y3 := by linarith
  have h4p : (0 : ℝ) < y4 := by linarith [hmn.1]
  have h5p : (0 : ℝ) < y5 := by linarith
  have h6p : (0 : ℝ) < y6 := by linarith
  have s1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self (le_of_lt h1p)
  have s2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (le_of_lt h2p)
  have s3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (le_of_lt h3p)
  have s4 : Real.sqrt (y4 * y4) = y4 := Real.sqrt_mul_self (le_of_lt h4p)
  have s5 : Real.sqrt (y5 * y5) = y5 := Real.sqrt_mul_self (le_of_lt h5p)
  have s6 : Real.sqrt (y6 * y6) = y6 := Real.sqrt_mul_self (le_of_lt h6p)
  -- the six HOL dihedrals at `x = y * y` are the six `vol4f` `dihY` arms
  have d1' : xDih1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y1 y2 y3 y4 y5 y6 := rfl
  have d2' : xDih2 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y2 y3 y1 y5 y6 y4 := rfl
  have d3' : xDih3 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y3 y1 y2 y6 y4 y5 := rfl
  have d4' : xDih4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y4 y3 y5 y1 y6 y2 := by
    show dihY y4 y2 y6 y1 y5 y3 = dihY y4 y3 y5 y1 y6 y2
    exact dihY_sym26 y4 y2 y6 y1 y5 y3
  have d5' : xDih5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y5 y1 y6 y2 y4 y3 := by
    show dihY y5 y3 y4 y2 y6 y1 = dihY y5 y1 y6 y2 y4 y3
    exact dihY_sym26 y5 y3 y4 y2 y6 y1
  have d6' : xDih6 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y6 y1 y5 y3 y4 y2 := rfl
  have vol' : volXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = volY y1 y2 y3 y4 y5 y6 := rfl
  -- all six `gchi` arms are on the linear `lmfun` branch
  have g1 : gchi y1 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y1 / 2) :=
    gchi_eq_lin (by linarith)
  have g2 : gchi y2 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y2 / 2) :=
    gchi_eq_lin (by linarith)
  have g3 : gchi y3 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y3 / 2) :=
    gchi_eq_lin (by linarith)
  have g4 : gchi y4 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y4 / 2) :=
    gchi_eq_lin (by linarith)
  have g5 : gchi y5 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y5 / 2) :=
    gchi_eq_lin (by linarith)
  have g6 : gchi y6 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y6 / 2) :=
    gchi_eq_lin (by linarith)
  rw [xOxI7]
  simp only [d1', d2', d3', d4', d5', d6', vol', s1, s2, s3, s4, s5, s6]
  rw [gamma4fgcy, vol4f_eq]
  rw [g1, g2, g3, g4, g5, g6]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ## 2. The statement LHSs as functions of `Fin 6 → ℝ` -/

/-- `nliOx3q1h_n1_i7`'s LHS (`Nli.lean:1885`) with `y1..y6 = y 0..y 5`. -/
noncomputable def FnI7 (y : Fin 6 → ℝ) : ℝ :=
  gamma4fgcy (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) lmfun / 2
    + (bump (y 0 / 2) - bump (y 3 / 2))
    + (-0.114872) * dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
    + 0.116669 * y 0
    + 0.080919 * (y 1 + y 2 + y 4 + y 5)
    + (-0.7251449999999999)

/-- `nliOx3q1h_n1_i30`'s LHS (`Nli.lean:2458`) with `y1..y6 = y 0..y 5`. -/
noncomputable def FnI30 (y : Fin 6 → ℝ) : ℝ :=
  gamma4fgcy (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) lmfun / 2
    + (bump (y 0 / 2) - bump (y 3 / 2))
    + (-0.17025) * dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
    + 0.094709 * y 0
    + 0.098535 * (y 1 + y 2 + y 4 + y 5)
    + (-0.692034)

/-! ## 3. Rationalized outer endpoint constants

`4 hminus^2` is irrational (`hminus` is a `Classical.epsilon` root,
`PackingAuto2:512`), so the x boxes are rational **outer** enclosures; the
bounds used are `hminus in [1.23175, 1.23176]`
(`Kepler.NliBanks17.nb17_hminus_bounds`) and `h0 = 1.26`, `hplus = 1.3254`.
All enclosure margins are verified in `probe/prepnums.py` (2.1e-7 for `qQ`,
2.25e-6 for `qQlo`). -/

namespace OxPrepInstances

open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet

/-- `4`. -/
def q4 : QR := ⟨4, 0⟩

/-- `6068931/1000000 = 6.068931 >= 4 hminus^2` (margin `2.1e-7`). -/
def qQ : QR := ⟨6068931, 999999⟩

/-- `606883/100000 = 6.06883 <= 4 hminus^2` (margin `2.25e-6`). -/
def qQlo : QR := ⟨606883, 99999⟩

/-- `3969/625 = 6.3504 = (2 h0)^2`. -/
def qH0sq : QR := ⟨3969, 624⟩

/-- `2573228529/400000000 = (7 h0/4 + hplus/4)^2`. -/
def qI30x1hi : QR := ⟨2573228529, 399999999⟩

/-- `685444761/100000000 = (h0/2 + 3 hplus/2)^2`. -/
def qI30x4lo : QR := ⟨685444761, 99999999⟩

/-- `43917129/6250000 = (2 hplus)^2`. -/
def qI30x4hi : QR := ⟨43917129, 6249999⟩

/-- HOL `#0.3512 = 439/1250` (`ineqs0.txt:1572`, `frac_right 1 #0.3512`). -/
def q3512 : QR := ⟨3512, 9999⟩

/-! ### Per-coordinate `y^2` → x-box lemmas -/

/-- `[2, 2 hminus]^2` lands in `[4, 6.068931]`. -/
theorem sq_mem_q4_qQ (y : ℝ) (hl : (2 : ℝ) ≤ y) (hh : y ≤ 2 * hminus) :
    ((q4.toQ : ℚ) : ℝ) ≤ y * y ∧ y * y ≤ ((qQ.toQ : ℚ) : ℝ) := by
  have hm2 : hminus ≤ 1.23176 := Kepler.NliBanks17.nb17_hminus_bounds.2
  have hy : (0 : ℝ) ≤ y := by linarith
  simp only [q4, qQ, QR.toQ]
  norm_num
  constructor
  · nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ (2 : ℝ)) hl]
  · nlinarith [mul_self_le_mul_self hy hh, hm2]

/-- `[2 hminus, 2 h0]^2` lands in `[6.06883, 6.3504]`. -/
theorem sq_mem_qQlo_qH0sq (y : ℝ) (hl : 2 * hminus ≤ y) (hh : y ≤ 2 * h0) :
    ((qQlo.toQ : ℚ) : ℝ) ≤ y * y ∧ y * y ≤ ((qH0sq.toQ : ℚ) : ℝ) := by
  have hm1 : (1.23175 : ℝ) ≤ hminus := Kepler.NliBanks17.nb17_hminus_bounds.1
  have h0v : h0 = 1.26 := rfl
  have hy : (0 : ℝ) ≤ y := by linarith
  simp only [qQlo, qH0sq, QR.toQ]
  norm_num
  constructor
  · nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 2 * hminus) hl,
      mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ (1.23175 : ℝ)) hm1]
  · nlinarith [mul_self_le_mul_self hy hh, h0v]

/-- `[2 h0, 7 h0/4 + hplus/4]^2 = [6.3504, 6.4330713225]` (rational on both ends). -/
theorem sq_mem_i30x1 (y : ℝ) (hl : 2 * h0 ≤ y) (hh : y ≤ 7 * h0 / 4 + 1 * hplus / 4) :
    ((qH0sq.toQ : ℚ) : ℝ) ≤ y * y ∧ y * y ≤ ((qI30x1hi.toQ : ℚ) : ℝ) := by
  have h0v : h0 = 1.26 := rfl
  have hpv : hplus = 1.3254 := rfl
  have hy : (0 : ℝ) ≤ y := by linarith
  simp only [qH0sq, qI30x1hi, QR.toQ]
  norm_num
  constructor
  · nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 2 * h0) hl, h0v]
  · nlinarith [mul_self_le_mul_self hy hh, h0v, hpv]

/-- `[h0/2 + 3 hplus/2, 2 hplus]^2 = [6.85444761, 7.02674064]`. -/
theorem sq_mem_i30x4 (y : ℝ) (hl : 1 * h0 / 2 + 3 * hplus / 2 ≤ y)
    (hh : y ≤ 2 * hplus) :
    ((qI30x4lo.toQ : ℚ) : ℝ) ≤ y * y ∧ y * y ≤ ((qI30x4hi.toQ : ℚ) : ℝ) := by
  have h0v : h0 = 1.26 := rfl
  have hpv : hplus = 1.3254 := rfl
  have hy : (0 : ℝ) ≤ y := by linarith
  simp only [qI30x4lo, qI30x4hi, QR.toQ]
  norm_num
  constructor
  · nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 1 * h0 / 2 + 3 * hplus / 2) hl,
      h0v, hpv]
  · nlinarith [mul_self_le_mul_self hy hh, hpv]

/-! ## 4. `n1_i7`: the 2-leaf prep tree

HOL path (leaf 0): `frac_right 1 #0.3512 [(4h^2, x1, 6.3504); ...; (4, x2, 4h^2); ...]`,
leaf 1: `frac_left 1 #0.3512 ...`.  Translated root box (rational outer):
`x1,x4 in [6.06883, 6.3504]`, `x2,x3,x5,x6 in [4, 6.068931]`. -/

/-- The rationalized outer root x-box of `n1_i7`. -/
def i7RootBox : Box6 :=
  ⟨![qQlo, q4, q4, qQlo, q4, q4], ![qH0sq, qQ, qQ, qH0sq, qQ, qQ]⟩

/-- The `x2` cut computed by the translator (`a*(1-r) + b*r` on the rounded box). -/
def i7Cut : QR := PrepOp.cutQR i7RootBox (.fracR 1 q3512)

/-- Lower leaf box `[4, cut]` on `x2` (`frac_left` side). -/
def i7LeafL : Box6 := PrepOp.childL i7RootBox (.fracR 1 q3512)

/-- Upper leaf box `[cut, 6.068931]` on `x2` (`frac_right` side). -/
def i7LeafR : Box6 := PrepOp.childR i7RootBox (.fracR 1 q3512)

/-- The translated cover tree (2 leaves). -/
def i7Tree (P : (Fin 6 → ℝ) → Prop)
    (hL : ∀ x, i7LeafL.mem x → P x) (hR : ∀ x, i7LeafR.mem x → P x) : PrepCover P :=
  .node i7RootBox (.fracR 1 q3512) (.leaf i7LeafL hL) (.leaf i7LeafR hR)

/-- The whole 2-leaf tree passes the checker — one kernel reduction
(`boxEqB` compares the emitted leaf boxes with the computed splits). -/
theorem i7_coverB (P : (Fin 6 → ℝ) → Prop)
    (hL : ∀ x, i7LeafL.mem x → P x) (hR : ∀ x, i7LeafR.mem x → P x) :
    (i7Tree P hL hR).coverB = true := rfl

/-- The computed cut is the exact rational `5908260709/1250000000`
(`= 4*(1-439/1250) + 6.068931*(439/1250)`), so the leaf boxes are the outer
images of HOL's leaves (`recon §3`: exact cut `1622/625 + 878/625 h^2`). -/
theorem i7Cut_val : (i7Cut.toQ : ℚ) = 5908260709 / 1250000000 := by
  simp only [i7Cut, PrepOp.cutQR, i7RootBox, qQ, q4, q3512, QR.lerp, QR.toQ, QR.sub,
    QR.mul, QR.add, dOne]
  norm_num

/-- **Transcription fidelity**: the translated cut is an *outer* bound of HOL's
exact cut `4*(1-439/1250) + (4 hminus^2)*(439/1250)` (`recon §3`), because the
root box was rounded outward (`4 hminus^2 <= 6.068931`) and `lerp` is monotone
in that endpoint.  So both translated leaves are outer enclosures of HOL's
leaves; the exact cut `1622/625 + 878/625 h^2` is irrational. -/
theorem i7Cut_outer :
    (4 : ℝ) * (1 - 439 / 1250) + (4 * hminus ^ 2) * (439 / 1250)
      ≤ ((i7Cut.toQ : ℚ) : ℝ) := by
  have hm1 : (0 : ℝ) ≤ hminus := by linarith [Kepler.NliBanks17.nb17_hminus_bounds.1]
  have hm2 : hminus ≤ 1.23176 := Kepler.NliBanks17.nb17_hminus_bounds.2
  have hQ : 4 * hminus ^ 2 ≤ (6068931 / 1000000 : ℝ) := by
    have h := mul_self_le_mul_self hm1 hm2
    nlinarith
  have hr : (0 : ℝ) ≤ 439 / 1250 := by norm_num
  have hcq : ((i7Cut.toQ : ℚ) : ℝ) =
      4 * (1 - 439 / 1250) + (6068931 / 1000000) * (439 / 1250) := by
    rw [i7Cut_val]
    norm_num
  rw [hcq]
  nlinarith [hQ, hr]

/-- The statement y box, squared, lands in the translated root box. -/
theorem i7_y_sq_mem (y : Fin 6 → ℝ)
    (h1l : 2 * hminus ≤ y 0) (h1h : y 0 ≤ 2 * h0)
    (h2l : (2 : ℝ) ≤ y 1) (h2h : y 1 ≤ 2 * hminus)
    (h3l : (2 : ℝ) ≤ y 2) (h3h : y 2 ≤ 2 * hminus)
    (h4l : 2 * hminus ≤ y 3) (h4h : y 3 ≤ 2 * h0)
    (h5l : (2 : ℝ) ≤ y 4) (h5h : y 4 ≤ 2 * hminus)
    (h6l : (2 : ℝ) ≤ y 5) (h6h : y 5 ≤ 2 * hminus) :
    i7RootBox.mem (fun i => y i * y i) := by
  have b0 : ((i7RootBox.lo 0).toQ : ℝ) ≤ y 0 * y 0 ∧
      y 0 * y 0 ≤ ((i7RootBox.hi 0).toQ : ℝ) := by
    have h := sq_mem_qQlo_qH0sq (y 0) h1l h1h
    norm_num [i7RootBox, qQ, qQlo, q4, qH0sq] at h ⊢
    exact h
  have b1 : ((i7RootBox.lo 1).toQ : ℝ) ≤ y 1 * y 1 ∧
      y 1 * y 1 ≤ ((i7RootBox.hi 1).toQ : ℝ) := by
    have h := sq_mem_q4_qQ (y 1) h2l h2h
    norm_num [i7RootBox, qQ, qQlo, q4, qH0sq] at h ⊢
    exact h
  have b2 : ((i7RootBox.lo 2).toQ : ℝ) ≤ y 2 * y 2 ∧
      y 2 * y 2 ≤ ((i7RootBox.hi 2).toQ : ℝ) := by
    have h := sq_mem_q4_qQ (y 2) h3l h3h
    norm_num [i7RootBox, qQ, qQlo, q4, qH0sq] at h ⊢
    exact h
  have b3 : ((i7RootBox.lo 3).toQ : ℝ) ≤ y 3 * y 3 ∧
      y 3 * y 3 ≤ ((i7RootBox.hi 3).toQ : ℝ) := by
    have h := sq_mem_qQlo_qH0sq (y 3) h4l h4h
    norm_num [i7RootBox, qQ, qQlo, q4, qH0sq] at h ⊢
    exact h
  have b4 : ((i7RootBox.lo 4).toQ : ℝ) ≤ y 4 * y 4 ∧
      y 4 * y 4 ≤ ((i7RootBox.hi 4).toQ : ℝ) := by
    have h := sq_mem_q4_qQ (y 4) h5l h5h
    norm_num [i7RootBox, qQ, qQlo, q4, qH0sq] at h ⊢
    exact h
  have b5 : ((i7RootBox.lo 5).toQ : ℝ) ≤ y 5 * y 5 ∧
      y 5 * y 5 ≤ ((i7RootBox.hi 5).toQ : ℝ) := by
    have h := sq_mem_q4_qQ (y 5) h6l h6h
    norm_num [i7RootBox, qQ, qQlo, q4, qH0sq] at h ⊢
    exact h
  intro i
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5

/-- Root positivity from the two leaf certificates (the main pilot statement). -/
theorem i7_cover_point
    (hL : ∀ x, i7LeafL.mem x → 0 < xOxI7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hR : ∀ x, i7LeafR.mem x → 0 < xOxI7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (y : Fin 6 → ℝ)
    (h1l : 2 * hminus ≤ y 0) (h1h : y 0 ≤ 2 * h0)
    (h2l : (2 : ℝ) ≤ y 1) (h2h : y 1 ≤ 2 * hminus)
    (h3l : (2 : ℝ) ≤ y 2) (h3h : y 2 ≤ 2 * hminus)
    (h4l : 2 * hminus ≤ y 3) (h4h : y 3 ≤ 2 * h0)
    (h5l : (2 : ℝ) ≤ y 4) (h5h : y 4 ≤ 2 * hminus)
    (h6l : (2 : ℝ) ≤ y 5) (h6h : y 5 ≤ 2 * hminus) :
    0 < xOxI7 (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (y 5 * y 5) :=
  PrepCover.cover_point (i7Tree _ hL hR) (i7_coverB _ hL hR) (fun i => y i * y i)
    (i7_y_sq_mem y h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h)

/-- **`n1_i7` end-to-end**: two explicit x-space leaf certificates + the prep
tree cover prove the statement LHS is positive on the whole statement box. -/
theorem n1_i7_e2e
    (hL : ∀ x, i7LeafL.mem x → 0 < xOxI7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hR : ∀ x, i7LeafR.mem x → 0 < xOxI7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (y : Fin 6 → ℝ)
    (h1l : 2 * hminus ≤ y 0) (h1h : y 0 ≤ 2 * h0)
    (h2l : (2 : ℝ) ≤ y 1) (h2h : y 1 ≤ 2 * hminus)
    (h3l : (2 : ℝ) ≤ y 2) (h3h : y 2 ≤ 2 * hminus)
    (h4l : 2 * hminus ≤ y 3) (h4h : y 3 ≤ 2 * h0)
    (h5l : (2 : ℝ) ≤ y 4) (h5h : y 4 ≤ 2 * hminus)
    (h6l : (2 : ℝ) ≤ y 5) (h6h : y 5 ≤ 2 * hminus) :
    0 < FnI7 y := by
  have hpos := i7_cover_point hL hR y h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hbr := xOxI7_sq (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
    h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rw [hbr] at hpos
  exact hpos

/-- The landed `Cover6` checker accepts the same translated tree (interop with
`Kepler.Text.TaylorSecond.NLI6.PosTree6`: the cut is the data `i7Cut` there). -/
def i7PosTree (P : (Fin 6 → ℝ) → Prop)
    (hL : ∀ x, i7LeafL.mem x → P x) (hR : ∀ x, i7LeafR.mem x → P x) : PosTree6 P :=
  .node i7RootBox 1 i7Cut (.leaf i7LeafL hL) (.leaf i7LeafR hR)

theorem i7_posTree_coverB (P : (Fin 6 → ℝ) → Prop)
    (hL : ∀ x, i7LeafL.mem x → P x) (hR : ∀ x, i7LeafR.mem x → P x) :
    (i7PosTree P hL hR).coversB = true := rfl

/-! ### Kernel negative controls (the checker bites) -/

/-- Control 1: a leaf box that is **not** the computed split (the right leaf
carries the left box) is rejected by the kernel. -/
theorem i7_wrongLeaf_coverB_false :
    (PrepCover.node i7RootBox (.fracR 1 q3512)
        (.leaf i7LeafL (P := fun _ => True) (fun _ _ => trivial))
        (.leaf i7LeafL (fun _ _ => trivial))).coverB = false := rfl

/-- Control 2: the same leaf boxes under the **wrong axis** (`fracR 2` instead of
`fracR 1`) are rejected: the cut coordinate is part of the check. -/
theorem i7_wrongAxis_coverB_false :
    (PrepCover.node i7RootBox (.fracR 2 q3512)
        (.leaf i7LeafL (P := fun _ => True) (fun _ _ => trivial))
        (.leaf i7LeafR (fun _ _ => trivial))).coverB = false := rfl

/-! ## 5. `n1_i30`: the 1-leaf prep tree (sanity instance)

HOL path: `ROOT` (no split, `ineqs0.txt:5053`).  Root box (rational outer):
`x1 in [6.3504, 6.4330713225]`, `x2,x3,x5,x6 in [4, 6.068931]`,
`x4 in [6.85444761, 7.02674064]`. -/

/-- The rationalized outer root x-box of `n1_i30`. -/
def i30RootBox : Box6 :=
  ⟨![qH0sq, q4, q4, qI30x4lo, q4, q4], ![qI30x1hi, qQ, qQ, qI30x4hi, qQ, qQ]⟩

/-- The single-leaf tree (`ROOT`). -/
def i30Tree (P : (Fin 6 → ℝ) → Prop) (h : ∀ x, i30RootBox.mem x → P x) :
    PrepCover P :=
  .leaf i30RootBox h

theorem i30_coverB (P : (Fin 6 → ℝ) → Prop) (h : ∀ x, i30RootBox.mem x → P x) :
    (i30Tree P h).coverB = true := rfl

/-- Control 3: an **unsupported** op (`Split[...]`, no semantics here) is
rejected even when the children carry the parent box. -/
theorem i30_splitIdx_coverB_false :
    (PrepCover.node i30RootBox (.splitIdx 1 0 0)
        (.leaf i30RootBox (P := fun _ => True) (fun _ _ => trivial))
        (.leaf i30RootBox (fun _ _ => trivial))).coverB = false := rfl

/-- The statement y box, squared, lands in the translated root box. -/
theorem i30_y_sq_mem (y : Fin 6 → ℝ)
    (h1l : 2 * h0 ≤ y 0) (h1h : y 0 ≤ 7 * h0 / 4 + 1 * hplus / 4)
    (h2l : (2 : ℝ) ≤ y 1) (h2h : y 1 ≤ 2 * hminus)
    (h3l : (2 : ℝ) ≤ y 2) (h3h : y 2 ≤ 2 * hminus)
    (h4l : 1 * h0 / 2 + 3 * hplus / 2 ≤ y 3) (h4h : y 3 ≤ 2 * hplus)
    (h5l : (2 : ℝ) ≤ y 4) (h5h : y 4 ≤ 2 * hminus)
    (h6l : (2 : ℝ) ≤ y 5) (h6h : y 5 ≤ 2 * hminus) :
    i30RootBox.mem (fun i => y i * y i) := by
  have b0 : ((i30RootBox.lo 0).toQ : ℝ) ≤ y 0 * y 0 ∧
      y 0 * y 0 ≤ ((i30RootBox.hi 0).toQ : ℝ) := by
    have h := sq_mem_i30x1 (y 0) h1l h1h
    norm_num [i30RootBox, qQ, q4, qH0sq, qI30x1hi, qI30x4lo, qI30x4hi] at h ⊢
    exact h
  have b1 : ((i30RootBox.lo 1).toQ : ℝ) ≤ y 1 * y 1 ∧
      y 1 * y 1 ≤ ((i30RootBox.hi 1).toQ : ℝ) := by
    have h := sq_mem_q4_qQ (y 1) h2l h2h
    norm_num [i30RootBox, qQ, q4, qH0sq, qI30x1hi, qI30x4lo, qI30x4hi] at h ⊢
    exact h
  have b2 : ((i30RootBox.lo 2).toQ : ℝ) ≤ y 2 * y 2 ∧
      y 2 * y 2 ≤ ((i30RootBox.hi 2).toQ : ℝ) := by
    have h := sq_mem_q4_qQ (y 2) h3l h3h
    norm_num [i30RootBox, qQ, q4, qH0sq, qI30x1hi, qI30x4lo, qI30x4hi] at h ⊢
    exact h
  have b3 : ((i30RootBox.lo 3).toQ : ℝ) ≤ y 3 * y 3 ∧
      y 3 * y 3 ≤ ((i30RootBox.hi 3).toQ : ℝ) := by
    have h := sq_mem_i30x4 (y 3) h4l h4h
    norm_num [i30RootBox, qQ, q4, qH0sq, qI30x1hi, qI30x4lo, qI30x4hi] at h ⊢
    exact h
  have b4 : ((i30RootBox.lo 4).toQ : ℝ) ≤ y 4 * y 4 ∧
      y 4 * y 4 ≤ ((i30RootBox.hi 4).toQ : ℝ) := by
    have h := sq_mem_q4_qQ (y 4) h5l h5h
    norm_num [i30RootBox, qQ, q4, qH0sq, qI30x1hi, qI30x4lo, qI30x4hi] at h ⊢
    exact h
  have b5 : ((i30RootBox.lo 5).toQ : ℝ) ≤ y 5 * y 5 ∧
      y 5 * y 5 ≤ ((i30RootBox.hi 5).toQ : ℝ) := by
    have h := sq_mem_q4_qQ (y 5) h6l h6h
    norm_num [i30RootBox, qQ, q4, qH0sq, qI30x1hi, qI30x4lo, qI30x4hi] at h ⊢
    exact h
  intro i
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5

/-- **`n1_i30` end-to-end** (sanity): the 1-leaf cover plus
`OxXSpaceBridge.xOxF_sq` prove the statement LHS on the whole statement box. -/
theorem n1_i30_e2e
    (h : ∀ x, i30RootBox.mem x → 0 < xOxF (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (y : Fin 6 → ℝ)
    (h1l : 2 * h0 ≤ y 0) (h1h : y 0 ≤ 7 * h0 / 4 + 1 * hplus / 4)
    (h2l : (2 : ℝ) ≤ y 1) (h2h : y 1 ≤ 2 * hminus)
    (h3l : (2 : ℝ) ≤ y 2) (h3h : y 2 ≤ 2 * hminus)
    (h4l : 1 * h0 / 2 + 3 * hplus / 2 ≤ y 3) (h4h : y 3 ≤ 2 * hplus)
    (h5l : (2 : ℝ) ≤ y 4) (h5h : y 4 ≤ 2 * hminus)
    (h6l : (2 : ℝ) ≤ y 5) (h6h : y 5 ≤ 2 * hminus) :
    0 < FnI30 y := by
  have hpos : 0 < xOxF (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4)
      (y 5 * y 5) :=
    PrepCover.cover_point (i30Tree _ h) (i30_coverB _ h) (fun i => y i * y i)
      (i30_y_sq_mem y h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h)
  have hbr := xOxF_sq (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
    (by linarith [h1l]) (by linarith [h1h])
    h2l h2h h3l h3h
    (by linarith [h4l]) (by linarith [h4h])
    h5l h5h h6l h6h
  rw [hbr] at hpos
  exact hpos

end OxPrepInstances

/-! ## 6. Axiom audit -/

#print axioms xOxI7_sq
#print axioms OxPrepInstances.sq_mem_q4_qQ
#print axioms OxPrepInstances.sq_mem_qQlo_qH0sq
#print axioms OxPrepInstances.sq_mem_i30x1
#print axioms OxPrepInstances.sq_mem_i30x4
#print axioms OxPrepInstances.i7_coverB
#print axioms OxPrepInstances.i7Cut_val
#print axioms OxPrepInstances.i7Cut_outer
#print axioms OxPrepInstances.i7_y_sq_mem
#print axioms OxPrepInstances.i7_cover_point
#print axioms OxPrepInstances.n1_i7_e2e
#print axioms OxPrepInstances.i7_posTree_coverB
#print axioms OxPrepInstances.i7_wrongLeaf_coverB_false
#print axioms OxPrepInstances.i7_wrongAxis_coverB_false
#print axioms OxPrepInstances.i30_splitIdx_coverB_false
#print axioms OxPrepInstances.i30_coverB
#print axioms OxPrepInstances.i30_y_sq_mem
#print axioms OxPrepInstances.n1_i30_e2e

end

end Kepler.Text
