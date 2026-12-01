/-
Kepler.Text.TaylorSecond.NLI6.MVTCollapseProbe — lane `mvt-collapse-kit-w1` (2026-12-01).

**Micro end-to-end probe for the collapse rule** (SYNTHETIC — this is *not* a
real IXPOTPA / 8293089898 leaf and says nothing about the pilot's G3/G5):

* function `f x = (x 0)^2` on the box `[1, 2]`, centre `3/2`, width `1/2`;
* the leaf jet is built by the *existing* kit composition
  `hCoordN` / `dCoordK` / `hMulN` / `dMul`, with `JetEqN` from
  `stepCoordN` / `stepMulN` (no hand-written certificate data);
* `checkCollapse` on axis `0` is decided **in the kernel** (`decide +kernel`):
  the derivative enclosure is `dPB = [3 − 1, 3 + 1] = [2, 4]`;
* the semantic chain `checkCollapse → PBqN → MVT → face terminal` proves
  `∀ x ∈ [1,2], 0 < x²`.

A second kernel check exercises the `hi` branch (negative derivative) on the
data-only jet `3 − x`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.MVTCollapse
import Kepler.Text.TaylorSecond.NLI6.Steps

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dOne dZeroI toQI_const toQ_dOne)

set_option autoImplicit false

/-! ## The synthetic box and function -/

/-- The synthetic probe box, lower end. -/
def probeLo : Fin 1 → ℝ := fun _ => 1

/-- The synthetic probe box, upper end. -/
def probeHi : Fin 1 → ℝ := fun _ => 2

/-- The synthetic probe centre. -/
def probeC : Fin 1 → ℝ := fun _ => ((3 / 2 : ℚ) : ℝ)

/-- The rational centre (`hCoordN` input). -/
def probeCQ : Fin 1 → ℚ := fun _ => 3 / 2

/-- The synthetic probe half-width. -/
def probeWQ : Fin 1 → ℚ := fun _ => 1 / 2

/-- The half-width as a `QR` (`1/2` is exactly on the grid). -/
def probeW : Fin 1 → QR := fun _ => ⟨1, 1⟩

/-- The synthetic target: `x ↦ x₀²`. -/
def probeF : (Fin 1 → ℝ) → ℝ := fun x => x 0 * x 0

theorem probeC_eq : probeC = fun k => ((probeCQ k : ℚ) : ℝ) := rfl

theorem probeC_mem : probeC ∈ Box probeLo probeHi := by
  intro i
  fin_cases i
  norm_num [Box, probeLo, probeHi, probeC]

theorem probeW_toQ (i : Fin 1) : (probeW i).toQ = probeWQ i := by
  fin_cases i
  norm_num [probeW, probeWQ, QR.toQ]

theorem probeHconv : ∀ x ∈ Box probeLo probeHi, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    (fun i => probeC i + t * (x i - probeC i)) ∈ Box probeLo probeHi :=
  fun _ hx _ ht => box_seg_mem probeC_mem hx ht

theorem probeHw : ∀ x ∈ Box probeLo probeHi, ∀ i, |x i - probeC i| ≤ (probeWQ i : ℝ) := by
  intro x hx i
  fin_cases i
  have h1 : (1 : ℝ) ≤ x 0 := (hx 0).1
  have h2 : x 0 ≤ 2 := (hx 0).2
  rw [abs_le]
  constructor <;> norm_num [probeC, probeWQ] <;> linarith

/-! ## Semantic jet and data jet through the landed kit steps -/

/-- The coordinate jet `x ↦ x₀` centred at `3/2`. -/
noncomputable def probeCoord : HOL2JetN (Box probeLo probeHi) probeC probeWQ (fun x => x 0) :=
  hCoordN 0 probeCQ (Box probeLo probeHi) probeC probeC_eq probeC_mem probeWQ

/-- The coordinate data: value `3/2`, gradient `1`, zero Hessian. -/
def probeXa : Jet 1 := dCoordK (n := 1) (⟨3, 1⟩ : QR) (fun _ => QI.const dOne)

/-- `stepCoordN`: the coordinate data is the grid value of the coordinate jet. -/
theorem probeCoordEq : JetEqN (gridJetN probeCoord) probeXa :=
  stepCoordN 0 probeCQ (⟨3, 1⟩ : QR) (by norm_num [probeCQ, QR.toQ])
    (fun _ => QI.const dOne)
    (by intro k; fin_cases k; rw [toQI_const, toQ_dOne]; simp)
    probeC_eq probeC_mem

/-- The semantic squared jet `x ↦ x₀²` (the kit multiplication rule). -/
noncomputable def probeJ : HOL2JetN (Box probeLo probeHi) probeC probeWQ probeF :=
  gridJetN (hMulN (gridJetN probeCoord) (gridJetN probeCoord) probeHconv probeHw)

/-- The data squared jet (`dMul` of two coordinate nodes). -/
def probeX : Jet 1 := dMul (n := 1) probeW probeXa probeXa

/-- `stepMulN`: the squared data is the grid value of the squared jet. -/
theorem probeJetEq : JetEqN probeJ probeX :=
  stepMulN (w := probeW) probeCoordEq probeCoordEq probeW_toQ probeHconv probeHw

/-! ## Kernel checks of the certificate predicate -/

/-- The node: collapse axis `0` to its lower face. -/
def probeNodeLo : CollapseNode 1 := ⟨0, CollapseSide.lo⟩

/-- The node: collapse axis `0` to its upper face. -/
def probeNodeHi : CollapseNode 1 := ⟨0, CollapseSide.hi⟩

/-- **Kernel check (pass)**: `dPB = [2, 4]`, so `0 ≤ lo` and the `lo` collapse
is certified. -/
theorem probeCheckLo : checkCollapse probeW probeX probeNodeLo = true := by decide +kernel

/-- **Kernel check (fail)**: the upper derivative enclosure `4` is not negative,
so `hi` must not certify on the same jet. -/
theorem probeCheckHiFalse : checkCollapse probeW probeX probeNodeHi = false := by decide +kernel

/-- The decreasing synthetic data `3 − x`: gradient `−1`, zero Hessian. -/
def probeXDec : Jet 1 := dSub (n := 1) (dRat (n := 1) (⟨3, 0⟩ : QR)) probeXa

/-- **Kernel check (pass, `hi`)**: `dPB = [−1, −1]`, so the `hi` collapse is
certified on a decreasing function. -/
theorem probeCheckHiTrue : checkCollapse probeW probeXDec probeNodeHi = true := by decide +kernel

/-! ## End-to-end: data check ⇒ positivity on the box -/

/-- Positivity on the lower face `x₀ = 1`. -/
theorem probeFace : ∀ y ∈ Box probeLo probeHi, y 0 = probeLo 0 → 0 < probeF y := by
  intro y hy hy0
  have hy1 : y 0 = 1 := by simpa [probeLo] using hy0
  rw [probeF, hy1]
  norm_num

/-- **End-to-end probe**: the kernel-decided collapse check on `x₀²` proves
`0 < x₀²` on the whole box `[1,2]`.  `SORRY`-free and standard three. -/
theorem probe_end_to_end : ∀ x ∈ Box probeLo probeHi, 0 < probeF x :=
  pos_of_collapse_check_lo (J := probeJ) probeHw probeJetEq probeW_toQ
    probeCheckLo probeFace

#print axioms probeCheckLo
#print axioms probeCheckHiFalse
#print axioms probeCheckHiTrue
#print axioms probeJetEq
#print axioms probe_end_to_end

end NLI6
end Kepler.Text.TaylorSecond
