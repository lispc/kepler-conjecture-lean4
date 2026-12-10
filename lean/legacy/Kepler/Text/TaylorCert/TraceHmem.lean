/-
Kepler.Text.TaylorCert.TraceHmem — lane `taylor-cert-hmem-trace-w1` (2026-12-02).

**From traces to `ValidA.h_mem`, end to end.**

`h_mem_of_traces` is the recipe: for each consumed Hessian entry `(i,j)`,
`j ≤ i`, the generator supplies one trace whose root interval *is* `H_int i j`
and whose real root value is `∂²_{j,i} f` on the box.  `traceCheck_sound` then
proves the whole-box inclusion.  Nothing consumes a pre-existing `e_mem`: the
only non-arithmetic input is the per-entry identification
`SemAt t root x = ∂²_{j,i} f x` — an analytic statement about `f`, not a
certificate fact (for `f` given as a DAG this is proved once by symbolic
differentiation replay; it is *not* claimed by `traceCheck`).

`validA_of_traces` assembles the `ValidA` record, so the landed
`tmCheckA_sound` runs unchanged.

The worked instance is `f x = x³ + 1` on `[1/2,1]`: the Hessian is `6x`, one
3-node trace (`coord → ·6`) certifies the whole-box enclosure `[3,6]`, and the
Variant A leaf passes `tmCheckA` — all standard three.  `pilDataNarrow` is the
"consistent narrowing" control: `H_int = [2,5]` still passes `tmCheckA` (and the
slack shrinks consistently), but `ValidA` fails at `x = 1` where `∂²f = 6`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.TraceSound
import Kepler.Text.TaylorCert.Affine

namespace Kepler.Text.TaylorCert
namespace TraceHmem

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_le toQ_lt toQ_dZero)

set_option autoImplicit false

/-! ## The recipe -/

/-- **`h_mem` from one trace per Hessian entry.** -/
theorem h_mem_of_traces {n : Nat} {f : (Fin n → ℝ) → ℝ} {B : Box n}
    {H : Fin n → Fin n → QI}
    (hcert : ∀ i j (hij : j ≤ i), ∃ t : Trace n,
      traceCheck B t = true ∧ t.rootOut = H i j ∧
      ∀ x ∈ B.toSet, SemAt t t.root x = partial2 j i f x) :
    ∀ x ∈ B.toSet, ∀ i j (hij : j ≤ i), (H i j).toQI.mem (partial2 j i f x) := by
  intro x hx i j hij
  obtain ⟨t, hck, hroot, hsem⟩ := hcert i j hij
  have h := traceCheck_sound hck x hx
  rw [hroot] at h
  rwa [hsem x hx] at h

/-- **`ValidA` assembled from traces.**  `f_mem`/`g_mem`/`diff2c` stay as
before; `h_mem` comes from `h_mem_of_traces`. -/
theorem validA_of_traces {n : Nat} {f : (Fin n → ℝ) → ℝ} {B : Box n}
    {d : AffineData n}
    (hf : d.fint.toQI.mem (f d.cR))
    (hg : ∀ i, (d.gint i).toQI.mem (partial1 i f d.cR))
    (hdiff : ∀ x ∈ B.toSet, ContDiffAt ℝ 2 f x)
    (hH : ∀ i j (hij : j ≤ i), ∃ t : Trace n,
      traceCheck B t = true ∧ t.rootOut = d.Hint i j ∧
      ∀ x ∈ B.toSet, SemAt t t.root x = partial2 j i f x) :
    ValidA f B d :=
  ⟨hf, hg, h_mem_of_traces hH, hdiff⟩

/-- **Sharing recipe**: all consumed Hessian entries from *one* trace, one root
index per entry.  With `n = 6` the lower triangle has 21 entries, so one DAG can
share common subexpressions across all of them. -/
theorem h_mem_of_shared_trace {n : Nat} {f : (Fin n → ℝ) → ℝ} {B : Box n}
    {H : Fin n → Fin n → QI} (t : Trace n) (roots : Fin n → Fin n → Nat)
    (hck : traceCheck B t = true)
    (hroot : ∀ i j (hij : j ≤ i), t.ivs.getD (roots i j) izero = H i j)
    (hin : ∀ i j (hij : j ≤ i), roots i j < t.nodes.length)
    (hsem : ∀ i j (hij : j ≤ i), ∀ x ∈ B.toSet,
      SemAt t (roots i j) x = partial2 j i f x) :
    ∀ x ∈ B.toSet, ∀ i j (hij : j ≤ i), (H i j).toQI.mem (partial2 j i f x) := by
  intro x hx i j hij
  have h := traceCheck_node_sound hck x hx (roots i j) (hin i j hij)
  rw [hroot i j hij] at h
  rwa [hsem i j hij x hx] at h

/-! ## Exact rational literals -/

def qz : QR := ⟨0, 0⟩
def q1 : QR := ⟨1, 0⟩
def q2 : QR := ⟨2, 0⟩
def q3 : QR := ⟨3, 0⟩
def q5 : QR := ⟨5, 0⟩
def q6 : QR := ⟨6, 0⟩
def qHalf : QR := ⟨1, 1⟩
def q3_4 : QR := ⟨3, 3⟩
def q1_4 : QR := ⟨1, 3⟩
def q27_16 : QR := ⟨27, 15⟩
def q91_64 : QR := ⟨91, 63⟩

theorem qz_toQ : qz.toQ = 0 := by norm_num [qz, QR.toQ]
theorem q1_toQ : q1.toQ = 1 := by norm_num [q1, QR.toQ]
theorem q2_toQ : q2.toQ = 2 := by norm_num [q2, QR.toQ]
theorem q3_toQ : q3.toQ = 3 := by norm_num [q3, QR.toQ]
theorem q5_toQ : q5.toQ = 5 := by norm_num [q5, QR.toQ]
theorem q6_toQ : q6.toQ = 6 := by norm_num [q6, QR.toQ]
theorem qHalf_toQ : qHalf.toQ = 1 / 2 := by norm_num [qHalf, QR.toQ]
theorem q3_4_toQ : q3_4.toQ = 3 / 4 := by norm_num [q3_4, QR.toQ]
theorem q1_4_toQ : q1_4.toQ = 1 / 4 := by norm_num [q1_4, QR.toQ]
theorem q27_16_toQ : q27_16.toQ = 27 / 16 := by norm_num [q27_16, QR.toQ]
theorem q91_64_toQ : q91_64.toQ = 91 / 64 := by norm_num [q91_64, QR.toQ]

/-! ## Worked instance: `f x = x³ + 1` on `[1/2,1]`, Hessian `6x` -/

abbrev pilF : (Fin 1 → ℝ) → ℝ := fun x => x 0 ^ 3 + 1

def pilBox : Box 1 := ⟨fun _ => qHalf, fun _ => q1⟩

/-- `∂²(x ↦ x³+1) = 6x` as a 3-node trace: `coord`, `const 6`, `mul`. -/
def trace6x : Trace 1 where
  nodes := [
    ⟨.coord 0, [], ⟨qHalf, q1⟩⟩,
    ⟨.const q6, [], ⟨q6, q6⟩⟩,
    ⟨.mul, [0, 1], ⟨q3, q6⟩⟩]
  root := 2

theorem trace6x_check : traceCheck pilBox trace6x = true := by decide

theorem trace6x_root : trace6x.rootOut = ⟨q3, q6⟩ := rfl

theorem trace6x_sem (x : Fin 1 → ℝ) : SemAt trace6x trace6x.root x = 6 * x 0 := by
  simp [SemAt, trace6x, evalFrom, Node.sem, q6_toQ]
  ring

/-! ### Derivative bridge for `x³ + 1` -/

theorem hasFDerivAt_cube1 (c : Fin 1 → ℝ) :
    HasFDerivAt pilF
      (((3 * (c 0) ^ 2) • ContinuousLinearMap.proj (0 : Fin 1)) :
        (Fin 1 → ℝ) →L[ℝ] ℝ) c := by
  show HasFDerivAt (fun x : Fin 1 → ℝ => x 0 ^ 3 + 1) _ c
  have h1 : HasFDerivAt (fun x : Fin 1 → ℝ => x 0)
      (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ) c :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (i := (0 : Fin 1)) c
  have h2 : HasFDerivAt (fun x : Fin 1 → ℝ => x 0 ^ 3)
      (((3 * (c 0) ^ 2) • ContinuousLinearMap.proj (0 : Fin 1)) :
        (Fin 1 → ℝ) →L[ℝ] ℝ) c := by
    simpa using h1.pow 3
  simpa using h2.add_const 1

theorem partial1_cube1 (c : Fin 1 → ℝ) : partial1 0 pilF c = 3 * (c 0) ^ 2 := by
  rw [partial1, (hasFDerivAt_cube1 c).fderiv]
  simp [coord, smul_apply, Pi.single_eq_same]

theorem hasFDerivAt_cubeGrad (x : Fin 1 → ℝ) :
    HasFDerivAt (fun y : Fin 1 → ℝ => 3 * y 0 ^ 2)
      (((6 * x 0) • ContinuousLinearMap.proj (0 : Fin 1)) :
        (Fin 1 → ℝ) →L[ℝ] ℝ) x := by
  have h1 : HasFDerivAt (fun y : Fin 1 → ℝ => y 0)
      (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ) x :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (i := (0 : Fin 1)) x
  have h2 : HasFDerivAt (fun y : Fin 1 → ℝ => y 0 ^ 2)
      (((2 * x 0) • ContinuousLinearMap.proj (0 : Fin 1)) :
        (Fin 1 → ℝ) →L[ℝ] ℝ) x := by
    simpa using h1.pow 2
  have h3 : HasFDerivAt ((3 : ℝ) • fun y : Fin 1 → ℝ => y 0 ^ 2)
      ((3 : ℝ) • ((2 * x 0) • (ContinuousLinearMap.proj (0 : Fin 1) :
        (Fin 1 → ℝ) →L[ℝ] ℝ))) x :=
    h2.const_smul (3 : ℝ)
  have hfun : ((3 : ℝ) • fun y : Fin 1 → ℝ => y 0 ^ 2)
      = fun y : Fin 1 → ℝ => 3 * y 0 ^ 2 := by
    funext y
    simp [Pi.smul_apply, smul_eq_mul]
  have hder : ((3 : ℝ) • ((2 * x 0) • (ContinuousLinearMap.proj (0 : Fin 1) :
        (Fin 1 → ℝ) →L[ℝ] ℝ)))
      = ((6 * x 0) • ContinuousLinearMap.proj (0 : Fin 1)) := by
    ext v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hfun, hder] at h3
  exact h3

theorem partial2_cube1 (x : Fin 1 → ℝ) : partial2 0 0 pilF x = 6 * x 0 := by
  rw [partial2]
  have hfun : (fun y : Fin 1 → ℝ => partial1 0 pilF y)
      = fun y : Fin 1 → ℝ => 3 * y 0 ^ 2 := by
    funext y; exact partial1_cube1 y
  rw [hfun, (hasFDerivAt_cubeGrad x).fderiv]
  simp [coord, smul_apply, Pi.single_eq_same]

/-! ### The certificate -/

def pilData : AffineData 1 where
  c := fun _ => q3_4
  w := fun _ => q1_4
  fint := QI.const q91_64
  gint := fun _ => QI.const q27_16
  Hint := fun _ _ => ⟨q3, q6⟩

def pilCert : CertA 1 := ⟨pilBox, pilData⟩

theorem pilData_cR : pilData.cR = fun _ => (3 / 4 : ℝ) := by
  funext i
  norm_num [AffineData.cR, pilData, q3_4_toQ]

theorem pilValid : ValidA pilF pilBox pilData := by
  refine validA_of_traces ?_ ?_ ?_ ?_
  · rw [pilData_cR]
    norm_num [pilData, pilF, q91_64_toQ, QI.const, QI.toQI, QInterval.mem]
  · intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    rw [hi, pilData_cR]
    rw [partial1_cube1]
    norm_num [pilData, q27_16_toQ, QI.const, QI.toQI, QInterval.mem]
  · intro x _
    fun_prop
  · intro i j hij
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    have hj : j = (0 : Fin 1) := Subsingleton.elim j 0
    subst hi
    subst hj
    refine ⟨trace6x, trace6x_check, ?_, ?_⟩
    · rfl
    · intro x _
      rw [trace6x_sem, partial2_cube1]

theorem pilCheck : tmCheckA pilCert = true := by decide

/-- **End-to-end**: the trace-certified Hessian drives `tmCheckA_sound`. -/
theorem pilSound : ∀ x ∈ pilBox.toSet, 0 < pilF x :=
  tmCheckA_sound pilValid pilCheck

/-! ## "Consistent narrowing" control: `H_int = [2,5]` -/

def pilDataNarrow : AffineData 1 :=
  { pilData with Hint := fun _ _ => ⟨q2, q5⟩ }

def pilCertNarrow : CertA 1 := ⟨pilBox, pilDataNarrow⟩

/-- Narrowing `H_int` (and therefore the slack) still passes the data check. -/
theorem narrowCheck : tmCheckA pilCertNarrow = true := by decide

/-- ... but `ValidA` fails: at `x = 1` the true Hessian entry is `6 ∉ [2,5]`. -/
theorem narrowNotValid : ¬ ValidA pilF pilBox pilDataNarrow := by
  intro hV
  have hx : (fun _ : Fin 1 => (1 : ℝ)) ∈ pilBox.toSet := by
    intro i
    norm_num [pilBox, qHalf_toQ, q1_toQ]
  have h := hV.h_mem (fun _ => (1 : ℝ)) hx 0 0 (le_refl _)
  rw [partial2_cube1] at h
  norm_num [pilDataNarrow, pilData, q2_toQ, q5_toQ, QI.toQI, QInterval.mem] at h

/-- The trace root does **not** cover the narrowed interval: a generator cannot
reuse `trace6x` to certify `H_int = [2,5]`. -/
theorem narrowRootMismatch : trace6x.rootOut ≠ (⟨q2, q5⟩ : QI) := by
  decide

/-! ## Axiom audit -/

#print axioms h_mem_of_traces
#print axioms h_mem_of_shared_trace
#print axioms validA_of_traces
#print axioms pilSound
#print axioms narrowNotValid

end TraceHmem
end Kepler.Text.TaylorCert
