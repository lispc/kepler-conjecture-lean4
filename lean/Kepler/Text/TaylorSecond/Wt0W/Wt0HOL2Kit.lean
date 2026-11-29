/-
Kepler.Text.TaylorSecond.Wt0HOL2Kit — lane `wt0-hol2-cse-leaf-w1` (2026-11-27).

The generic **HOL-second-order jet** behind the strict single-leaf certificate
of case 13067 / `LLLLLLLL`: the Lean counterpart of the HOL verifier's
`m_taylor_interval` composition (`formal_ineqs/informal/informal_taylor.hl`
`eval_m_taylor_add/sub/mul/inv/sqrt/matan`, ported exactly in the lane
replay `src/itaylor.py`), with the same channel domains as HOL:

  * value / first channels: enclosures at the **centre point** (exact point
    interval arithmetic, as HOL's `PolyNode`/`eval_m_taylor` `f`/`df` are
    evaluated on the centre domain `y`);
  * second channel: enclosures over the **whole box**, composed with HOL's
    `w`-inflated cross terms — `eval_m_taylor_bound`
    (`f_lo − (Σ w_i |df_i| + err/2) .. f_hi + (Σ w_i |df_i| + err/2)`) and
    `eval_m_taylor_partial_bound` (`df_i ± Σ_j w_j |ddf_ij|`), which is what
    makes the second-order model as tight as the HOL original (the plain
    box-wide `WholeBoxJet` composition loses too much here).

Inflation is computed over exact rational `wQ`, so every emitted interval
stays a `QInterval`.  Soundness of the two inflations is proved once and
generically:
  * `HOL2.mem_VBq`  — the centre-second-order Taylor bound (`taylor3_upper`
    / `taylor3_lower` of `Taylor3.lean`, the landed `m_taylor_bounds`
    counterpart), applied with the jet's own channels;
  * `HOL2.mem_PBQ`  — the first-order bound on a coordinate partial
    (`taylor2_upper`/`taylor2_lower` of `DCTaylor2.lean`) with box gradient
    bounds read off the jet's Hessian channel.

Composed slots reuse the landed unary certificates unchanged:
`invUnaryBox`/`sqrtUnaryBox` (`InvSqrt.lean`) and `matanBoxOf`
(`W1aFJet.lean`, the `matan` endpoint-bracket box).  The generated leaf
assembles one `HOL2Jet` per DAG node; `HOL2.pos_of_slack` is the pass
terminal (centre value + centre gradient + box Hessian, the exact shape of
HOL's `eval_m_taylor_upper_bound` / `check_cell`).

No `axiom` / `sorry` / `admit` / `native_decide`; audited at the tail.
-/
import Kepler.Text.TaylorSecond.Arithmetic
import Kepler.Text.TaylorSecond.DCTaylor2
import Kepler.Text.TaylorSecond.InvSqrt
import Kepler.Text.TaylorSecond.W1aFJet

namespace Kepler.Text.TaylorSecond
namespace HOL2

open Kepler.Text
open Filter
open scoped Topology

/-- The strict-HOL second-order jet: centre value `v`, centre gradient `g`,
whole-box Hessian `e` (lower triangular, as in HOL `second_bounded`). -/
structure HOL2Jet (D : Set (Fin 3 → ℝ)) (c : Fin 3 → ℝ) (wQ : Fin 3 → ℚ)
    (f : (Fin 3 → ℝ) → ℝ) where
  v : QInterval
  g : Fin 3 → QInterval
  e : (i j : Fin 3) → j ≤ i → QInterval
  hc : c ∈ D
  diff2c : ∀ x ∈ D, ContDiffAt ℝ 2 f x
  v_mem : v.mem (f c)
  g_mem : ∀ i, (g i).mem (partial1 i f c)
  e_mem : ∀ x ∈ D, ∀ i j (hij : j ≤ i), (e i j hij).mem (partial2 j i f x)

variable {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
variable {f : (Fin 3 → ℝ) → ℝ}

/-- Symmetric Hessian accessor (proof-irrelevance-free: one canonical form
for every index pair, used both in the data and in the bounds). -/
def eL (J : HOL2Jet D c wQ f) (i j : Fin 3) : QInterval :=
  if h : j ≤ i then J.e i j h else J.e j i (le_of_lt (lt_of_not_ge h))

/-- HOL `sum2_wdf`: `Σ_i w_i · |df_i|` (exact rational). -/
def sum2q (J : HOL2Jet D c wQ f) : ℚ :=
  wQ 0 * (J.g 0).iabs + wQ 1 * (J.g 1).iabs + wQ 2 * (J.g 2).iabs

/-- HOL `eval_m_taylor_error`:
`Σ_k w_k · (w_k · |e_kk| + 2 · Σ_{l<k} w_l · |e_kl|)` (exact rational). -/
def errq (J : HOL2Jet D c wQ f) : ℚ :=
  wQ 0 * (wQ 0 * (eL J 0 0).iabs)
    + wQ 1 * (wQ 1 * (eL J 1 1).iabs + 2 * (wQ 0 * (eL J 1 0).iabs))
    + wQ 2 * (wQ 2 * (eL J 2 2).iabs
        + 2 * (wQ 0 * (eL J 2 0).iabs + wQ 1 * (eL J 2 1).iabs))

/-- HOL `eval_m_taylor_bound`: the box-wide value enclosure. -/
def VBq (J : HOL2Jet D c wQ f) : QInterval :=
  ⟨J.v.lo - (sum2q J + errq J / 2), J.v.hi + (sum2q J + errq J / 2)⟩

/-- HOL `eval_m_taylor_partial_bound`: the box-wide partial enclosures. -/
def PBq (J : HOL2Jet D c wQ f) (i : Fin 3) : QInterval :=
  ⟨(J.g i).lo - ∑ k, wQ k * (eL J i k).iabs,
   (J.g i).hi + ∑ k, wQ k * (eL J i k).iabs⟩

/-- The symmetric Hessian accessor commutes (concrete cases are definitional
by proof irrelevance). -/
theorem eL_comm (J : HOL2Jet D c wQ f) (i j : Fin 3) :
    eL J i j = eL J j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- HOL's box value bound (`eval_m_taylor_bound`) is sound: every box
point's value lies in `VBq J`.  Exactly the landed `taylor3_upper` /
`taylor3_lower` applied with the jet's own centre channels. -/
theorem mem_VBq (J : HOL2Jet D c wQ f)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {x : Fin 3 → ℝ} (hx : x ∈ D) :
    (VBq J).mem (f x) := by
  have hg : ∀ i, |partial1 i f c| ≤ ((J.g i).iabs : ℝ) :=
    fun i => QInterval.abs_le_iabs (J.g_mem i)
  have he : ∀ y ∈ D, ∀ i j, |partial2 j i f y| ≤ ((eL J i j).iabs : ℝ) := by
    intro y hy i j
    by_cases h : j ≤ i
    · simp only [eL, dif_pos h]
      exact QInterval.abs_le_iabs (J.e_mem y hy i j h)
    · simp only [eL, dif_neg h]
      rw [partial2_comm (J.diff2c y hy) j i]
      exact QInterval.abs_le_iabs (J.e_mem y hy j i (le_of_lt (lt_of_not_ge h)))
  have hup := taylor3_upper (f := f) (D := D) (c := c) (w := fun i => (wQ i : ℝ))
      (fc := (J.v.hi : ℝ)) (g := fun i => ((J.g i).iabs : ℝ))
      (e := fun i j => ((eL J i j).iabs : ℝ))
      J.hc hconv J.diff2c hw J.v_mem.2 hg he x hx
  have hdn := taylor3_lower (f := f) (D := D) (c := c) (w := fun i => (wQ i : ℝ))
      (fc := (J.v.lo : ℝ)) (g := fun i => ((J.g i).iabs : ℝ))
      (e := fun i j => ((eL J i j).iabs : ℝ))
      J.hc hconv J.diff2c hw J.v_mem.1 hg he x hx
  have hcast : ((sum2q J + errq J / 2 : ℚ) : ℝ)
      = (∑ i, (wQ i : ℝ) * ((J.g i).iabs : ℝ)
        + (1 / 2 : ℝ) * ∑ i, ∑ j, (wQ i : ℝ) * (wQ j : ℝ) * ((eL J i j).iabs : ℝ)) := by
    simp only [sum2q, errq, Fin.sum_univ_three]
    rw [eL_comm J 0 1, eL_comm J 0 2, eL_comm J 1 2]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · have hlo : ((VBq J).lo : ℝ)
        = (J.v.lo : ℝ) - ((sum2q J + errq J / 2 : ℚ) : ℝ) := by
      simp only [VBq, QInterval.lo]
      push_cast
      ring
    rw [hlo, hcast]
    exact hdn
  · have hhi : ((VBq J).hi : ℝ)
        = (J.v.hi : ℝ) + ((sum2q J + errq J / 2 : ℚ) : ℝ) := by
      simp only [VBq, QInterval.hi]
      push_cast
      ring
    rw [hhi, hcast, ← add_assoc]
    exact hup

/-- HOL's box partial bound (`eval_m_taylor_partial_bound`) is sound: every
box point's `i`-th coordinate partial lies in `PBq J i`.  First-order Taylor
(`taylor2_lower`/`taylor2_upper`) on `partial1 i f` with box gradient bounds
read off the Hessian channel. -/
theorem mem_PBQ (J : HOL2Jet D c wQ f)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {x : Fin 3 → ℝ} (hx : x ∈ D) (i : Fin 3) :
    (PBq J i).mem (partial1 i f x) := by
  have h1 : ∀ y ∈ D, ContDiffAt ℝ 1 (fun z => partial1 i f z) y :=
    fun y hy => contDiffAt_partial1 (J.diff2c y hy) i
  have heg : ∀ y ∈ D, ∀ k, |partial1 k (fun z => partial1 i f z) y| ≤ ((eL J i k).iabs : ℝ) := by
    intro y hy k
    have h2 : partial1 k (fun z => partial1 i f z) y = partial2 k i f y := rfl
    rw [h2]
    by_cases h : k ≤ i
    · simp only [eL, dif_pos h]
      exact QInterval.abs_le_iabs (J.e_mem y hy i k h)
    · simp only [eL, dif_neg h]
      rw [partial2_comm (J.diff2c y hy) k i]
      exact QInterval.abs_le_iabs (J.e_mem y hy k i (le_of_lt (lt_of_not_ge h)))
  have hdn := taylor2_lower (f := fun y => partial1 i f y) (D := D)
      (c := c) (w := fun i => (wQ i : ℝ)) (fc := ((J.g i).lo : ℚ))
      (g := fun k => ((eL J i k).iabs : ℝ)) J.hc hconv h1 hw (J.g_mem i).1 heg x hx
  have hup := taylor2_upper (f := fun y => partial1 i f y) (D := D)
      (c := c) (w := fun i => (wQ i : ℝ)) (fc := ((J.g i).hi : ℚ))
      (g := fun k => ((eL J i k).iabs : ℝ)) J.hc hconv h1 hw (J.g_mem i).2 heg x hx
  have hlo : (((J.g i).lo : ℚ) : ℝ) - ∑ k, (wQ k : ℝ) * ((eL J i k).iabs : ℝ)
      = ((PBq J i).lo : ℝ) := by
    simp only [PBq, QInterval.lo]
    push_cast
    ring
  have hhi : (((J.g i).hi : ℚ) : ℝ) + ∑ k, (wQ k : ℝ) * ((eL J i k).iabs : ℝ)
      = ((PBq J i).hi : ℝ) := by
    simp only [PBq, QInterval.hi]
    push_cast
    ring
  exact ⟨by linarith, by linarith⟩

/-! ## Base jets -/

/-- Rational constant jet. -/
def hRat (q : ℚ) (D : Set (Fin 3 → ℝ)) (c : Fin 3 → ℝ) (wQ : Fin 3 → ℚ)
    (hc : c ∈ D) : HOL2Jet D c wQ (fun _ : Fin 3 → ℝ => ((q : ℚ) : ℝ)) where
  v := QInterval.const q
  g := fun _ => QInterval.const 0
  e := fun _ _ _ => QInterval.const 0
  hc := hc
  diff2c := fun _ _ => contDiffAt_const
  v_mem := QInterval.mem_const
  g_mem := by
    intro i
    have h : partial1 i (fun _ : Fin 3 → ℝ => ((q : ℚ) : ℝ)) c = 0 := by
      simp [partial1]
    rw [h]
    simpa using (QInterval.mem_const (q := (0 : ℚ)))
  e_mem := by
    intro x hx i j hij
    have h : partial2 j i (fun _ : Fin 3 → ℝ => ((q : ℚ) : ℝ)) x = 0 := by
      simp [partial2, partial1]
    rw [h]
    simpa using (QInterval.mem_const (q := (0 : ℚ)))

/-- Constant jet with a rational enclosure. -/
def hCst (a : ℝ) (V : QInterval) (hmem : V.mem a) (D : Set (Fin 3 → ℝ))
    (c : Fin 3 → ℝ) (wQ : Fin 3 → ℚ) (hc : c ∈ D) :
    HOL2Jet D c wQ (fun _ : Fin 3 → ℝ => a) where
  v := V
  g := fun _ => QInterval.const 0
  e := fun _ _ _ => QInterval.const 0
  hc := hc
  diff2c := fun _ _ => contDiffAt_const
  v_mem := hmem
  g_mem := by
    intro i
    have h : partial1 i (fun _ : Fin 3 → ℝ => a) c = 0 := by simp [partial1]
    rw [h]
    simpa using (QInterval.mem_const (q := (0 : ℚ)))
  e_mem := by
    intro x hx i j hij
    have h : partial2 j i (fun _ : Fin 3 → ℝ => a) x = 0 := by simp [partial2, partial1]
    rw [h]
    simpa using (QInterval.mem_const (q := (0 : ℚ)))

/-- Coordinate jet: centre value is the centre point, gradient is the unit
vector, Hessian zero. -/
def hCoord (i : Fin 3) (cQ : Fin 3 → ℚ) (D : Set (Fin 3 → ℝ))
    (hcdef : c = fun k => ((cQ k : ℚ) : ℝ)) (hc : c ∈ D) :
    HOL2Jet D c wQ fun x => x i where
  v := QInterval.const (cQ i)
  g := fun j => if j = i then QInterval.const 1 else QInterval.const 0
  e := fun _ _ _ => QInterval.const 0
  hc := hc
  diff2c := fun _ _ => by fun_prop
  v_mem := by
    have h : c i = ((cQ i : ℚ) : ℝ) := by rw [hcdef]
    rw [h]
    exact QInterval.mem_const
  g_mem := by
    intro j
    rw [partial1_coord i j c]
    by_cases hj : j = i
    · simp only [if_pos hj]
      simpa using (QInterval.mem_const (q := (1 : ℚ)))
    · simp only [if_neg hj]
      simpa using (QInterval.mem_const (q := (0 : ℚ)))
  e_mem := by
    intro x hx j k hjk
    rw [partial2_coord i k j x]
    simpa using (QInterval.mem_const (q := (0 : ℚ)))

/-! ## Additive/multiplicative jets -/

/-- Addition. -/
def hAdd (Ja : HOL2Jet D c wQ f) (Jb : HOL2Jet D c wQ g) :
    HOL2Jet D c wQ (fun x => f x + g x) where
  v := Ja.v.add Jb.v
  g := fun i => (Ja.g i).add (Jb.g i)
  e := fun i j hij => (Ja.e i j hij).add (Jb.e i j hij)
  hc := Ja.hc
  diff2c := fun x hx => (Ja.diff2c x hx).add (Jb.diff2c x hx)
  v_mem := QInterval.mem_add Ja.v_mem Jb.v_mem
  g_mem := by
    intro i
    have h1 : ContDiffAt ℝ 1 f c := (Ja.diff2c c Ja.hc).of_le (by norm_num)
    have h2 : ContDiffAt ℝ 1 g c := (Jb.diff2c c Jb.hc).of_le (by norm_num)
    rw [partial1_add h1 h2]
    exact QInterval.mem_add (Ja.g_mem i) (Jb.g_mem i)
  e_mem := by
    intro x hx i j hij
    rw [partial2_add (Ja.diff2c x hx) (Jb.diff2c x hx)]
    exact QInterval.mem_add (Ja.e_mem x hx i j hij) (Jb.e_mem x hx i j hij)

/-- Subtraction. -/
def hSub (Ja : HOL2Jet D c wQ f) (Jb : HOL2Jet D c wQ g) :
    HOL2Jet D c wQ (fun x => f x - g x) where
  v := Ja.v.sub Jb.v
  g := fun i => (Ja.g i).sub (Jb.g i)
  e := fun i j hij => (Ja.e i j hij).sub (Jb.e i j hij)
  hc := Ja.hc
  diff2c := fun x hx => (Ja.diff2c x hx).sub (Jb.diff2c x hx)
  v_mem := QInterval.mem_sub Ja.v_mem Jb.v_mem
  g_mem := by
    intro i
    have h1 : ContDiffAt ℝ 1 f c := (Ja.diff2c c Ja.hc).of_le (by norm_num)
    have h2 : ContDiffAt ℝ 1 g c := (Jb.diff2c c Jb.hc).of_le (by norm_num)
    rw [partial1_sub h1 h2]
    exact QInterval.mem_sub (Ja.g_mem i) (Jb.g_mem i)
  e_mem := by
    intro x hx i j hij
    rw [partial2_sub (Ja.diff2c x hx) (Jb.diff2c x hx)]
    exact QInterval.mem_sub (Ja.e_mem x hx i j hij) (Jb.e_mem x hx i j hij)

/-- Multiplication — HOL `eval_m_taylor_mul`, in `partial2_mul`'s grouping. -/
def hMul (Ja : HOL2Jet D c wQ f) (Jb : HOL2Jet D c wQ g)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ)) :
    HOL2Jet D c wQ (fun x => f x * g x) where
  v := Ja.v.mul Jb.v
  g := fun i => ((Ja.v).mul (Jb.g i)).add ((Jb.v).mul (Ja.g i))
  e := fun i j hij =>
    (((VBq Ja).mul (Jb.e i j hij)).add
      ((PBq Jb i).mul (PBq Ja j))).add
      (((VBq Jb).mul (Ja.e i j hij)).add
        ((PBq Ja i).mul (PBq Jb j)))
  hc := Ja.hc
  diff2c := fun x hx => (Ja.diff2c x hx).mul (Jb.diff2c x hx)
  v_mem := QInterval.mem_mul Ja.v_mem Jb.v_mem
  g_mem := by
    intro i
    have h1 : ContDiffAt ℝ 1 f c := (Ja.diff2c c Ja.hc).of_le (by norm_num)
    have h2 : ContDiffAt ℝ 1 g c := (Jb.diff2c c Jb.hc).of_le (by norm_num)
    rw [partial1_mul h1 h2]
    exact QInterval.mem_add
      (QInterval.mem_mul Ja.v_mem (Jb.g_mem i))
      (QInterval.mem_mul Jb.v_mem (Ja.g_mem i))
  e_mem := by
    intro x hx i j hij
    rw [partial2_mul (Ja.diff2c x hx) (Jb.diff2c x hx)]
    have hfa : (f x) ∈ Set.Icc ((VBq Ja).lo : ℝ) ((VBq Ja).hi : ℝ) :=
      mem_VBq Ja hconv hw hx
    have hfb : (g x) ∈ Set.Icc ((VBq Jb).lo : ℝ) ((VBq Jb).hi : ℝ) :=
      mem_VBq Jb hconv hw hx
    have hpa : partial1 i f x ∈ Set.Icc ((PBq Ja i).lo : ℝ) ((PBq Ja i).hi : ℝ) :=
      mem_PBQ Ja hconv hw hx i
    have hpb : partial1 i g x ∈ Set.Icc ((PBq Jb i).lo : ℝ) ((PBq Jb i).hi : ℝ) :=
      mem_PBQ Jb hconv hw hx i
    have hpaj : partial1 j f x ∈ Set.Icc ((PBq Ja j).lo : ℝ) ((PBq Ja j).hi : ℝ) :=
      mem_PBQ Ja hconv hw hx j
    have hpbj : partial1 j g x ∈ Set.Icc ((PBq Jb j).lo : ℝ) ((PBq Jb j).hi : ℝ) :=
      mem_PBQ Jb hconv hw hx j
    have hea := Ja.e_mem x hx i j hij
    have heb := Jb.e_mem x hx i j hij
    exact QInterval.mem_add
      (QInterval.mem_add (QInterval.mem_mul hfa heb) (QInterval.mem_mul hpb hpaj))
      (QInterval.mem_add (QInterval.mem_mul hfb hea) (QInterval.mem_mul hpa hpbj))

/-! ## Unary composition jets (HOL `eval_m_taylor_inv/sqrt/matan`) -/

/-- Generic unary composition (HOL's `u ∘ f` second-order rule
`(u'' f')·f' + u' f''`): centre value/gradient through `U`, box Hessian
through `UB` with `PBq`-inflated gradients. -/
def hComp (u : ℝ → ℝ) {f : (Fin 3 → ℝ) → ℝ}
    (Ja : HOL2Jet D c wQ f)
    (U : UnaryBox u (Ja.v)) (UB : UnaryBox u (VBq Ja))
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ)) :
    HOL2Jet D c wQ (u ∘ f) where
  v := U.value
  g := fun i => U.first.mul (Ja.g i)
  e := fun i j hij =>
    (((UB.second).mul (PBq Ja j)).mul (PBq Ja i)).add
      (UB.first.mul (Ja.e i j hij))
  hc := Ja.hc
  diff2c := fun x hx =>
    (UB.smooth (f x) (mem_VBq Ja hconv hw hx)).comp x (Ja.diff2c x hx)
  v_mem := U.value_mem (f c) Ja.v_mem
  g_mem := by
    intro i
    have huc : ContDiffAt ℝ 1 u (f c) :=
      (U.smooth (f c) Ja.v_mem).of_le (by norm_num)
    have hfc : ContDiffAt ℝ 1 f c := (Ja.diff2c c Ja.hc).of_le (by norm_num)
    rw [partial1_comp huc hfc, U.first_eq (f c) Ja.v_mem]
    exact QInterval.mem_mul (U.first_mem (f c) Ja.v_mem) (Ja.g_mem i)
  e_mem := by
    intro x hx i j hij
    have hfx : f x ∈ Set.Icc ((VBq Ja).lo : ℝ) ((VBq Ja).hi : ℝ) :=
      mem_VBq Ja hconv hw hx
    have hux : ContDiffAt ℝ 2 u (f x) := UB.smooth (f x) hfx
    rw [partial2_comp hux (Ja.diff2c x hx),
      UB.first_eq (f x) hfx, UB.second_eq (f x) hfx]
    have hpi : partial1 i f x ∈ Set.Icc ((PBq Ja i).lo : ℝ) ((PBq Ja i).hi : ℝ) :=
      mem_PBQ Ja hconv hw hx i
    have hpj : partial1 j f x ∈ Set.Icc ((PBq Ja j).lo : ℝ) ((PBq Ja j).hi : ℝ) :=
      mem_PBQ Ja hconv hw hx j
    have hea := Ja.e_mem x hx i j hij
    exact QInterval.mem_add
      (QInterval.mem_mul (QInterval.mem_mul (UB.second_mem (f x) hfx) hpj) hpi)
      (QInterval.mem_mul (UB.first_mem (f x) hfx) hea)

/-! ## The pass terminal -/

/-- The pass slack: HOL `eval_m_taylor_upper_bound < 0` negated, i.e.
`f(c).lo − (Σ w_i |df_i| + err/2)`. -/
def slack (J : HOL2Jet D c wQ f) : ℝ :=
  (J.v.lo : ℝ) - ((sum2q J + errq J / 2 : ℚ) : ℝ)

/-- **Pass terminal.**  If the slack is positive, `f` is positive on the
whole box — the exact shape of HOL's `check_cell` pass. -/
theorem pos_of_slack (J : HOL2Jet D c wQ f)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (hslack : 0 < slack J) :
    ∀ x ∈ D, 0 < f x := by
  have hg : ∀ i, |partial1 i f c| ≤ ((J.g i).iabs : ℝ) :=
    fun i => QInterval.abs_le_iabs (J.g_mem i)
  have he : ∀ y ∈ D, ∀ i j, |partial2 j i f y| ≤ ((eL J i j).iabs : ℝ) := by
    intro y hy i j
    by_cases h : j ≤ i
    · simp only [eL, dif_pos h]
      exact QInterval.abs_le_iabs (J.e_mem y hy i j h)
    · simp only [eL, dif_neg h]
      rw [partial2_comm (J.diff2c y hy) j i]
      exact QInterval.abs_le_iabs (J.e_mem y hy j i (le_of_lt (lt_of_not_ge h)))
  intro x hx
  have h := taylor3_lower (f := f) (D := D) (c := c) (w := fun i => (wQ i : ℝ))
      (fc := (J.v.lo : ℝ)) (g := fun i => ((J.g i).iabs : ℝ))
      (e := fun i j => ((eL J i j).iabs : ℝ))
      J.hc hconv J.diff2c hw J.v_mem.1 hg he x hx
  have hcast : ((sum2q J + errq J / 2 : ℚ) : ℝ)
      = (∑ i, (wQ i : ℝ) * ((J.g i).iabs : ℝ)
        + (1 / 2 : ℝ) * ∑ i, ∑ j, (wQ i : ℝ) * (wQ j : ℝ) * ((eL J i j).iabs : ℝ)) := by
    simp only [sum2q, errq, Fin.sum_univ_three]
    rw [eL_comm J 0 1, eL_comm J 0 2, eL_comm J 1 2]
    push_cast
    ring
  have hs : slack J = (J.v.lo : ℝ) - ((sum2q J + errq J / 2 : ℚ) : ℝ) := rfl
  linarith

#print axioms HOL2.mem_VBq
#print axioms HOL2.mem_PBQ
#print axioms HOL2.hRat
#print axioms HOL2.hCst
#print axioms HOL2.hCoord
#print axioms HOL2.hAdd
#print axioms HOL2.hSub
#print axioms HOL2.hMul
#print axioms HOL2.hComp
#print axioms HOL2.pos_of_slack

end HOL2
end Kepler.Text.TaylorSecond
