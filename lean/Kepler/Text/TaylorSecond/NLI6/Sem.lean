/-
Kepler.Text.TaylorSecond.NLI6.Sem — lane `nli-6d-lift-w1` (2026-11-29).

**Step 3a: the semantic layer at `Fin n`** — the `Fin n` counterpart of
`Kepler.Text.TaylorSecond.HOL2` (`Wt0HOL2Kit.lean`, which stays untouched and
keeps serving the 3D wt0 leaf):

* `HOL2JetN` (centre value, centre gradient, whole-box Hessian with dependent
  `j ≤ i` proof arguments, and the four membership/hypothesis fields);
* the derived quantities `sum2qN` / `errqN` / `VBqN` / `PBqN` and their
  soundness (`mem_VBqN`, `mem_PBQN`) through the **generic** Taylor bounds
  `taylorN_upper` / `taylorN_lower` / `taylor2N_upper` / `taylor2N_lower`
  (`Nli6d/TaylorN.lean`);
* the base/composite jets `hRatN` … `hCompN` (dimension-generic copies of the
  3D `hRat` … `hComp`);
* `slackN` and the pass terminal `pos_of_slackN`;
* `gridJetN` (the grid-rounded jet) and the certified relation `JetEqN` between
  a `HOL2JetN` and the `Jet n` data, plus the channel bridges
  `sum2q_eqN` / `errq_eqN` / `infl_eqN` / `VBq_eqN` / `PBq_eqN` that turn the
  `Jet n` data ops into the semantic quantities.

`errqN` is the **full double sum** `Σ_i Σ_j w_i w_j |e_ij|`, which is the same
rational as the 3D triangular `errq` (`Σ_i w_i (w_i |e_ii| + 2 Σ_{j<i} w_j
|e_ij|)`) because `eL` is symmetric by construction; summing in matrix order
makes the data bridge (`errq_eqN`) a two-level fold congruence instead of an
index-reindexing argument.  See `DELIVERY.md` D1.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.Jet6
import Kepler.Text.TaylorSecond.NLI6.TaylorN

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI roundQI roundOutK outer_roundOutK dZeroI dOne dTwo dHalf dZero
  dPos dNeg dNe dInvOK dSqrtOK SqrtSide toQ_add toQ_sub toQ_mul toQ_neg toQ_le toQ_lt
  toQ_dZero toQ_dOne toQ_dTwo toQ_dHalf toQI_add toQI_sub toQI_mul toQI_neg toQI_iabs
  toQI_roundQI toQI_const invFirst invSecond sqFirst sqSecond toQI_invFirst toQI_invSecond
  toQI_sqFirst toQI_sqSecond sqrtV_mem)

set_option autoImplicit false

/-- Extensionality for `QInterval` (the `Wt0Jet` lemma, re-exported name). -/
theorem QInterval.extN (a b : QInterval) (h1 : a.lo = b.lo) (h2 : a.hi = b.hi) : a = b :=
  Kepler.Text.TaylorSecond.Wt0Jet.QInterval.ext' a b h1 h2

/-! ## Fold bridges (`List.finRange` fold ↔ `Finset.sum`) -/

/-- A left fold of plain additions over `List.finRange n` is the `Finset.sum`. -/
theorem foldl_finRange_eq_sum {n : Nat} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i, f i := by
  rw [Fin.sum_univ_def, List.sum_eq_foldl, List.foldl_map]

/-- The same with an arbitrary starting accumulator. -/
theorem foldl_finRange_eq_sum_add {n : Nat} {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) (c : M) :
    (List.finRange n).foldl (fun acc i => acc + f i) c = c + ∑ i, f i := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map, ih, Fin.sum_univ_succ]
    abel

/-- `QR.toQ` commutes with a left fold of `QR.add`. -/
theorem toQ_foldl_add : ∀ (l : List QR) (c : QR),
    (l.foldl (fun acc x => QR.add acc x) c).toQ = l.foldl (fun acc x => acc + x.toQ) c.toQ
  | [], _ => rfl
  | x :: xs, c => by
    simp only [List.foldl_cons]
    rw [toQ_foldl_add xs (QR.add c x), toQ_add]

/-! ## The `n`-variable second-order jet -/

/-- The strict-HOL second-order jet at `Fin n`: centre value `v`, centre
gradient `g`, whole-box Hessian `e` (lower triangular, as in HOL
`second_bounded`). -/
structure HOL2JetN {n : Nat} (D : Set (Fin n → ℝ)) (c : Fin n → ℝ) (wQ : Fin n → ℚ)
    (f : (Fin n → ℝ) → ℝ) where
  v : QInterval
  g : Fin n → QInterval
  e : (i j : Fin n) → j ≤ i → QInterval
  hc : c ∈ D
  diff2c : ∀ x ∈ D, ContDiffAt ℝ 2 f x
  v_mem : v.mem (f c)
  g_mem : ∀ i, (g i).mem (partial1 i f c)
  e_mem : ∀ x ∈ D, ∀ i j (hij : j ≤ i), (e i j hij).mem (partial2 j i f x)

/-- Symmetric Hessian accessor (`Fin n` counterpart of `HOL2.eL`). -/
def eLN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f) (i j : Fin n) : QInterval :=
  if h : j ≤ i then J.e i j h else J.e j i (le_of_lt (lt_of_not_ge h))

/-- `eLN` is symmetric by construction. -/
theorem eLN_comm {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f) (i j : Fin n) :
    eLN J i j = eLN J j i := by
  unfold eLN
  by_cases h : j ≤ i
  · by_cases h' : i ≤ j
    · have hij : i = j := le_antisymm h' h
      subst hij
      rfl
    · rw [dif_pos h, dif_neg h']
  · have hlt : i < j := lt_of_not_ge h
    rw [dif_neg h, dif_pos (le_of_lt hlt)]

/-- HOL `sum2_wdf`: `Σ_i w_i · |df_i|` (exact rational). -/
def sum2qN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f) : ℚ :=
  ∑ i, wQ i * (J.g i).iabs

/-- HOL `eval_m_taylor_error` as the full double sum `Σ_i Σ_j w_i w_j |e_ij|`. -/
def errqN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f) : ℚ :=
  ∑ i, wQ i * ∑ j, wQ j * (eLN J i j).iabs

/-- HOL `eval_m_taylor_bound`: the box-wide value enclosure. -/
def VBqN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f) : QInterval :=
  ⟨J.v.lo - (sum2qN J + errqN J / 2), J.v.hi + (sum2qN J + errqN J / 2)⟩

/-- The row sum `Σ_k w_k |e_ik|` of the partial bound. -/
def PBsumN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f) (i : Fin n) : ℚ :=
  ∑ k, wQ k * (eLN J i k).iabs

/-- HOL `eval_m_taylor_partial_bound`: the box-wide partial enclosures. -/
def PBqN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f) (i : Fin n) : QInterval :=
  ⟨(J.g i).lo - PBsumN J i, (J.g i).hi + PBsumN J i⟩

/-- The grid-rounded jet (same function, outer channels). -/
def gridJetN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f) : HOL2JetN D c wQ f where
  v := roundOutK J.v
  g := fun i => roundOutK (J.g i)
  e := fun i j h => roundOutK (J.e i j h)
  hc := J.hc
  diff2c := J.diff2c
  v_mem := QInterval.mem_of_outer (outer_roundOutK J.v) J.v_mem
  g_mem := fun i => QInterval.mem_of_outer (outer_roundOutK (J.g i)) (J.g_mem i)
  e_mem := fun x hx i j h =>
    QInterval.mem_of_outer (outer_roundOutK (J.e i j h)) (J.e_mem x hx i j h)

/-! ## The certified relation and its channel bridges -/

/-- The relation the checker certifies: the true jet's channels are exactly
the stored grid values (canonical accessor, no dependent argument). -/
structure JetEqN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f) (X : Jet n) : Prop where
  v : J.v = X.v.toQI
  g : ∀ i, J.g i = (X.g i).toQI
  e : ∀ i j, eLN J i j = (X.eL i j).toQI

theorem JetEqN.eLN_eq {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    (h : JetEqN J X) (i j : Fin n) :
    eLN J i j = (X.eL i j).toQI := h.e i j

/-- Pointwise form of `JetEqN` for a literal `Jet n` (used by the emitter). -/
theorem JetEqN.of_eq {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    (hv : J.v = X.v.toQI) (hg : ∀ i, J.g i = (X.g i).toQI)
    (he : ∀ i j, eLN J i j = (X.eL i j).toQI) : JetEqN J X := ⟨hv, hg, he⟩

/-- `sum2qN` is the `dSum2` data fold, in `ℚ`. -/
theorem sum2q_eqN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    {w : Fin n → QR} (ha : JetEqN J X) (hW : ∀ i, (w i).toQ = wQ i) :
    sum2qN J = (dSum2 w X).toQ := by
  rw [sum2qN, dSum2, ← List.foldl_map, toQ_foldl_add, toQ_dZero, List.foldl_map,
    foldl_finRange_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toQ_mul, toQI_iabs, hW i, ← ha.g i]

/-- `errqN` is the `dErr` data fold, in `ℚ`. -/
theorem errq_eqN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    {w : Fin n → QR} (ha : JetEqN J X) (hW : ∀ i, (w i).toQ = wQ i) :
    errqN J = (dErr w X).toQ := by
  have hrow : ∀ i : Fin n,
      ((List.finRange n).foldl
        (fun racc j => QR.add racc (QR.mul (w j) ((X.eL i j).iabs))) dZero).toQ
        = ∑ j, wQ j * (eLN J i j).iabs := by
    intro i
    rw [← List.foldl_map, toQ_foldl_add, toQ_dZero, List.foldl_map,
      foldl_finRange_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toQ_mul, toQI_iabs, hW j, ← ha.e i j]
  have hd : (dErr w X).toQ
      = ∑ i, (w i).toQ * ∑ j, wQ j * (eLN J i j).iabs := by
    rw [dErr, ← List.foldl_map, toQ_foldl_add, toQ_dZero, List.foldl_map,
      foldl_finRange_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toQ_mul, hrow i]
  rw [errqN, hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hW i]

/-- The inflation is the semantic `sum2qN + errqN / 2`. -/
theorem infl_eqN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    {w : Fin n → QR} (ha : JetEqN J X) (hW : ∀ i, (w i).toQ = wQ i) :
    sum2qN J + errqN J / 2 = (dInfl w X).toQ := by
  rw [dInfl, toQ_add, toQ_mul, toQ_dHalf, sum2q_eqN ha hW, errq_eqN ha hW]
  ring

/-- `VBqN` is the `dVB` data. -/
theorem VBq_eqN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    {w : Fin n → QR} (ha : JetEqN J X) (hW : ∀ i, (w i).toQ = wQ i) :
    VBqN J = (dVB w X).toQI := by
  have hv : J.v.lo = (X.v).lo.toQ := by rw [ha.v]; rfl
  have hvh : J.v.hi = (X.v).hi.toQ := by rw [ha.v]; rfl
  apply QInterval.extN
  · simp only [VBqN, dVB, QI.toQI, QInterval.lo, QInterval.hi, toQ_sub, toQ_add]
    rw [infl_eqN ha hW, ← hv]
  · simp only [VBqN, dVB, QI.toQI, QInterval.lo, QInterval.hi, toQ_sub, toQ_add]
    rw [infl_eqN ha hW, ← hvh]

/-- `PBqN` is the `dPB` data. -/
theorem PBq_eqN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    {w : Fin n → QR} (ha : JetEqN J X) (hW : ∀ i, (w i).toQ = wQ i) (i : Fin n) :
    PBqN J i = (dPB w X i).toQI := by
  have hgl : (J.g i).lo = (X.g i).lo.toQ := by rw [ha.g i]; rfl
  have hgh : (J.g i).hi = (X.g i).hi.toQ := by rw [ha.g i]; rfl
  have hpb : PBsumN J i
      = ((List.finRange n).foldl
          (fun acc k => QR.add acc (QR.mul (w k) ((X.eL i k).iabs))) dZero).toQ := by
    rw [PBsumN, ← List.foldl_map, toQ_foldl_add, toQ_dZero, List.foldl_map,
      foldl_finRange_eq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [toQ_mul, toQI_iabs, hW k, ← ha.e i k]
  apply QInterval.extN
  · simp only [PBqN, dPB, QI.toQI, QInterval.lo, QInterval.hi, toQ_sub, toQ_add]
    rw [hpb, ← hgl]
  · simp only [PBqN, dPB, QI.toQI, QInterval.lo, QInterval.hi, toQ_sub, toQ_add]
    rw [hpb, ← hgh]

/-! ## Taylor soundness of the two box bounds -/

/-- HOL's box value bound (`eval_m_taylor_bound`) is sound: every box point's
value lies in `VBqN J`.  The generic second-order Taylor pair applied to the
jet's own channels. -/
theorem mem_VBqN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {x : Fin n → ℝ} (hx : x ∈ D) :
    (VBqN J).mem (f x) := by
  have hg : ∀ i, |partial1 i f c| ≤ ((J.g i).iabs : ℝ) :=
    fun i => QInterval.abs_le_iabs (J.g_mem i)
  have he : ∀ y ∈ D, ∀ i j, |partial2 j i f y| ≤ ((eLN J i j).iabs : ℝ) := by
    intro y hy i j
    by_cases h : j ≤ i
    · simp only [eLN, dif_pos h]
      exact QInterval.abs_le_iabs (J.e_mem y hy i j h)
    · simp only [eLN, dif_neg h]
      rw [partial2_comm (J.diff2c y hy) j i]
      exact QInterval.abs_le_iabs (J.e_mem y hy j i (le_of_lt (lt_of_not_ge h)))
  have hup := taylorN_upper (f := f) (D := D) (c := c) (w := fun i => (wQ i : ℝ))
      (fc := (J.v.hi : ℝ)) (g := fun i => ((J.g i).iabs : ℝ))
      (e := fun i j => ((eLN J i j).iabs : ℝ))
      J.hc hconv J.diff2c hw J.v_mem.2 hg he x hx
  have hdn := taylorN_lower (f := f) (D := D) (c := c) (w := fun i => (wQ i : ℝ))
      (fc := (J.v.lo : ℝ)) (g := fun i => ((J.g i).iabs : ℝ))
      (e := fun i j => ((eLN J i j).iabs : ℝ))
      J.hc hconv J.diff2c hw J.v_mem.1 hg he x hx
  have hcast : ((sum2qN J + errqN J / 2 : ℚ) : ℝ)
      = (∑ i, (wQ i : ℝ) * ((J.g i).iabs : ℝ)
        + (1 / 2 : ℝ) * ∑ i, ∑ j, (wQ i : ℝ) * (wQ j : ℝ) * ((eLN J i j).iabs : ℝ)) := by
    have h1 : ((sum2qN J : ℚ) : ℝ) = ∑ i, (wQ i : ℝ) * ((J.g i).iabs : ℝ) := by
      simp only [sum2qN]
      push_cast
      rfl
    have h2 : ((errqN J : ℚ) : ℝ)
        = ∑ i, ∑ j, (wQ i : ℝ) * (wQ j : ℝ) * ((eLN J i j).iabs : ℝ) := by
      simp only [errqN]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    calc ((sum2qN J + errqN J / 2 : ℚ) : ℝ)
        = ((sum2qN J : ℚ) : ℝ) + ((errqN J : ℚ) : ℝ) / 2 := by push_cast; ring
      _ = _ := by rw [h1, h2]; ring
  refine ⟨?_, ?_⟩
  · have hlo : ((VBqN J).lo : ℝ)
        = (J.v.lo : ℝ) - ((sum2qN J + errqN J / 2 : ℚ) : ℝ) := by
      simp only [VBqN, QInterval.lo]
      push_cast
      ring
    rw [hlo, hcast]
    exact hdn
  · have hhi : ((VBqN J).hi : ℝ)
        = (J.v.hi : ℝ) + ((sum2qN J + errqN J / 2 : ℚ) : ℝ) := by
      simp only [VBqN, QInterval.hi]
      push_cast
      ring
    rw [hhi, hcast, ← add_assoc]
    exact hup

/-- HOL's box partial bound (`eval_m_taylor_partial_bound`) is sound. -/
theorem mem_PBQN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {x : Fin n → ℝ} (hx : x ∈ D) (i : Fin n) :
    (PBqN J i).mem (partial1 i f x) := by
  have h1 : ∀ y ∈ D, ContDiffAt ℝ 1 (fun z => partial1 i f z) y :=
    fun y hy => contDiffAt_partial1 (J.diff2c y hy) i
  have heg : ∀ y ∈ D, ∀ k, |partial1 k (fun z => partial1 i f z) y|
      ≤ ((eLN J i k).iabs : ℝ) := by
    intro y hy k
    have h2 : partial1 k (fun z => partial1 i f z) y = partial2 k i f y := rfl
    rw [h2]
    by_cases h : k ≤ i
    · simp only [eLN, dif_pos h]
      exact QInterval.abs_le_iabs (J.e_mem y hy i k h)
    · simp only [eLN, dif_neg h]
      rw [partial2_comm (J.diff2c y hy) k i]
      exact QInterval.abs_le_iabs (J.e_mem y hy k i (le_of_lt (lt_of_not_ge h)))
  have hdn := taylor2N_lower (f := fun y => partial1 i f y) (D := D)
      (c := c) (w := fun i => (wQ i : ℝ)) (fc := ((J.g i).lo : ℚ))
      (g := fun k => ((eLN J i k).iabs : ℝ)) J.hc hconv h1 hw (J.g_mem i).1 heg x hx
  have hup := taylor2N_upper (f := fun y => partial1 i f y) (D := D)
      (c := c) (w := fun i => (wQ i : ℝ)) (fc := ((J.g i).hi : ℚ))
      (g := fun k => ((eLN J i k).iabs : ℝ)) J.hc hconv h1 hw (J.g_mem i).2 heg x hx
  have hlo : (((J.g i).lo : ℚ) : ℝ) - ∑ k, (wQ k : ℝ) * ((eLN J i k).iabs : ℝ)
      = ((PBqN J i).lo : ℝ) := by
    simp only [PBqN, PBsumN, QInterval.lo]
    push_cast
    ring
  have hhi : (((J.g i).hi : ℚ) : ℝ) + ∑ k, (wQ k : ℝ) * ((eLN J i k).iabs : ℝ)
      = ((PBqN J i).hi : ℝ) := by
    simp only [PBqN, PBsumN, QInterval.hi]
    push_cast
    ring
  exact ⟨by linarith, by linarith⟩

/-! ## Base jets -/

/-- Rational constant jet. -/
def hRatN {n : Nat} (q : ℚ) (D : Set (Fin n → ℝ)) (c : Fin n → ℝ) (wQ : Fin n → ℚ)
    (hc : c ∈ D) : HOL2JetN D c wQ (fun _ : Fin n → ℝ => ((q : ℚ) : ℝ)) where
  v := QInterval.const q
  g := fun _ => QInterval.const 0
  e := fun _ _ _ => QInterval.const 0
  hc := hc
  diff2c := fun _ _ => contDiffAt_const
  v_mem := QInterval.mem_const
  g_mem := by
    intro i
    have h : partial1 i (fun _ : Fin n → ℝ => ((q : ℚ) : ℝ)) c = 0 := by
      simp [partial1]
    rw [h]
    simpa using (QInterval.mem_const (q := (0 : ℚ)))
  e_mem := by
    intro x hx i j hij
    have h : partial2 j i (fun _ : Fin n → ℝ => ((q : ℚ) : ℝ)) x = 0 := by
      simp [partial2, partial1]
    rw [h]
    simpa using (QInterval.mem_const (q := (0 : ℚ)))

/-- Constant jet with a rational enclosure. -/
def hCstN {n : Nat} (a : ℝ) (V : QInterval) (hmem : V.mem a)
    (D : Set (Fin n → ℝ)) (c : Fin n → ℝ) (wQ : Fin n → ℚ) (hc : c ∈ D) :
    HOL2JetN D c wQ (fun _ : Fin n → ℝ => a) where
  v := V
  g := fun _ => QInterval.const 0
  e := fun _ _ _ => QInterval.const 0
  hc := hc
  diff2c := fun _ _ => contDiffAt_const
  v_mem := hmem
  g_mem := by
    intro i
    have h : partial1 i (fun _ : Fin n → ℝ => a) c = 0 := by simp [partial1]
    rw [h]
    simpa using (QInterval.mem_const (q := (0 : ℚ)))
  e_mem := by
    intro x hx i j hij
    have h : partial2 j i (fun _ : Fin n → ℝ => a) x = 0 := by simp [partial2, partial1]
    rw [h]
    simpa using (QInterval.mem_const (q := (0 : ℚ)))

/-- Coordinate jet: centre value is the centre point, gradient is the unit
vector, Hessian zero. -/
def hCoordN {n : Nat} (i : Fin n) (cQ : Fin n → ℚ) (D : Set (Fin n → ℝ))
    (c : Fin n → ℝ) (hcdef : c = fun k => ((cQ k : ℚ) : ℝ)) (hc : c ∈ D)
    (wQ : Fin n → ℚ) :
    HOL2JetN D c wQ fun x => x i where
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
    rw [partial1_coordN i j c]
    by_cases hj : j = i
    · simp only [if_pos hj]
      simpa using (QInterval.mem_const (q := (1 : ℚ)))
    · simp only [if_neg hj]
      simpa using (QInterval.mem_const (q := (0 : ℚ)))
  e_mem := by
    intro x hx j k hjk
    rw [partial2_coordN i k j x]
    simpa using (QInterval.mem_const (q := (0 : ℚ)))

/-- Addition. -/
def hAddN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f g : (Fin n → ℝ) → ℝ} (Ja : HOL2JetN D c wQ f) (Jb : HOL2JetN D c wQ g) :
    HOL2JetN D c wQ (fun x => f x + g x) where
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
def hSubN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f g : (Fin n → ℝ) → ℝ} (Ja : HOL2JetN D c wQ f) (Jb : HOL2JetN D c wQ g) :
    HOL2JetN D c wQ (fun x => f x - g x) where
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
def hMulN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f g : (Fin n → ℝ) → ℝ} (Ja : HOL2JetN D c wQ f) (Jb : HOL2JetN D c wQ g)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ)) :
    HOL2JetN D c wQ (fun x => f x * g x) where
  v := Ja.v.mul Jb.v
  g := fun i => ((Ja.v).mul (Jb.g i)).add ((Jb.v).mul (Ja.g i))
  e := fun i j hij =>
    (((VBqN Ja).mul (Jb.e i j hij)).add
      ((PBqN Jb i).mul (PBqN Ja j))).add
      (((VBqN Jb).mul (Ja.e i j hij)).add
        ((PBqN Ja i).mul (PBqN Jb j)))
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
    have hfa : (f x) ∈ Set.Icc ((VBqN Ja).lo : ℝ) ((VBqN Ja).hi : ℝ) :=
      mem_VBqN Ja hconv hw hx
    have hfb : (g x) ∈ Set.Icc ((VBqN Jb).lo : ℝ) ((VBqN Jb).hi : ℝ) :=
      mem_VBqN Jb hconv hw hx
    have hpa : partial1 i f x ∈ Set.Icc ((PBqN Ja i).lo : ℝ) ((PBqN Ja i).hi : ℝ) :=
      mem_PBQN Ja hconv hw hx i
    have hpb : partial1 i g x ∈ Set.Icc ((PBqN Jb i).lo : ℝ) ((PBqN Jb i).hi : ℝ) :=
      mem_PBQN Jb hconv hw hx i
    have hpaj : partial1 j f x ∈ Set.Icc ((PBqN Ja j).lo : ℝ) ((PBqN Ja j).hi : ℝ) :=
      mem_PBQN Ja hconv hw hx j
    have hpbj : partial1 j g x ∈ Set.Icc ((PBqN Jb j).lo : ℝ) ((PBqN Jb j).hi : ℝ) :=
      mem_PBQN Jb hconv hw hx j
    have hea := Ja.e_mem x hx i j hij
    have heb := Jb.e_mem x hx i j hij
    exact QInterval.mem_add
      (QInterval.mem_add (QInterval.mem_mul hfa heb) (QInterval.mem_mul hpb hpaj))
      (QInterval.mem_add (QInterval.mem_mul hfb hea) (QInterval.mem_mul hpa hpbj))

/-- Generic unary composition (HOL's `u ∘ f` second-order rule). -/
def hCompN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    (u : ℝ → ℝ) {f : (Fin n → ℝ) → ℝ} (Ja : HOL2JetN D c wQ f)
    (U : UnaryBox u (Ja.v)) (UB : UnaryBox u (VBqN Ja))
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ)) :
    HOL2JetN D c wQ (u ∘ f) where
  v := U.value
  g := fun i => U.first.mul (Ja.g i)
  e := fun i j hij =>
    (((UB.second).mul (PBqN Ja j)).mul (PBqN Ja i)).add
      (UB.first.mul (Ja.e i j hij))
  hc := Ja.hc
  diff2c := fun x hx =>
    (UB.smooth (f x) (mem_VBqN Ja hconv hw hx)).comp x (Ja.diff2c x hx)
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
    have hfx : f x ∈ Set.Icc ((VBqN Ja).lo : ℝ) ((VBqN Ja).hi : ℝ) :=
      mem_VBqN Ja hconv hw hx
    have hux : ContDiffAt ℝ 2 u (f x) := UB.smooth (f x) hfx
    rw [partial2_comp hux (Ja.diff2c x hx),
      UB.first_eq (f x) hfx, UB.second_eq (f x) hfx]
    have hpi : partial1 i f x ∈ Set.Icc ((PBqN Ja i).lo : ℝ) ((PBqN Ja i).hi : ℝ) :=
      mem_PBQN Ja hconv hw hx i
    have hpj : partial1 j f x ∈ Set.Icc ((PBqN Ja j).lo : ℝ) ((PBqN Ja j).hi : ℝ) :=
      mem_PBQN Ja hconv hw hx j
    have hea := Ja.e_mem x hx i j hij
    exact QInterval.mem_add
      (QInterval.mem_mul (QInterval.mem_mul (UB.second_mem (f x) hfx) hpj) hpi)
      (QInterval.mem_mul (UB.first_mem (f x) hfx) hea)

/-! ## The pass terminal -/

/-- The pass slack: `f(c).lo − (Σ w_i |df_i| + err/2)`. -/
def slackN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f) : ℝ :=
  (J.v.lo : ℝ) - ((sum2qN J + errqN J / 2 : ℚ) : ℝ)

/-- **Pass terminal**: if the slack is positive, `f` is positive on the whole
box (the shape of HOL's `check_cell` pass). -/
theorem pos_of_slackN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (hslack : 0 < slackN J) :
    ∀ x ∈ D, 0 < f x := by
  have hg : ∀ i, |partial1 i f c| ≤ ((J.g i).iabs : ℝ) :=
    fun i => QInterval.abs_le_iabs (J.g_mem i)
  have he : ∀ y ∈ D, ∀ i j, |partial2 j i f y| ≤ ((eLN J i j).iabs : ℝ) := by
    intro y hy i j
    by_cases h : j ≤ i
    · simp only [eLN, dif_pos h]
      exact QInterval.abs_le_iabs (J.e_mem y hy i j h)
    · simp only [eLN, dif_neg h]
      rw [partial2_comm (J.diff2c y hy) j i]
      exact QInterval.abs_le_iabs (J.e_mem y hy j i (le_of_lt (lt_of_not_ge h)))
  intro x hx
  have h := taylorN_lower (f := f) (D := D) (c := c) (w := fun i => (wQ i : ℝ))
      (fc := (J.v.lo : ℝ)) (g := fun i => ((J.g i).iabs : ℝ))
      (e := fun i j => ((eLN J i j).iabs : ℝ))
      J.hc hconv J.diff2c hw J.v_mem.1 hg he x hx
  have hcast : ((sum2qN J + errqN J / 2 : ℚ) : ℝ)
      = (∑ i, (wQ i : ℝ) * ((J.g i).iabs : ℝ)
        + (1 / 2 : ℝ) * ∑ i, ∑ j, (wQ i : ℝ) * (wQ j : ℝ) * ((eLN J i j).iabs : ℝ)) := by
    have h1 : ((sum2qN J : ℚ) : ℝ) = ∑ i, (wQ i : ℝ) * ((J.g i).iabs : ℝ) := by
      simp only [sum2qN]
      push_cast
      rfl
    have h2 : ((errqN J : ℚ) : ℝ)
        = ∑ i, ∑ j, (wQ i : ℝ) * (wQ j : ℝ) * ((eLN J i j).iabs : ℝ) := by
      simp only [errqN]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    calc ((sum2qN J + errqN J / 2 : ℚ) : ℝ)
        = ((sum2qN J : ℚ) : ℝ) + ((errqN J : ℚ) : ℝ) / 2 := by push_cast; ring
      _ = _ := by rw [h1, h2]; ring
  have hs : slackN J = (J.v.lo : ℝ) - ((sum2qN J + errqN J / 2 : ℚ) : ℝ) := rfl
  linarith

/-- **Slack from data**: a passing `dSlackOk` on the `Jet n` data implies a
positive semantic slack (the `Fin n` form of `Wt0Jet.slack_of_check`). -/
theorem slack_of_checkN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    {w : Fin n → QR} (ha : JetEqN J X) (hW : ∀ i, (w i).toQ = wQ i)
    (hck : dSlackOk w X = true) :
    0 < slackN J := by
  have hlt : (dInfl w X).toQ < X.v.lo.toQ := (toQ_lt _ _).mp hck
  have hinfl := infl_eqN ha hW
  have hv : J.v.lo = X.v.lo.toQ := by rw [ha.v]; rfl
  have hq : (0 : ℚ) < J.v.lo - (sum2qN J + errqN J / 2) := by
    rw [hv, hinfl]
    linarith
  show (0 : ℝ) < (J.v.lo : ℝ) - ((sum2qN J + errqN J / 2 : ℚ) : ℝ)
  exact_mod_cast hq

#print axioms sum2q_eqN
#print axioms errq_eqN
#print axioms infl_eqN
#print axioms VBq_eqN
#print axioms PBq_eqN
#print axioms mem_VBqN
#print axioms mem_PBQN
#print axioms hMulN
#print axioms hCompN
#print axioms pos_of_slackN
#print axioms slack_of_checkN

end NLI6
end Kepler.Text.TaylorSecond
