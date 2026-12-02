/-
Kepler.Text.TaylorCert.S1Sem — lane `taylor-cert-s1-checker-w1` (2026-12-02).

**Local soundness of the kit's S1 rules on `S1Encl` data.**

Each lemma takes the S1 envelopes of the children (point `v`/`g`, whole-box
`e`) and produces the S1 envelope of the composed function for the kit's data
rule (`dRat`, `dCst`, `dCoordK`, `dAdd`, `dSub`, `dMul`, `dInv`, `dSqrt`,
`dAtan`).  The only semantic inputs beyond interval arithmetic are the kit's
**generic** Taylor bounds `mem_VBqN` / `mem_PBQN` (used for the box-wide
`dVB`/`dPB` channels of `dMul`) and Mathlib's `partial1_*` / `partial2_*`
lemmas; no kit step lemma (`stepMulN`, …) and no leaf-specific theorem is
used.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.S1Trace

namespace Kepler.Text.TaylorCert
namespace S1Trace

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI dZero dOne dTwo dZeroI roundQI toQI_roundQI outer_roundOutK
   toQ_le toQ_lt toQ_dZero toQI_add toQI_sub toQI_mul toQI_neg toQI_inv
   toQI_const toQI_invFirst toQI_invSecond toQI_sqFirst toQI_sqSecond
   invFirst invSecond sqFirst sqSecond dInvOK dSqrtOK dPos dNeg
   dInvOK_sound dSqrtOK_sound sqrtV_mem)

set_option autoImplicit false

/-! ## Small helpers -/

theorem mem_roundQI {I : QI} {a : ℝ} (h : I.toQI.mem a) : (roundQI I).toQI.mem a := by
  rw [toQI_roundQI]
  exact QInterval.mem_of_outer (outer_roundOutK I.toQI) h

theorem mem_zeroI : dZeroI.toQI.mem (0 : ℝ) := by
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_const_zero]
  simpa using (QInterval.mem_const (q := (0 : ℚ)))

theorem mem_oneI : (QI.const dOne).toQI.mem (1 : ℝ) := by
  rw [toQI_const, Kepler.Text.TaylorSecond.Wt0Jet.toQ_dOne]
  simpa using (QInterval.mem_const (q := (1 : ℚ)))

/-! ## Tag `0`: rational constant -/

theorem s1encl_const {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ} {wQ : Fin n → ℚ}
    (p0 : QR) :
    S1Encl D cR wQ (fun _ => (p0.toQ : ℝ)) (dRat (n := n) p0) where
  diff2 := fun _ _ => contDiffAt_const
  v_mem := mem_roundQI (I := QI.const p0) (by rw [toQI_const]; exact QInterval.mem_const)
  g_mem := by
    intro i
    have h0 : partial1 i (fun _ : Fin n → ℝ => ((p0.toQ : ℚ) : ℝ)) cR = 0 := by simp [partial1]
    rw [h0]
    exact mem_roundQI (I := dZeroI) mem_zeroI
  e_mem := by
    intro x _ i j _
    have h0 : partial2 j i (fun _ : Fin n → ℝ => ((p0.toQ : ℚ) : ℝ)) x = 0 := by
      simp [partial2, partial1]
    rw [h0]
    exact mem_roundQI (I := dZeroI) mem_zeroI

/-! ## Tag `7`: the `π` literal -/

theorem s1encl_pi {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ} {wQ : Fin n → ℚ} :
    S1Encl D cR wQ (fun _ => Real.pi)
      (dCst (n := n) (Kepler.Text.TaylorCert.JetTrace.jpiV : QI)) where
  diff2 := fun _ _ => contDiffAt_const
  v_mem := mem_roundQI (I := Kepler.Text.TaylorCert.JetTrace.jpiV)
    (Kepler.Text.TaylorCert.JetTrace.jpiV_mem)
  g_mem := by
    intro i
    have h0 : partial1 i (fun _ : Fin n → ℝ => Real.pi) cR = 0 := by simp [partial1]
    rw [h0]
    exact mem_roundQI (I := dZeroI) mem_zeroI
  e_mem := by
    intro x _ i j _
    have h0 : partial2 j i (fun _ : Fin n → ℝ => Real.pi) x = 0 := by simp [partial2, partial1]
    rw [h0]
    exact mem_roundQI (I := dZeroI) mem_zeroI

/-! ## Tag `1`: coordinate -/

theorem s1encl_coord {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ} {wQ : Fin n → ℚ}
    {i : Fin n} {cq : Fin n → QR} {gi : Fin n → QI}
    (hcdef : cR = fun k => ((cq k).toQ : ℝ))
    (hgi : ∀ m, (gi m).toQI.mem (if m = i then (1 : ℝ) else 0)) :
    S1Encl D cR wQ (fun x => x i) (dCoordK (n := n) (cq i) gi) where
  diff2 := fun _ _ => by fun_prop
  v_mem := by
    have h : cR i = ((cq i).toQ : ℝ) := by rw [hcdef]
    rw [h]
    exact mem_roundQI (I := QI.const (cq i)) (by rw [toQI_const]; exact QInterval.mem_const)
  g_mem := by
    intro m
    rw [NLI6.partial1_coordN]
    exact mem_roundQI (I := gi m) (hgi m)
  e_mem := by
    intro x _ p q _
    rw [NLI6.partial2_coordN]
    exact mem_roundQI (I := dZeroI) mem_zeroI

/-! ## Tags `2`/`3`: addition / subtraction -/

theorem s1encl_add {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f g : (Fin n → ℝ) → ℝ} {X Y : Jet n}
    (hX : S1Encl D cR wQ f X)
    (hY : S1Encl D cR wQ g Y) (hc : cR ∈ D) :
    S1Encl D cR wQ (fun x => f x + g x) (dAdd X Y) where
  diff2 := fun x hx => (hX.diff2 x hx).add (hY.diff2 x hx)
  v_mem := by
    show ((roundQI (X.v.add Y.v)).toQI).mem (f cR + g cR)
    rw [toQI_roundQI, toQI_add]
    exact QInterval.mem_of_outer (outer_roundOutK _) (QInterval.mem_add hX.v_mem hY.v_mem)
  g_mem := by
    intro i
    show ((roundQI ((X.g i).add (Y.g i))).toQI).mem
      (partial1 i (fun x => f x + g x) cR)
    have hf1 : ContDiffAt ℝ 1 f cR := (hX.diff2 cR hc).of_le (by norm_num)
    have hg1 : ContDiffAt ℝ 1 g cR := (hY.diff2 cR hc).of_le (by norm_num)
    rw [show partial1 i (fun x => f x + g x) cR = partial1 i f cR + partial1 i g cR from
      partial1_add hf1 hg1 i]
    rw [toQI_roundQI, toQI_add]
    exact QInterval.mem_of_outer (outer_roundOutK _) (QInterval.mem_add (hX.g_mem i) (hY.g_mem i))
  e_mem := by
    intro x hx i j hij
    show ((roundQI ((X.e i j).add (Y.e i j))).toQI).mem
      (partial2 j i (fun x => f x + g x) x)
    rw [show partial2 j i (fun x => f x + g x) x = partial2 j i f x + partial2 j i g x from
      partial2_add (hX.diff2 x hx) (hY.diff2 x hx) j i]
    rw [toQI_roundQI, toQI_add]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_add (hX.e_mem x hx i j hij) (hY.e_mem x hx i j hij))

theorem s1encl_sub {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f g : (Fin n → ℝ) → ℝ} {X Y : Jet n}
    (hX : S1Encl D cR wQ f X)
    (hY : S1Encl D cR wQ g Y) (hc : cR ∈ D) :
    S1Encl D cR wQ (fun x => f x - g x) (dSub X Y) where
  diff2 := fun x hx => (hX.diff2 x hx).sub (hY.diff2 x hx)
  v_mem := by
    show ((roundQI (X.v.sub Y.v)).toQI).mem (f cR - g cR)
    rw [toQI_roundQI, toQI_sub]
    exact QInterval.mem_of_outer (outer_roundOutK _) (QInterval.mem_sub hX.v_mem hY.v_mem)
  g_mem := by
    intro i
    show ((roundQI ((X.g i).sub (Y.g i))).toQI).mem
      (partial1 i (fun x => f x - g x) cR)
    have hf1 : ContDiffAt ℝ 1 f cR := (hX.diff2 cR hc).of_le (by norm_num)
    have hg1 : ContDiffAt ℝ 1 g cR := (hY.diff2 cR hc).of_le (by norm_num)
    rw [show partial1 i (fun x => f x - g x) cR = partial1 i f cR - partial1 i g cR from
      partial1_sub hf1 hg1 i]
    rw [toQI_roundQI, toQI_sub]
    exact QInterval.mem_of_outer (outer_roundOutK _) (QInterval.mem_sub (hX.g_mem i) (hY.g_mem i))
  e_mem := by
    intro x hx i j hij
    show ((roundQI ((X.e i j).sub (Y.e i j))).toQI).mem
      (partial2 j i (fun x => f x - g x) x)
    rw [show partial2 j i (fun x => f x - g x) x = partial2 j i f x - partial2 j i g x from
      partial2_sub (hX.diff2 x hx) (hY.diff2 x hx) j i]
    rw [toQI_roundQI, toQI_sub]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_sub (hX.e_mem x hx i j hij) (hY.e_mem x hx i j hij))


/-! ## Tag `4`: multiplication -/

theorem s1encl_mul {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ}
    {w : Fin n → QR} {wQ : Fin n → ℚ}
    {f g : (Fin n → ℝ) → ℝ} {X Y : Jet n}
    (hX : S1Encl D cR wQ f X)
    (hY : S1Encl D cR wQ g Y) (hc : cR ∈ D)
    (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => cR i + t * (x i - cR i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - cR i| ≤ (wQ i : ℝ)) :
    S1Encl D cR wQ (fun x => f x * g x) (dMul w X Y) where
  diff2 := fun x hx => (hX.diff2 x hx).mul (hY.diff2 x hx)
  v_mem := by
    show ((roundQI (X.v.mul Y.v)).toQI).mem (f cR * g cR)
    rw [toQI_roundQI, toQI_mul]
    exact QInterval.mem_of_outer (outer_roundOutK _) (QInterval.mem_mul hX.v_mem hY.v_mem)
  g_mem := by
    intro i
    show ((roundQI ((X.v.mul (Y.g i)).add (Y.v.mul (X.g i)))).toQI).mem
      (partial1 i (fun x => f x * g x) cR)
    have hf1 : ContDiffAt ℝ 1 f cR := (hX.diff2 cR hc).of_le (by norm_num)
    have hg1 : ContDiffAt ℝ 1 g cR := (hY.diff2 cR hc).of_le (by norm_num)
    rw [show partial1 i (fun x => f x * g x) cR =
        f cR * partial1 i g cR + g cR * partial1 i f cR from partial1_mul hf1 hg1 i]
    rw [toQI_roundQI]
    simp only [toQI_add, toQI_mul]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_add (QInterval.mem_mul hX.v_mem (hY.g_mem i))
        (QInterval.mem_mul hY.v_mem (hX.g_mem i)))
  e_mem := by
    intro x hx i j hij
    show ((roundQI ((((dVB w X).mul (Y.e i j)).add
        (((dPB w Y) i).mul ((dPB w X) j))).add
      (((dVB w Y).mul (X.e i j)).add
        (((dPB w X) i).mul ((dPB w Y) j))))).toQI).mem
      (partial2 j i (fun x => f x * g x) x)
    rw [show partial2 j i (fun x => f x * g x) x =
        (f x * partial2 j i g x + partial1 i g x * partial1 j f x) +
          (g x * partial2 j i f x + partial1 i f x * partial1 j g x) from
      partial2_mul (hX.diff2 x hx) (hY.diff2 x hx) j i]
    rw [toQI_roundQI]
    simp only [toQI_add, toQI_mul]
    refine QInterval.mem_of_outer (outer_roundOutK _) (QInterval.mem_add
      (QInterval.mem_add
        (QInterval.mem_mul (hX.vb_mem hc hW hconv hw hx) (hY.e_mem x hx i j hij))
        (QInterval.mem_mul (hY.pb_mem hc hW hconv hw hx i)
          (hX.pb_mem hc hW hconv hw hx j)))
      (QInterval.mem_add
        (QInterval.mem_mul (hY.vb_mem hc hW hconv hw hx) (hX.e_mem x hx i j hij))
        (QInterval.mem_mul (hX.pb_mem hc hW hconv hw hx i)
          (hY.pb_mem hc hW hconv hw hx j))))

/-! ## Tag `5`: reciprocal -/

theorem s1encl_inv {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ}
    {w : Fin n → QR} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {X : Jet n}
    (hX : S1Encl D cR wQ f X) (hc : cR ∈ D)
    (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => cR i + t * (x i - cR i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - cR i| ≤ (wQ i : ℝ))
    (hI : dInvOK X.v = true) (hB : dInvOK (dVB w X) = true) :
    S1Encl D cR wQ (fun x => (f x)⁻¹) (dInv w X) := by
  let U : UnaryBox (fun t : ℝ => t⁻¹) X.v.toQI :=
    invUnaryBox X.v.toQI (dInvOK_sound hI)
  let UB : UnaryBox (fun t : ℝ => t⁻¹) (dVB w X).toQI :=
    invUnaryBox (dVB w X).toQI (dInvOK_sound hB)
  have hfx : ∀ x ∈ D, ((dVB w X).toQI).mem (f x) :=
    fun x hx => hX.vb_mem hc hW hconv hw hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (UB.smooth (f x) (hfx x hx)).comp x (hX.diff2 x hx)
  · show ((roundQI X.v.inv).toQI).mem (f cR)⁻¹
    rw [toQI_roundQI, toQI_inv]
    exact QInterval.mem_of_outer (outer_roundOutK _) (U.value_mem (f cR) hX.v_mem)
  · intro i
    show ((roundQI ((invFirst X.v).mul (X.g i))).toQI).mem
      (partial1 i (fun x => (f x)⁻¹) cR)
    have hu1 : ContDiffAt ℝ 1 (fun t : ℝ => t⁻¹) (f cR) :=
      (U.smooth (f cR) hX.v_mem).of_le (by norm_num)
    have hf1 : ContDiffAt ℝ 1 f cR := (hX.diff2 cR hc).of_le (by norm_num)
    have hpc : partial1 i (fun x => (f x)⁻¹) cR =
        deriv (fun t : ℝ => t⁻¹) (f cR) * partial1 i f cR :=
      partial1_comp hu1 hf1 i
    rw [hpc, U.first_eq (f cR) hX.v_mem]
    rw [toQI_roundQI]
    simp only [toQI_mul, toQI_invFirst]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_mul (U.first_mem (f cR) hX.v_mem) (hX.g_mem i))
  · intro x hx i j hij
    show ((roundQI ((((invSecond (dVB w X)).mul ((dPB w X) j)).mul ((dPB w X) i)).add
      ((invFirst (dVB w X)).mul (X.e i j)))).toQI).mem
      (partial2 j i (fun x => (f x)⁻¹) x)
    have hfx' := hfx x hx
    have hu2 : ContDiffAt ℝ 2 (fun t : ℝ => t⁻¹) (f x) := UB.smooth (f x) hfx'
    have hpc : partial2 j i (fun x => (f x)⁻¹) x =
        (deriv (deriv (fun t : ℝ => t⁻¹)) (f x) * partial1 j f x) * partial1 i f x +
          deriv (fun t : ℝ => t⁻¹) (f x) * partial2 j i f x :=
      partial2_comp hu2 (hX.diff2 x hx) j i
    rw [hpc, UB.second_eq (f x) hfx', UB.first_eq (f x) hfx']
    rw [toQI_roundQI]
    simp only [toQI_add, toQI_mul, toQI_invFirst, toQI_invSecond]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_add
        (QInterval.mem_mul
          (QInterval.mem_mul (UB.second_mem (f x) hfx')
            (hX.pb_mem hc hW hconv hw hx j))
          (hX.pb_mem hc hW hconv hw hx i))
        (QInterval.mem_mul (UB.first_mem (f x) hfx') (hX.e_mem x hx i j hij)))

/-! ## Tag `6`: square root -/

theorem s1encl_sqrt {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ}
    {w : Fin n → QR} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {X : Jet n} (V1 V2 : QI)
    (hX : S1Encl D cR wQ f X) (hc : cR ∈ D)
    (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => cR i + t * (x i - cR i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - cR i| ≤ (wQ i : ℝ))
    (h1 : dSqrtOK X.v V1 = true) (h2 : dSqrtOK (dVB w X) V2 = true) :
    S1Encl D cR wQ (fun x => Real.sqrt (f x)) (dSqrt w V1 V2 X) := by
  let U : UnaryBox Real.sqrt X.v.toQI :=
    sqrtUnaryBox X.v.toQI V1.toQI (dSqrtOK_sound h1).lo_hi (dSqrtOK_sound h1).Vlo_hi
      (dSqrtOK_sound h1).lo_pos (dSqrtOK_sound h1).Vlo_pos
      (fun t ht => sqrtV_mem (I := X.v.toQI) (V := V1.toQI) (dSqrtOK_sound h1).lo_pos
        (le_of_lt (dSqrtOK_sound h1).Vlo_pos) (dSqrtOK_sound h1).Vhi_nn
        (dSqrtOK_sound h1).sq_lo (dSqrtOK_sound h1).hi_sq t ht)
  let UB : UnaryBox Real.sqrt (dVB w X).toQI :=
    sqrtUnaryBox (dVB w X).toQI V2.toQI (dSqrtOK_sound h2).lo_hi (dSqrtOK_sound h2).Vlo_hi
      (dSqrtOK_sound h2).lo_pos (dSqrtOK_sound h2).Vlo_pos
      (fun t ht => sqrtV_mem (I := (dVB w X).toQI) (V := V2.toQI) (dSqrtOK_sound h2).lo_pos
        (le_of_lt (dSqrtOK_sound h2).Vlo_pos) (dSqrtOK_sound h2).Vhi_nn
        (dSqrtOK_sound h2).sq_lo (dSqrtOK_sound h2).hi_sq t ht)
  have hfx : ∀ x ∈ D, ((dVB w X).toQI).mem (f x) :=
    fun x hx => hX.vb_mem hc hW hconv hw hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (UB.smooth (f x) (hfx x hx)).comp x (hX.diff2 x hx)
  · show ((roundQI V1).toQI).mem (Real.sqrt (f cR))
    rw [toQI_roundQI]
    exact QInterval.mem_of_outer (outer_roundOutK _) (U.value_mem (f cR) hX.v_mem)
  · intro i
    show ((roundQI ((sqFirst V1).mul (X.g i))).toQI).mem
      (partial1 i (fun x => Real.sqrt (f x)) cR)
    have hu1 : ContDiffAt ℝ 1 Real.sqrt (f cR) :=
      (U.smooth (f cR) hX.v_mem).of_le (by norm_num)
    have hf1 : ContDiffAt ℝ 1 f cR := (hX.diff2 cR hc).of_le (by norm_num)
    have hpc : partial1 i (fun x => Real.sqrt (f x)) cR =
        deriv Real.sqrt (f cR) * partial1 i f cR :=
      partial1_comp hu1 hf1 i
    rw [hpc, U.first_eq (f cR) hX.v_mem]
    rw [toQI_roundQI]
    simp only [toQI_mul, toQI_sqFirst]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_mul (U.first_mem (f cR) hX.v_mem) (hX.g_mem i))
  · intro x hx i j hij
    show ((roundQI ((((sqSecond V2 (dVB w X)).mul ((dPB w X) j)).mul ((dPB w X) i)).add
      ((sqFirst V2).mul (X.e i j)))).toQI).mem
      (partial2 j i (fun x => Real.sqrt (f x)) x)
    have hfx' := hfx x hx
    have hu2 : ContDiffAt ℝ 2 Real.sqrt (f x) := UB.smooth (f x) hfx'
    have hpc : partial2 j i (fun x => Real.sqrt (f x)) x =
        (deriv (deriv Real.sqrt) (f x) * partial1 j f x) * partial1 i f x +
          deriv Real.sqrt (f x) * partial2 j i f x :=
      partial2_comp hu2 (hX.diff2 x hx) j i
    rw [hpc, UB.second_eq (f x) hfx', UB.first_eq (f x) hfx']
    rw [toQI_roundQI]
    simp only [toQI_add, toQI_mul, toQI_sqFirst, toQI_sqSecond]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_add
        (QInterval.mem_mul
          (QInterval.mem_mul (UB.second_mem (f x) hfx')
            (hX.pb_mem hc hW hconv hw hx j))
          (hX.pb_mem hc hW hconv hw hx i))
        (QInterval.mem_mul (UB.first_mem (f x) hfx') (hX.e_mem x hx i j hij)))

/-! ## Tag `10`: arctangent -/

theorem s1encl_atan {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ}
    {w : Fin n → QR} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {X : Jet n}
    (hX : S1Encl D cR wQ f X) (hc : cR ∈ D)
    (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => cR i + t * (x i - cR i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - cR i| ≤ (wQ i : ℝ))
    (hOK : dAtanOK w X = true) :
    S1Encl D cR wQ (fun x => Real.arctan (f x)) (dAtan w X) := by
  let U : UnaryBox Real.arctan X.v.toQI :=
    atanBoxOfC (hX.jetEqN hc) (dAtanOK_v hOK)
  let UB := atanBoxOfB (V := dVB w X) (VBq_eqN (hX.jetEqN hc) (hW)) (dAtanOK_f hOK)
  have hfx : ∀ x ∈ D, ((dVB w X).toQI).mem (f x) :=
    fun x hx => hX.vb_mem hc hW hconv hw hx
  have hfxV : ∀ x ∈ D, (VBqN (hX.toJetN hc)).mem (f x) := by
    intro x hx
    rw [VBq_eqN (hX.jetEqN hc) (hW)]
    exact hfx x hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (UB.smooth (f x) (hfxV x hx)).comp x (hX.diff2 x hx)
  · show ((roundQI (atanValue X.v)).toQI).mem (Real.arctan (f cR))
    rw [toQI_roundQI]
    exact QInterval.mem_of_outer (outer_roundOutK _) (U.value_mem (f cR) hX.v_mem)
  · intro i
    show ((roundQI ((atanFirst X.v).mul (X.g i))).toQI).mem
      (partial1 i (fun x => Real.arctan (f x)) cR)
    have hu1 : ContDiffAt ℝ 1 Real.arctan (f cR) :=
      (U.smooth (f cR) hX.v_mem).of_le (by norm_num)
    have hf1 : ContDiffAt ℝ 1 f cR := (hX.diff2 cR hc).of_le (by norm_num)
    have hpc : partial1 i (fun x => Real.arctan (f x)) cR =
        deriv Real.arctan (f cR) * partial1 i f cR :=
      partial1_comp hu1 hf1 i
    rw [hpc, U.first_eq (f cR) hX.v_mem]
    rw [toQI_roundQI]
    simp only [toQI_mul]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_mul (U.first_mem (f cR) hX.v_mem) (hX.g_mem i))
  · intro x hx i j hij
    show ((roundQI ((((atanSecond (dVB w X)).mul ((dPB w X) j)).mul ((dPB w X) i)).add
      ((atanFirst (dVB w X)).mul (X.e i j)))).toQI).mem
      (partial2 j i (fun x => Real.arctan (f x)) x)
    have hfx' := hfxV x hx
    have hu2 : ContDiffAt ℝ 2 Real.arctan (f x) := UB.smooth (f x) hfx'
    have hpc : partial2 j i (fun x => Real.arctan (f x)) x =
        (deriv (deriv Real.arctan) (f x) * partial1 j f x) * partial1 i f x +
          deriv Real.arctan (f x) * partial2 j i f x :=
      partial2_comp hu2 (hX.diff2 x hx) j i
    rw [hpc, UB.second_eq (f x) hfx', UB.first_eq (f x) hfx']
    rw [toQI_roundQI]
    simp only [toQI_add, toQI_mul]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_add
        (QInterval.mem_mul
          (QInterval.mem_mul (UB.second_mem (f x) hfx')
            (hX.pb_mem hc hW hconv hw hx j))
          (hX.pb_mem hc hW hconv hw hx i))
        (QInterval.mem_mul (UB.first_mem (f x) hfx') (hX.e_mem x hx i j hij)))

#print axioms s1encl_const
#print axioms s1encl_pi
#print axioms s1encl_coord
#print axioms s1encl_add
#print axioms s1encl_sub
#print axioms s1encl_mul
#print axioms s1encl_inv
#print axioms s1encl_sqrt
#print axioms s1encl_atan

end S1Trace
end Kepler.Text.TaylorCert
