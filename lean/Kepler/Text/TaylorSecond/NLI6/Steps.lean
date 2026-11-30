/-
Kepler.Text.TaylorSecond.NLI6.Steps — lane `nli-6d-lift-w1` (2026-11-29).

**Step 2: the generic per-op step lemmas** — for every data op of `Jet6`, the
`Jet n` result is the grid value of the semantic `HOL2JetN` result:

  `JetEqN (gridJetN (hOp …)) (dOp …)`.

The 3D originals (`Wt0Jet.stepAdd` … `stepMatanBox`) split into 27 `fin_cases`
blocks because `JetD` stores ten named channels; with the full-matrix `Jet n`
and the proof-free accessor `eL` every channel case is the *same* generic
formula, so each step lemma is one `key` block applied at `(i,j)` and `(j,i)`.

`invBoxOfN` / `sqrtBoxOfN` build the `UnaryBox` certificates from the checker's
own `dInvOK` / `dSqrtOK` tests through `JetEqN`; `stepMatanBoxN` is the tag-8
data↔semantic agreement with the four endpoint brackets as explicit equalities
(exactly the shape `Wt0MatanSound.stepMatanBox` uses for 3D).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.Sem
import Kepler.Text.TaylorSecond.NLI6.AtanN

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI roundQI roundOutK dZeroI dOne dTwo dHalf dZero
  dPos dNeg dInvOK dSqrtOK SqrtSide dP9 dGM dGMD dGMDD dDP toQ_add toQ_sub toQ_mul
  toQ_dZero toQ_dOne toQ_const_zero toQI_add toQI_sub toQI_mul toQI_iabs
  toQI_roundQI toQI_const invFirst invSecond sqFirst sqSecond toQI_invFirst toQI_invSecond
  toQI_sqFirst toQI_sqSecond toQI_inv toQI_dP9 toQI_dGE toQI_dDP toQI_dGM toQI_dGMD toQI_dGMDD
  QF.invFirst QF.invSecond QF.sqFirst QF.sqSecond
  dInvOK_sound dSqrtOK_sound sqrtV_mem)

set_option autoImplicit false

/-! ## Accessor unfoldings -/

theorem eLN_of_le {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {i j : Fin n} (h : j ≤ i) :
    eLN J i j = J.e i j h := dif_pos h

theorem eLN_of_not_le {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {i j : Fin n} (h : ¬ j ≤ i) :
    eLN J i j = J.e j i (le_of_lt (lt_of_not_ge h)) := dif_neg h

theorem Jet.eL_of_le {n : Nat} {X : Jet n} {i j : Fin n} (h : j ≤ i) :
    X.eL i j = X.e i j := dif_pos h

theorem Jet.eL_of_not_le {n : Nat} {X : Jet n} {i j : Fin n} (h : ¬ j ≤ i) :
    X.eL i j = X.e j i := dif_neg h

/-! ## Linear steps -/

/-- Rational constant. -/
theorem stepRatN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    (q : QR) (q' : ℚ) (hq : q.toQ = q') (hc : c ∈ D) :
    JetEqN (gridJetN (hRatN q' D c wQ hc)) (dRat (n := n) q) where
  v := by
    show roundOutK (QInterval.const q') = (roundQI (QI.const q)).toQI
    rw [toQI_roundQI, toQI_const, hq]
  g := fun i => by
    show roundOutK (QInterval.const 0) = (roundQI dZeroI).toQI
    rw [toQI_roundQI, toQ_const_zero]
  e := fun i j => by
    by_cases h : j ≤ i
    · rw [eLN_of_le h, Jet.eL_of_le h]
      show roundOutK (QInterval.const 0) = (roundQI dZeroI).toQI
      rw [toQI_roundQI, toQ_const_zero]
    · rw [eLN_of_not_le h, Jet.eL_of_not_le h]
      show roundOutK (QInterval.const 0) = (roundQI dZeroI).toQI
      rw [toQI_roundQI, toQ_const_zero]

/-- Constant with an interval enclosure. -/
theorem stepCstN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    (a : ℝ) (V : QI) (hmem : V.toQI.mem a) (hc : c ∈ D) :
    JetEqN (gridJetN (hCstN a V.toQI hmem D c wQ hc)) (dCst (n := n) V) where
  v := by
    show roundOutK V.toQI = (roundQI V).toQI
    rw [toQI_roundQI]
  g := fun i => by
    show roundOutK (QInterval.const 0) = (roundQI dZeroI).toQI
    rw [toQI_roundQI, toQ_const_zero]
  e := fun i j => by
    by_cases h : j ≤ i
    · rw [eLN_of_le h, Jet.eL_of_le h]
      show roundOutK (QInterval.const 0) = (roundQI dZeroI).toQI
      rw [toQI_roundQI, toQ_const_zero]
    · rw [eLN_of_not_le h, Jet.eL_of_not_le h]
      show roundOutK (QInterval.const 0) = (roundQI dZeroI).toQI
      rw [toQI_roundQI, toQ_const_zero]

/-- Coordinate projection. -/
theorem stepCoordN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    (i : Fin n) (cQ : Fin n → ℚ) (cq : QR) (hcq : cq.toQ = cQ i)
    (gi : Fin n → QI)
    (hgi : ∀ k, (gi k).toQI = (if k = i then QInterval.const 1 else QInterval.const 0))
    (hcdef : c = fun k => ((cQ k : ℚ) : ℝ)) (hc : c ∈ D) :
    JetEqN (gridJetN (hCoordN i cQ D c hcdef hc wQ)) (dCoordK (n := n) cq gi) where
  v := by
    show roundOutK (QInterval.const (cQ i)) = (roundQI (QI.const cq)).toQI
    rw [toQI_roundQI, toQI_const, ← hcq]
  g := fun k => by
    show roundOutK (if k = i then QInterval.const 1 else QInterval.const 0) = (roundQI (gi k)).toQI
    rw [toQI_roundQI, hgi k]
  e := fun i' j => by
    by_cases h : j ≤ i'
    · rw [eLN_of_le h, Jet.eL_of_le h]
      show roundOutK (QInterval.const 0) = (roundQI dZeroI).toQI
      rw [toQI_roundQI, toQ_const_zero]
    · rw [eLN_of_not_le h, Jet.eL_of_not_le h]
      show roundOutK (QInterval.const 0) = (roundQI dZeroI).toQI
      rw [toQI_roundQI, toQ_const_zero]

/-- Addition. -/
theorem stepAddN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {fa fb : (Fin n → ℝ) → ℝ} {Ja : HOL2JetN D c wQ fa} {Jb : HOL2JetN D c wQ fb}
    {Xa Xb : Jet n} (ha : JetEqN Ja Xa) (hb : JetEqN Jb Xb) :
    JetEqN (gridJetN (hAddN Ja Jb)) (dAdd Xa Xb) where
  v := by
    show roundOutK (QInterval.add Ja.v Jb.v) = (roundQI (QI.add Xa.v Xb.v)).toQI
    rw [toQI_roundQI, toQI_add, ha.v, hb.v]
  g := fun i => by
    show roundOutK (QInterval.add (Ja.g i) (Jb.g i)) = (roundQI (QI.add (Xa.g i) (Xb.g i))).toQI
    rw [toQI_roundQI, toQI_add, ha.g i, hb.g i]
  e := fun i j => by
    have key : ∀ (p q : Fin n) (hpq : q ≤ p),
        (gridJetN (hAddN Ja Jb)).e p q hpq = ((dAdd Xa Xb).e p q).toQI := by
      intro p q hpq
      have hae : Ja.e p q hpq = (Xa.e p q).toQI := by
        rw [← eLN_of_le hpq, ← Jet.eL_of_le hpq]; exact ha.e p q
      have hbe : Jb.e p q hpq = (Xb.e p q).toQI := by
        rw [← eLN_of_le hpq, ← Jet.eL_of_le hpq]; exact hb.e p q
      show roundOutK (QInterval.add (Ja.e p q hpq) (Jb.e p q hpq))
        = (roundQI (QI.add (Xa.e p q) (Xb.e p q))).toQI
      rw [toQI_roundQI, toQI_add, hae, hbe]
    by_cases h : j ≤ i
    · rw [eLN_of_le h, Jet.eL_of_le h]
      exact key i j h
    · rw [eLN_of_not_le h, Jet.eL_of_not_le h]
      exact key j i (le_of_lt (lt_of_not_ge h))

/-- Subtraction. -/
theorem stepSubN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {fa fb : (Fin n → ℝ) → ℝ} {Ja : HOL2JetN D c wQ fa} {Jb : HOL2JetN D c wQ fb}
    {Xa Xb : Jet n} (ha : JetEqN Ja Xa) (hb : JetEqN Jb Xb) :
    JetEqN (gridJetN (hSubN Ja Jb)) (dSub Xa Xb) where
  v := by
    show roundOutK (QInterval.sub Ja.v Jb.v) = (roundQI (QI.sub Xa.v Xb.v)).toQI
    rw [toQI_roundQI, toQI_sub, ha.v, hb.v]
  g := fun i => by
    show roundOutK (QInterval.sub (Ja.g i) (Jb.g i)) = (roundQI (QI.sub (Xa.g i) (Xb.g i))).toQI
    rw [toQI_roundQI, toQI_sub, ha.g i, hb.g i]
  e := fun i j => by
    have key : ∀ (p q : Fin n) (hpq : q ≤ p),
        (gridJetN (hSubN Ja Jb)).e p q hpq = ((dSub Xa Xb).e p q).toQI := by
      intro p q hpq
      have hae : Ja.e p q hpq = (Xa.e p q).toQI := by
        rw [← eLN_of_le hpq, ← Jet.eL_of_le hpq]; exact ha.e p q
      have hbe : Jb.e p q hpq = (Xb.e p q).toQI := by
        rw [← eLN_of_le hpq, ← Jet.eL_of_le hpq]; exact hb.e p q
      show roundOutK (QInterval.sub (Ja.e p q hpq) (Jb.e p q hpq))
        = (roundQI (QI.sub (Xa.e p q) (Xb.e p q))).toQI
      rw [toQI_roundQI, toQI_sub, hae, hbe]
    by_cases h : j ≤ i
    · rw [eLN_of_le h, Jet.eL_of_le h]
      exact key i j h
    · rw [eLN_of_not_le h, Jet.eL_of_not_le h]
      exact key j i (le_of_lt (lt_of_not_ge h))

/-! ## Multiplication -/

/-- Multiplication (`HOL eval_m_taylor_mul`). -/
theorem stepMulN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {fa fb : (Fin n → ℝ) → ℝ} {Ja : HOL2JetN D c wQ fa} {Jb : HOL2JetN D c wQ fb}
    {Xa Xb : Jet n} (ha : JetEqN Ja Xa) (hb : JetEqN Jb Xb)
    {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ)) :
    JetEqN (gridJetN (hMulN Ja Jb hconv hw)) (dMul w Xa Xb) where
  v := by
    show roundOutK (QInterval.mul Ja.v Jb.v) = (roundQI (QI.mul Xa.v Xb.v)).toQI
    rw [toQI_roundQI, toQI_mul, ha.v, hb.v]
  g := fun i => by
    show roundOutK (QInterval.add (QInterval.mul Ja.v (Jb.g i)) (QInterval.mul Jb.v (Ja.g i)))
      = (roundQI (QI.add (QI.mul Xa.v (Xb.g i)) (QI.mul Xb.v (Xa.g i)))).toQI
    rw [toQI_roundQI, toQI_add, toQI_mul, toQI_mul, ha.v, hb.g i, hb.v, ha.g i]
  e := fun i j => by
    have key : ∀ (p q : Fin n) (hpq : q ≤ p),
        (gridJetN (hMulN Ja Jb hconv hw)).e p q hpq = ((dMul w Xa Xb).e p q).toQI := by
      intro p q hpq
      have hae : Ja.e p q hpq = (Xa.e p q).toQI := by
        rw [← eLN_of_le hpq, ← Jet.eL_of_le hpq]; exact ha.e p q
      have hbe : Jb.e p q hpq = (Xb.e p q).toQI := by
        rw [← eLN_of_le hpq, ← Jet.eL_of_le hpq]; exact hb.e p q
      show roundOutK (QInterval.add
          (QInterval.add (QInterval.mul (VBqN Ja) (Jb.e p q hpq))
            (QInterval.mul (PBqN Jb p) (PBqN Ja q)))
          (QInterval.add (QInterval.mul (VBqN Jb) (Ja.e p q hpq))
            (QInterval.mul (PBqN Ja p) (PBqN Jb q))))
        = (roundQI (QI.add
            (QI.add (QI.mul (dVB w Xa) (Xb.e p q)) (QI.mul (dPB w Xb p) (dPB w Xa q)))
            (QI.add (QI.mul (dVB w Xb) (Xa.e p q)) (QI.mul (dPB w Xa p) (dPB w Xb q))))).toQI
      rw [toQI_roundQI]
      simp only [VBq_eqN ha hW, VBq_eqN hb hW, PBq_eqN ha hW, PBq_eqN hb hW,
        hae, hbe, toQI_add, toQI_mul]
    by_cases h : j ≤ i
    · rw [eLN_of_le h, Jet.eL_of_le h]
      exact key i j h
    · rw [eLN_of_not_le h, Jet.eL_of_not_le h]
      exact key j i (le_of_lt (lt_of_not_ge h))

/-! ## Inversion -/

/-- `dInvOK` on the value channel, transported through `JetEqN`. -/
theorem dInvOK_vN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n} (h : JetEqN J X)
    (hd : dInvOK X.v = true) : 0 < J.v.lo ∨ J.v.hi < 0 := by
  rw [h.v]; exact dInvOK_sound hd

/-- `dInvOK` on the inflation channel, transported through `JetEqN`. -/
theorem dInvOK_vBN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n} (h : JetEqN J X)
    {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    (hd : dInvOK (dVB w X) = true) :
    0 < (VBqN J).lo ∨ (VBqN J).hi < 0 := by
  rw [VBq_eqN h hW]; exact dInvOK_sound hd

/-- The unary `inv` certificate, built from the `dInvOK` data. -/
noncomputable def invBoxOfN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    (h : JetEqN J X) (hd : dInvOK X.v = true) :
    UnaryBox (fun t : ℝ => t⁻¹) J.v :=
  invUnaryBox J.v (dInvOK_vN h hd)

/-- The unary `inv` certificate on the inflation channel. -/
noncomputable def invBoxOfBN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    (h : JetEqN J X) {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    (hd : dInvOK (dVB w X) = true) :
    UnaryBox (fun t : ℝ => t⁻¹) (VBqN J) :=
  invUnaryBox (VBqN J) (dInvOK_vBN h hW hd)

/-- Box-parameterised `inv` step. -/
theorem stepInvBoxN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {fa : (Fin n → ℝ) → ℝ} {Ja : HOL2JetN D c wQ fa} {Xa : Jet n} (ha : JetEqN Ja Xa)
    {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (uC : UnaryBox (fun t : ℝ => t⁻¹) Ja.v)
    (uB : UnaryBox (fun t : ℝ => t⁻¹) (VBqN Ja))
    (eqUv : uC.value = Ja.v.inv) (eqUf : uC.first = QF.invFirst Ja.v)
    (eqBf : uB.first = QF.invFirst (VBqN Ja))
    (eqBs : uB.second = QF.invSecond (VBqN Ja)) :
    JetEqN (gridJetN (hCompN (fun t : ℝ => t⁻¹) Ja uC uB hconv hw))
      (dInv w Xa) where
  v := by
    show roundOutK uC.value = (roundQI Xa.v.inv).toQI
    rw [toQI_roundQI, toQI_inv, ← ha.v, eqUv]
  g := fun i => by
    show roundOutK (QInterval.mul uC.first (Ja.g i))
      = (roundQI (QI.mul (invFirst Xa.v) (Xa.g i))).toQI
    rw [toQI_roundQI, toQI_mul, toQI_invFirst, ← ha.v, ← eqUf, ← ha.g i]
  e := fun i j => by
    have key : ∀ (p q : Fin n) (hpq : q ≤ p),
        (gridJetN (hCompN (fun t : ℝ => t⁻¹) Ja uC uB hconv hw)).e p q hpq = ((dInv w Xa).e p q).toQI := by
      intro p q hpq
      have hae : Ja.e p q hpq = (Xa.e p q).toQI := by
        rw [← eLN_of_le hpq, ← Jet.eL_of_le hpq]; exact ha.e p q
      show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (PBqN Ja q)) (PBqN Ja p))
          (QInterval.mul uB.first (Ja.e p q hpq)))
        = (roundQI (QI.add (QI.mul (QI.mul (invSecond (dVB w Xa)) (dPB w Xa q)) (dPB w Xa p))
            (QI.mul (invFirst (dVB w Xa)) (Xa.e p q)))).toQI
      rw [toQI_roundQI]
      congr 1
      simp only [eqBs, eqBf, VBq_eqN ha hW, PBq_eqN ha hW q, PBq_eqN ha hW p, hae,
        ← toQI_add, ← toQI_mul, ← toQI_invFirst, ← toQI_invSecond]
    by_cases h : j ≤ i
    · rw [eLN_of_le h, Jet.eL_of_le h]
      exact key i j h
    · rw [eLN_of_not_le h, Jet.eL_of_not_le h]
      exact key j i (le_of_lt (lt_of_not_ge h))

/-- The concrete `inv` step (boxes built from `dInvOK`). -/
theorem stepInvN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {fa : (Fin n → ℝ) → ℝ} {Ja : HOL2JetN D c wQ fa} {Xa : Jet n} (ha : JetEqN Ja Xa)
    {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (hI : dInvOK Xa.v = true) (hB : dInvOK (dVB w Xa) = true) :
    JetEqN (gridJetN (hCompN (fun t : ℝ => t⁻¹) Ja (invBoxOfN ha hI) (invBoxOfBN ha hW hB)
        hconv hw)) (dInv w Xa) :=
  stepInvBoxN ha hW hconv hw (invBoxOfN ha hI) (invBoxOfBN ha hW hB) rfl rfl rfl rfl

/-! ## Square root -/

/-- The unary `sqrt` certificate, built from the `dSqrtOK` data. -/
noncomputable def sqrtBoxOfN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    (h : JetEqN J X) {V : QI} (hd : dSqrtOK X.v V = true) : UnaryBox Real.sqrt J.v :=
  sqrtUnaryBox J.v V.toQI
    (by rw [h.v]; exact (dSqrtOK_sound hd).lo_hi)
    (dSqrtOK_sound hd).Vlo_hi
    (by rw [h.v]; exact (dSqrtOK_sound hd).lo_pos)
    (dSqrtOK_sound hd).Vlo_pos
    (by
      intro t ht
      have hs := dSqrtOK_sound hd
      have hv : J.v = X.v.toQI := h.v
      refine sqrtV_mem (I := J.v) (V := V.toQI) (by rw [hv]; exact hs.lo_pos)
        (le_of_lt hs.Vlo_pos) hs.Vhi_nn ?_ ?_ t ht
      · rw [hv]; exact hs.sq_lo
      · rw [hv]; exact hs.hi_sq)

/-- The unary `sqrt` certificate on the inflation channel. -/
noncomputable def sqrtBoxOfBN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    (h : JetEqN J X) {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    {V : QI} (hd : dSqrtOK (dVB w X) V = true) :
    UnaryBox Real.sqrt (VBqN J) :=
  sqrtUnaryBox (VBqN J) V.toQI
    (by rw [VBq_eqN h hW]; exact (dSqrtOK_sound hd).lo_hi)
    (dSqrtOK_sound hd).Vlo_hi
    (by rw [VBq_eqN h hW]; exact (dSqrtOK_sound hd).lo_pos)
    (dSqrtOK_sound hd).Vlo_pos
    (by
      intro t ht
      have hs := dSqrtOK_sound hd
      have hv : VBqN J = (dVB w X).toQI := VBq_eqN h hW
      refine sqrtV_mem (I := VBqN J) (V := V.toQI) (by rw [hv]; exact hs.lo_pos)
        (le_of_lt hs.Vlo_pos) hs.Vhi_nn ?_ ?_ t ht
      · rw [hv]; exact hs.sq_lo
      · rw [hv]; exact hs.hi_sq)

/-- Box-parameterised `sqrt` step. -/
theorem stepSqrtBoxN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {fa : (Fin n → ℝ) → ℝ} {Ja : HOL2JetN D c wQ fa} {Xa : Jet n} (ha : JetEqN Ja Xa)
    {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (V1 V2 : QI)
    (uC : UnaryBox Real.sqrt Ja.v)
    (uB : UnaryBox Real.sqrt (VBqN Ja))
    (eqUv : uC.value = V1.toQI) (eqUf : uC.first = QF.sqFirst V1.toQI)
    (eqBf : uB.first = QF.sqFirst V2.toQI)
    (eqBs : uB.second = QF.sqSecond V2.toQI (VBqN Ja)) :
    JetEqN (gridJetN (hCompN Real.sqrt Ja uC uB hconv hw)) (dSqrt w V1 V2 Xa) where
  v := by
    show roundOutK uC.value = (roundQI V1).toQI
    rw [toQI_roundQI, eqUv]
  g := fun i => by
    show roundOutK (QInterval.mul uC.first (Ja.g i))
      = (roundQI (QI.mul (sqFirst V1) (Xa.g i))).toQI
    rw [toQI_roundQI, toQI_mul, toQI_sqFirst, ← eqUf, ← ha.g i]
  e := fun i j => by
    have key : ∀ (p q : Fin n) (hpq : q ≤ p),
        (gridJetN (hCompN Real.sqrt Ja uC uB hconv hw)).e p q hpq = ((dSqrt w V1 V2 Xa).e p q).toQI := by
      intro p q hpq
      have hae : Ja.e p q hpq = (Xa.e p q).toQI := by
        rw [← eLN_of_le hpq, ← Jet.eL_of_le hpq]; exact ha.e p q
      show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (PBqN Ja q)) (PBqN Ja p))
          (QInterval.mul uB.first (Ja.e p q hpq)))
        = (roundQI (QI.add (QI.mul (QI.mul (sqSecond V2 (dVB w Xa)) (dPB w Xa q)) (dPB w Xa p))
            (QI.mul (sqFirst V2) (Xa.e p q)))).toQI
      rw [toQI_roundQI]
      congr 1
      simp only [eqBs, eqBf, VBq_eqN ha hW, PBq_eqN ha hW q, PBq_eqN ha hW p, hae,
        ← toQI_add, ← toQI_mul, ← toQI_sqFirst, ← toQI_sqSecond]
    by_cases h : j ≤ i
    · rw [eLN_of_le h, Jet.eL_of_le h]
      exact key i j h
    · rw [eLN_of_not_le h, Jet.eL_of_not_le h]
      exact key j i (le_of_lt (lt_of_not_ge h))

/-- The concrete `sqrt` step (brackets checked by `dSqrtOK`). -/
theorem stepSqrtN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {fa : (Fin n → ℝ) → ℝ} {Ja : HOL2JetN D c wQ fa} {Xa : Jet n} (ha : JetEqN Ja Xa)
    {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (V1 V2 : QI)
    (hc1 : dSqrtOK Xa.v V1 = true) (hc2 : dSqrtOK (dVB w Xa) V2 = true) :
    JetEqN (gridJetN (hCompN Real.sqrt Ja (sqrtBoxOfN ha hc1) (sqrtBoxOfBN ha hW hc2)
        hconv hw)) (dSqrt w V1 V2 Xa) :=
  stepSqrtBoxN ha hW hconv hw V1 V2 _ _ rfl rfl rfl rfl

/-! ## `matan` (tag 8, arm 1) -/

/-- **`matan` step soundness**: `dMatan` is the grid value of `hCompN matan`
built from the same four endpoint brackets (the `Fin n` form of
`Wt0MatanSound.stepMatanBox`). -/
theorem stepMatanBoxN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {fa : (Fin n → ℝ) → ℝ} {Ja : HOL2JetN D c wQ fa} {Xa : Jet n} (ha : JetEqN Ja Xa)
    {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (uC : UnaryBox matan Ja.v) (uB : UnaryBox matan (VBqN Ja))
    (eqUv : uC.value = gM (dP9 Xa.v.lo).toQI (dP9 Xa.v.hi).toQI)
    (eqUf : uC.first = gMD Ja.v uC.value)
    (eqBv : uB.value = gM (dP9 (dVB w Xa).lo).toQI (dP9 (dVB w Xa).hi).toQI)
    (eqBf : uB.first = gMD (VBqN Ja) uB.value)
    (eqBs : uB.second = gMDD (dDP (dVB w Xa).lo (dP9 (dVB w Xa).lo)).toQI
      (dDP (dVB w Xa).hi (dP9 (dVB w Xa).hi)).toQI) :
    JetEqN (gridJetN (hCompN matan Ja uC uB hconv hw)) (dMatan w Xa) where
  v := by
    show roundOutK uC.value = (roundQI (dGM (dP9 Xa.v.lo) (dP9 Xa.v.hi))).toQI
    rw [eqUv, toQI_roundQI, toQI_dGM]
  g := fun i => by
    show roundOutK (QInterval.mul uC.first (Ja.g i))
      = (roundQI (QI.mul (dGMD Xa.v (dGM (dP9 Xa.v.lo) (dP9 Xa.v.hi))) (Xa.g i))).toQI
    rw [eqUf, eqUv, toQI_roundQI, toQI_mul, toQI_dGMD, toQI_dGM, ← ha.v, ← ha.g i]
  e := fun i j => by
    have key : ∀ (p q : Fin n) (hpq : q ≤ p),
        (gridJetN (hCompN matan Ja uC uB hconv hw)).e p q hpq = ((dMatan w Xa).e p q).toQI := by
      intro p q hpq
      have hae : Ja.e p q hpq = (Xa.e p q).toQI := by
        rw [← eLN_of_le hpq, ← Jet.eL_of_le hpq]; exact ha.e p q
      show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (PBqN Ja q)) (PBqN Ja p))
          (QInterval.mul uB.first (Ja.e p q hpq)))
        = (roundQI (QI.add (QI.mul (QI.mul (dGMDD (dDP (dVB w Xa).lo (dP9 (dVB w Xa).lo))
              (dDP (dVB w Xa).hi (dP9 (dVB w Xa).hi)))
            (dPB w Xa q)) (dPB w Xa p))
          (QI.mul (dGMD (dVB w Xa) (dGM (dP9 (dVB w Xa).lo) (dP9 (dVB w Xa).hi)))
            (Xa.e p q)))).toQI
      rw [toQI_roundQI]
      congr 1
      simp only [eqBs, eqBf, eqBv, VBq_eqN ha hW, PBq_eqN ha hW q, PBq_eqN ha hW p, hae,
        ← toQI_add, ← toQI_mul, ← toQI_dGMDD, ← toQI_dGMD, ← toQI_dGM]
    by_cases h : j ≤ i
    · rw [eLN_of_le h, Jet.eL_of_le h]
      exact key i j h
    · rw [eLN_of_not_le h, Jet.eL_of_not_le h]
      exact key j i (le_of_lt (lt_of_not_ge h))

#print axioms stepRatN
#print axioms stepCstN
#print axioms stepCoordN
#print axioms stepAddN
#print axioms stepSubN
#print axioms stepMulN
#print axioms stepInvN
#print axioms stepSqrtN
#print axioms stepInvBoxN
#print axioms stepSqrtBoxN
#print axioms stepMatanBoxN

end NLI6
end Kepler.Text.TaylorSecond
