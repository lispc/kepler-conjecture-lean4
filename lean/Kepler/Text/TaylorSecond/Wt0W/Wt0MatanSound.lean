/-
Soundness of the three-branch `matan` step (tag `8`), lane `wt0-matan-neg-w1`.

Same statement as the shipped cheap-P3 step; only the boxes change:
* `uC.value = gM (dVPt v.lo) (dVPt v.hi)` — three-branch point brackets;
* `uC.first = dFBr v (dVPt v.lo) (dVPt v.hi)` — increasing-`matanD` hull
  (or the shipped `dB13` when `0 ≤ v.lo`);
* `uB.value = gM (dVPt VB.lo) (dVPt VB.hi)` — widened-box value hull
  (proof-only: the data step does not store it);
* `uB.first = dFBr VB …`, `uB.second = dSBr VB …` — the e-channel boxes.

The general-domain `UnaryBox matan I` is `matanUnaryBoxG`
(`Wt0MatanNegSound`), which needs `-1 < I.lo` (the new gate) and no
positivity.  For `0 ≤ I.lo` every box is the shipped constant/`dP3`, so the
79 shipped positive pass certificates re-check unchanged.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Wt0W.GenericSound
import Kepler.Text.TaylorSecond.Wt0W.Wt0MatanData
import Kepler.Text.TaylorSecond.Wt0W.Wt0MatanNegSound
import Kepler.Text.TaylorSecond.W1aFJet
import Kepler.Text.TaylorSecond.Matan
import Kepler.Nli.Banks.Cell3.NliBanks11

namespace Kepler.Text.TaylorSecond
namespace NLI2

open Kepler.Text
open HOL2
open Wt0Jet

set_option autoImplicit false

/-! ## The data → semantic channel agreement -/

/-- **`matan` step soundness** (three-branch boxes): `dMatan` is the grid
value of `hComp matan` built from the three-branch endpoint brackets. -/
theorem stepMatanBox {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {fa : (Fin 3 → ℝ) → ℝ} {Ja : HOL2Jet D c wQ fa} {Xa : JetD} (ha : JetEq Ja Xa)
    {w0 w1 w2 : QR} (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2)
    (ql qh : QR)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (uC : UnaryBox matan Ja.v) (uB : UnaryBox matan (HOL2.VBq (wQ := wQ) Ja))
    (eqUv : uC.value = gM (dVPt Xa.v.lo ql qh).toQI (dVPt Xa.v.hi ql qh).toQI)
    (eqUf : uC.first = (dFBr Xa.v (dVPt Xa.v.lo ql qh) (dVPt Xa.v.hi ql qh)).toQI)
    (eqBv : uB.value = gM (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero).toQI
      (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero).toQI)
    (eqBf : uB.first = (dFBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
      (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero)).toQI)
    (eqBs : uB.second = (dSBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
      (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero)).toQI) :
    JetEq (gridJetK (hComp matan Ja uC uB hconv hw)) (dMatan w0 w1 w2 Xa ql qh) where
  v := by
    show roundOutK uC.value
      = (roundQI (dGM (dVPt Xa.v.lo ql qh) (dVPt Xa.v.hi ql qh))).toQI
    rw [eqUv, toQI_roundQI, toQI_dGM]
  g := by
    intro i
    fin_cases i
    · show roundOutK (QInterval.mul uC.first (Ja.g 0))
        = (roundQI (QI.mul (dFBr Xa.v (dVPt Xa.v.lo ql qh) (dVPt Xa.v.hi ql qh)) (Xa.gAt 0))).toQI
      rw [eqUf, toQI_roundQI, toQI_mul, ← ha.g 0]
    · show roundOutK (QInterval.mul uC.first (Ja.g 1))
        = (roundQI (QI.mul (dFBr Xa.v (dVPt Xa.v.lo ql qh) (dVPt Xa.v.hi ql qh)) (Xa.gAt 1))).toQI
      rw [eqUf, toQI_roundQI, toQI_mul, ← ha.g 1]
    · show roundOutK (QInterval.mul uC.first (Ja.g 2))
        = (roundQI (QI.mul (dFBr Xa.v (dVPt Xa.v.lo ql qh) (dVPt Xa.v.hi ql qh)) (Xa.gAt 2))).toQI
      rw [eqUf, toQI_roundQI, toQI_mul, ← ha.g 2]
  e := by
    intro i j h
    fin_cases i
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second
            (HOL2.PBq Ja 0)) (HOL2.PBq Ja 0)) (QInterval.mul uB.first (Ja.e 0 0 _)))
          = (roundQI (QI.add (QI.mul (QI.mul
              (dSBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
                (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero))
              (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 0))
            (QI.mul (dFBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
              (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero)) (Xa.eAt 0 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, PBq_eq ha hW0 hW1 hW2 0, ha.e 0 0 _,
          toQI_add, toQI_mul]
      · exact absurd h (by simp [Fin.le_def])
      · exact absurd h (by simp [Fin.le_def])
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second
            (HOL2.PBq Ja 0)) (HOL2.PBq Ja 1)) (QInterval.mul uB.first (Ja.e 1 0 _)))
          = (roundQI (QI.add (QI.mul (QI.mul
              (dSBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
                (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero))
              (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 1))
            (QI.mul (dFBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
              (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero)) (Xa.eAt 1 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, PBq_eq ha hW0 hW1 hW2 0, PBq_eq ha hW0 hW1 hW2 1,
          ha.e 1 0 _, toQI_add, toQI_mul]
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second
            (HOL2.PBq Ja 1)) (HOL2.PBq Ja 1)) (QInterval.mul uB.first (Ja.e 1 1 _)))
          = (roundQI (QI.add (QI.mul (QI.mul
              (dSBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
                (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero))
              (dPB w0 w1 w2 Xa 1)) (dPB w0 w1 w2 Xa 1))
            (QI.mul (dFBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
              (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero)) (Xa.eAt 1 1 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, PBq_eq ha hW0 hW1 hW2 1, ha.e 1 1 _,
          toQI_add, toQI_mul]
      · exact absurd h (by simp [Fin.le_def])
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second
            (HOL2.PBq Ja 0)) (HOL2.PBq Ja 2)) (QInterval.mul uB.first (Ja.e 2 0 _)))
          = (roundQI (QI.add (QI.mul (QI.mul
              (dSBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
                (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero))
              (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 2))
            (QI.mul (dFBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
              (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero)) (Xa.eAt 2 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, PBq_eq ha hW0 hW1 hW2 0, PBq_eq ha hW0 hW1 hW2 2,
          ha.e 2 0 _, toQI_add, toQI_mul]
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second
            (HOL2.PBq Ja 1)) (HOL2.PBq Ja 2)) (QInterval.mul uB.first (Ja.e 2 1 _)))
          = (roundQI (QI.add (QI.mul (QI.mul
              (dSBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
                (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero))
              (dPB w0 w1 w2 Xa 1)) (dPB w0 w1 w2 Xa 2))
            (QI.mul (dFBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
              (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero)) (Xa.eAt 2 1 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, PBq_eq ha hW0 hW1 hW2 1, PBq_eq ha hW0 hW1 hW2 2,
          ha.e 2 1 _, toQI_add, toQI_mul]
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second
            (HOL2.PBq Ja 2)) (HOL2.PBq Ja 2)) (QInterval.mul uB.first (Ja.e 2 2 _)))
          = (roundQI (QI.add (QI.mul (QI.mul
              (dSBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
                (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero))
              (dPB w0 w1 w2 Xa 2)) (dPB w0 w1 w2 Xa 2))
            (QI.mul (dFBr (dVB w0 w1 w2 Xa) (dVPt (dVB w0 w1 w2 Xa).lo dZero dZero)
              (dVPt (dVB w0 w1 w2 Xa).hi dZero dZero)) (Xa.eAt 2 2 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, PBq_eq ha hW0 hW1 hW2 2, ha.e 2 2 _,
          toQI_add, toQI_mul]

/-! ## The semantic step and the tag-`8` agreement -/

/-- The four facts of the data predicate `dMatanOK`, at `ℚ`. -/
theorem dMatanOK_facts {w0 w1 w2 : QR} {X : JetD} (h : dMatanOK w0 w1 w2 X = true) :
    (-1:ℚ) < X.v.lo.toQ ∧ X.v.lo.toQ ≤ X.v.hi.toQ ∧
      (-1:ℚ) < (dVB w0 w1 w2 X).lo.toQ ∧
      (dVB w0 w1 w2 X).lo.toQ ≤ (dVB w0 w1 w2 X).hi.toQ := by
  simp only [dMatanOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (toQ_lt dNegOne X.v.lo).mp h1
    rwa [toQ_dNegOne] at h
  · exact (toQ_le _ _).mp h2
  · have h := (toQ_lt dNegOne (dVB w0 w1 w2 X).lo).mp h3
    rwa [toQ_dNegOne] at h
  · exact (toQ_le _ _).mp h4

/-- The semantic `matan` node: `hComp matan` on the child, with the
three-branch value/first/second boxes. -/
noncomputable def matanSJet (cert : NLICert2) (ctx : NLCtx cert)
    (A : SJet ctx.D ctx.c ctx.wQ)
    (hOK : dMatanOK (cert.wq 0) (cert.wq 1) (cert.wq 2) A.X = true)
    (ql qh : QR) :
    SJet ctx.D ctx.c ctx.wQ :=
  let w0 := cert.wq 0
  let w1 := cert.wq 1
  let w2 := cert.wq 2
  let VB := dVB w0 w1 w2 A.X
  let Plo : QInterval := (dVPt A.X.v.lo ql qh).toQI
  let Phi : QInterval := (dVPt A.X.v.hi ql qh).toQI
  let Qlo : QInterval := (dVPt VB.lo dZero dZero).toQI
  let Qhi : QInterval := (dVPt VB.hi dZero dZero).toQI
  let hJv : A.J.v.lo = A.X.v.lo.toQ := by rw [A.ok.v]; rfl
  let hJh : A.J.v.hi = A.X.v.hi.toQ := by rw [A.ok.v]; rfl
  let hBv : (HOL2.VBq (wQ := ctx.wQ) A.J).lo = VB.lo.toQ := by
    rw [VBq_eq A.ok ctx.hW0 ctx.hW1 ctx.hW2]; rfl
  let hBh : (HOL2.VBq (wQ := ctx.wQ) A.J).hi = VB.hi.toQ := by
    rw [VBq_eq A.ok ctx.hW0 ctx.hW1 ctx.hW2]; rfl
  let h1 := (dMatanOK_facts hOK).1
  let h2 := (dMatanOK_facts hOK).2.1
  let h3 := (dMatanOK_facts hOK).2.2.1
  let h4 := (dMatanOK_facts hOK).2.2.2
  let h2' : (-1:ℚ) < A.X.v.hi.toQ := lt_of_lt_of_le h1 h2
  let h4' : (-1:ℚ) < VB.hi.toQ := lt_of_lt_of_le h3 h4
  let hPlo : Plo.mem (matan ((A.X.v.lo.toQ : ℚ) : ℝ)) := dVPt_mem A.X.v.lo ql qh h1
  let hPhi : Phi.mem (matan ((A.X.v.hi.toQ : ℚ) : ℝ)) := dVPt_mem A.X.v.hi ql qh h2'
  let hQlo : Qlo.mem (matan ((VB.lo.toQ : ℚ) : ℝ)) := dVPt_mem VB.lo dZero dZero h3
  let hQhi : Qhi.mem (matan ((VB.hi.toQ : ℚ) : ℝ)) := dVPt_mem VB.hi dZero dZero h4'
  let uC : UnaryBox matan A.J.v :=
    matanUnaryBoxG A.J.v (gM Plo Phi)
      (dFBr A.X.v (dVPt A.X.v.lo ql qh) (dVPt A.X.v.hi ql qh)).toQI
      (dSBr A.X.v (dVPt A.X.v.lo ql qh) (dVPt A.X.v.hi ql qh)).toQI
      (by rw [hJv]; exact h1)
      (fun t ht => by
        rw [QInterval.mem, hJv, hJh] at ht
        exact dValue_hull A.X.v ql qh h1 h2 t ht.1 ht.2)
      (fun t ht => by
        rw [QInterval.mem, hJv, hJh] at ht
        exact dFBr_mem A.X.v _ _ h1 h2 hPlo hPhi t ht.1 ht.2)
      (fun t ht => by
        rw [QInterval.mem, hJv, hJh] at ht
        exact dSBr_mem A.X.v _ _ h1 h2 hPlo hPhi t ht.1 ht.2)
  let uB : UnaryBox matan (HOL2.VBq (wQ := ctx.wQ) A.J) :=
    matanUnaryBoxG _ (gM Qlo Qhi)
      (dFBr VB (dVPt VB.lo dZero dZero) (dVPt VB.hi dZero dZero)).toQI
      (dSBr VB (dVPt VB.lo dZero dZero) (dVPt VB.hi dZero dZero)).toQI
      (by rw [hBv]; exact h3)
      (fun t ht => by
        rw [QInterval.mem, hBv, hBh] at ht
        exact dValue_hull VB dZero dZero h3 h4 t ht.1 ht.2)
      (fun t ht => by
        rw [QInterval.mem, hBv, hBh] at ht
        exact dFBr_mem VB _ _ h3 h4 hQlo hQhi t ht.1 ht.2)
      (fun t ht => by
        rw [QInterval.mem, hBv, hBh] at ht
        exact dSBr_mem VB _ _ h3 h4 hQlo hQhi t ht.1 ht.2)
  { f := fun x => matan (A.f x)
    J := gridJetK (hComp matan A.J uC uB ctx.hconv ctx.hw)
    X := dMatan w0 w1 w2 A.X ql qh
    ok := stepMatanBox A.ok ctx.hW0 ctx.hW1 ctx.hW2 ql qh ctx.hconv ctx.hw uC uB
      rfl rfl rfl rfl rfl }

/-- The semantic mirror of `evalStep2`'s tag `8`. -/
noncomputable def sStepM (cert : NLICert2) (ctx : NLCtx cert) :
    List (SJet ctx.D ctx.c ctx.wQ) → NNode2 → Option (SJet ctx.D ctx.c ctx.wQ) :=
  fun prev n =>
    match idxGetG prev n.a with
    | some A =>
      if hOK : dMatanOK (cert.wq 0) (cert.wq 1) (cert.wq 2) A.X = true
      then some (matanSJet cert ctx A hOK n.p1 n.p2) else none
    | none => none

theorem sStepM_def (cert : NLICert2) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (n : NNode2) :
    sStepM cert ctx prev n
      = (match idxGetG prev n.a with
         | some A =>
           if hOK : dMatanOK (cert.wq 0) (cert.wq 1) (cert.wq 2) A.X = true
           then some (matanSJet cert ctx A hOK n.p1 n.p2) else none
         | none => none) := rfl

/-- **Tag `8` agreement**: the data step `evalStep2` at a `matan` node produces
exactly the data of the semantic step `sStepM`. -/
theorem stepMatan_sound (cert : NLICert2) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (n : NNode2) (X : JetD)
    (hop : n.op = 8) (h : evalStep2 cert (prev.map (·.X)) n = some X) :
    ∃ S, sStepM cert ctx prev n = some S ∧ S.X = X := by
  have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev n.a
  cases hA : idxGetG prev n.a with
  | none =>
    have hA'' : idxGetG (prev.map (fun S => S.X)) n.a = none := by rw [hA', hA]; rfl
    simp only [evalStep2, hop, hA''] at h
    exact absurd h (by simp)
  | some A =>
    have hA'' : idxGetG (prev.map (fun S => S.X)) n.a = some A.X := by rw [hA', hA]; rfl
    by_cases hOK : dMatanOK (cert.wq 0) (cert.wq 1) (cert.wq 2) A.X = true
    · simp only [evalStep2, hop, hA'', dif_pos hOK, Option.some.injEq] at h
      refine ⟨matanSJet cert ctx A hOK n.p1 n.p2, ?_, ?_⟩
      · rw [sStepM_def]; simp only [hA]; exact dif_pos hOK
      · exact h
    · simp only [evalStep2, hop, hA'', dif_neg hOK] at h
      exact absurd h (by simp)

end NLI2
end Kepler.Text.TaylorSecond
