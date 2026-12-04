/-
Kepler.Text.TaylorSecond.Hess829.AsmH — lane `829-hessian-lean-w1` (2026-12-03).

The f2 Hessian assembly (L-M4.9 second order over the box): enclosure of
`∂_k∂_j f2` from piece enclosures, mirroring `f2_hessian` of the numeric
lane (negated-sum accumulation per rotation).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.AsmG

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-- The per-rotation negated summand: `−(ρ_i H_ijk + [j=i]ρ'_i G_ik
+ [k=i]ρ'_i G_ij + [j=i][k=i]ρ''_i dih_i)`. -/
def h2Term (bx : QBox) (i : Fin 3) (j k : Fin 6) (dihv : QI) (brs : List QI) :
    Option QI :=
  match hEval bx (rhoQ i) brs with
  | none => none
  | some R =>
    match hEval bx (hExpr i j k) brs with
    | none => none
    | some H =>
      if j = ax i then
        match hEval bx (drhoQ i) brs with
        | none => none
        | some DR =>
          match hEval bx (gExpr i k) brs with
          | none => none
          | some GK =>
            if k = ax i then
              match hEval bx (gExpr i j) brs with
              | none => none
              | some GJ =>
                match hEval bx (drho2Q i) brs with
                | none => none
                | some D2 =>
                  some (qadd (qadd (qadd (qneg (qmul R H)) (qneg (qmul DR GK)))
                    (qneg (qmul DR GJ))) (qneg (qmul D2 dihv)))
            else some (qadd (qneg (qmul R H)) (qneg (qmul DR GK)))
      else if k = ax i then
        match hEval bx (drhoQ i) brs with
        | none => none
        | some DR =>
          match hEval bx (gExpr i j) brs with
          | none => none
          | some GJ => some (qadd (qneg (qmul R H)) (qneg (qmul DR GJ)))
      else some (qneg (qmul R H))

/-- The h2 enclosure: sum over the three rotations. -/
def h2Encl (bx : QBox) (j k : Fin 6) (dihv : Fin 3 → QI) (brs : List QI) :
    Option QI :=
  match h2Term bx 0 j k (dihv 0) brs with
  | none => none
  | some T0 =>
    match h2Term bx 1 j k (dihv 1) brs with
    | none => none
    | some T1 =>
      match h2Term bx 2 j k (dihv 2) brs with
      | none => none
      | some T2 => some (qadd (qadd T0 T1) T2)

/-- The target per-rotation value (matches `partial2_f2F`'s summand). -/
noncomputable def h2Val (x : Fin 6 → ℝ) (i : Fin 3) (j k : Fin 6) : ℝ :=
  rhoF (x (ax i)) * partial2 k j (dihF i) x
    + (if j = ax i then drhoF (x (ax i)) * partial1 k (dihF i) x else 0)
    + (if k = ax i then drhoF (x (ax i)) * partial1 j (dihF i) x else 0)
    + (if j = ax i then
        (if k = ax i then drho2F (x (ax i)) * dihF i x else 0) else 0)

theorem h2Term_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    {x : Fin 6 → ℝ} (i : Fin 3) (j k : Fin 6) (dihv V : QI) (brs : List QI)
    (hdih : dihv.toQI.mem (dihF i x))
    (h : h2Term bx i j k dihv brs = some V)
    (hx : x ∈ bx.set) (hgu : GoodUps i x) :
    V.toQI.mem (-(h2Val x i j k)) := by
  simp only [h2Term] at h
  split at h
  · exact absurd h (by simp)
  · rename_i R hR
    split at h
    · exact absurd h (by simp)
    · rename_i H hH
      have hRm : R.toQI.mem (rhoF (x (ax i))) := by
        have h := hEval_sound bx hpos hne (rhoQ i) brs R hR hx
        rwa [rhoQ_denote] at h
      have hHm : H.toQI.mem (partial2 k j (dihF i) x) := by
        have h := hEval_sound bx hpos hne (hExpr i j k) brs H hH hx
        rwa [← partial2_hExpr x i hgu j k] at h
      by_cases hji : j = ax i
      · rw [if_pos hji] at h
        split at h
        · exact absurd h (by simp)
        · rename_i DR hDR
          split at h
          · exact absurd h (by simp)
          · rename_i GK hGK
            have hDRm : DR.toQI.mem (drhoF (x (ax i))) := by
              have h := hEval_sound bx hpos hne (drhoQ i) brs DR hDR hx
              rwa [drhoQ_denote] at h
            have hGKm : GK.toQI.mem (partial1 k (dihF i) x) := by
              have h := hEval_sound bx hpos hne (gExpr i k) brs GK hGK hx
              rwa [← partial1_gExpr x i hgu k] at h
            by_cases hki : k = ax i
            · rw [if_pos hki] at h
              split at h
              · exact absurd h (by simp)
              · rename_i GJ hGJ
                split at h
                · exact absurd h (by simp)
                · rename_i D2 hD2
                  obtain rfl := Option.some_injective _ h
                  have hGJm : GJ.toQI.mem (partial1 j (dihF i) x) := by
                    have h := hEval_sound bx hpos hne (gExpr i j) brs GJ hGJ hx
                    rwa [← partial1_gExpr x i hgu j] at h
                  have hD2m : D2.toQI.mem (drho2F (x (ax i))) := by
                    have h := hEval_sound bx hpos hne (drho2Q i) brs D2 hD2 hx
                    rwa [drho2Q_denote] at h
                  have hm := mem_qadd (mem_qadd (mem_qadd
                    (mem_qneg (mem_qmul hRm hHm)) (mem_qneg (mem_qmul hDRm hGKm)))
                    (mem_qneg (mem_qmul hDRm hGJm))) (mem_qneg (mem_qmul hD2m hdih))
                  have hval : -(h2Val x i j k)
                      = ((-(rhoF (x (ax i)) * partial2 k j (dihF i) x)
                        + -(drhoF (x (ax i)) * partial1 k (dihF i) x))
                        + -(drhoF (x (ax i)) * partial1 j (dihF i) x))
                        + -(drho2F (x (ax i)) * dihF i x) := by
                    simp only [h2Val, if_pos hji, if_pos hki]
                    ring
                  rw [hval]
                  exact hm
            · rw [if_neg hki] at h
              obtain rfl := Option.some_injective _ h
              have hm := mem_qadd (mem_qneg (mem_qmul hRm hHm))
                (mem_qneg (mem_qmul hDRm hGKm))
              have hval : -(h2Val x i j k)
                  = -(rhoF (x (ax i)) * partial2 k j (dihF i) x)
                    + -(drhoF (x (ax i)) * partial1 k (dihF i) x) := by
                simp only [h2Val, if_pos hji, if_neg hki]
                ring
              rw [hval]
              exact hm
      · rw [if_neg hji] at h
        by_cases hki : k = ax i
        · rw [if_pos hki] at h
          split at h
          · exact absurd h (by simp)
          · rename_i DR hDR
            split at h
            · exact absurd h (by simp)
            · rename_i GJ hGJ
              obtain rfl := Option.some_injective _ h
              have hDRm : DR.toQI.mem (drhoF (x (ax i))) := by
                have h := hEval_sound bx hpos hne (drhoQ i) brs DR hDR hx
                rwa [drhoQ_denote] at h
              have hGJm : GJ.toQI.mem (partial1 j (dihF i) x) := by
                have h := hEval_sound bx hpos hne (gExpr i j) brs GJ hGJ hx
                rwa [← partial1_gExpr x i hgu j] at h
              have hm := mem_qadd (mem_qneg (mem_qmul hRm hHm))
                (mem_qneg (mem_qmul hDRm hGJm))
              have hval : -(h2Val x i j k)
                  = -(rhoF (x (ax i)) * partial2 k j (dihF i) x)
                    + -(drhoF (x (ax i)) * partial1 j (dihF i) x) := by
                simp only [h2Val, if_neg hji, if_pos hki]
                ring
              rw [hval]
              exact hm
        · rw [if_neg hki] at h
          obtain rfl := Option.some_injective _ h
          have hm := mem_qneg (mem_qmul hRm hHm)
          have hval : -(h2Val x i j k)
              = -(rhoF (x (ax i)) * partial2 k j (dihF i) x) := by
            simp only [h2Val, if_neg hji, if_neg hki]
            ring
          rw [hval]
          exact hm

theorem h2Encl_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    {x : Fin 6 → ℝ} (j k : Fin 6) (dihv : Fin 3 → QI) (V : QI) (brs : List QI)
    (hdih : ∀ i, (dihv i).toQI.mem (dihF i x))
    (h : h2Encl bx j k dihv brs = some V)
    (hx : x ∈ bx.set) (hAll : GoodAll x) :
    V.toQI.mem (partial2 k j f2F x) := by
  simp only [h2Encl] at h
  split at h
  · exact absurd h (by simp)
  · rename_i T0 h0
    split at h
    · exact absurd h (by simp)
    · rename_i T1 h1
      split at h
      · exact absurd h (by simp)
      · rename_i T2 h2
        obtain rfl := Option.some_injective _ h
        have hT0 := h2Term_sound bx hpos hne 0 j k (dihv 0) T0 brs (hdih 0) h0 hx hAll.1
        have hT1 := h2Term_sound bx hpos hne 1 j k (dihv 1) T1 brs (hdih 1) h1 hx hAll.2.1
        have hT2 := h2Term_sound bx hpos hne 2 j k (dihv 2) T2 brs (hdih 2) h2 hx hAll.2.2
        have hm := mem_qadd (mem_qadd hT0 hT1) hT2
        rw [partial2_f2F x hAll j k]
        have hval : -((rhoF (x (ax 0)) * partial2 k j (dihF 0) x
              + (if j = ax 0 then drhoF (x (ax 0)) * partial1 k (dihF 0) x else 0)
              + (if k = ax 0 then drhoF (x (ax 0)) * partial1 j (dihF 0) x else 0)
              + (if j = ax 0 then
                  (if k = ax 0 then drho2F (x (ax 0)) * dihF 0 x else 0) else 0))
            + (rhoF (x (ax 1)) * partial2 k j (dihF 1) x
              + (if j = ax 1 then drhoF (x (ax 1)) * partial1 k (dihF 1) x else 0)
              + (if k = ax 1 then drhoF (x (ax 1)) * partial1 j (dihF 1) x else 0)
              + (if j = ax 1 then
                  (if k = ax 1 then drho2F (x (ax 1)) * dihF 1 x else 0) else 0))
            + (rhoF (x (ax 2)) * partial2 k j (dihF 2) x
              + (if j = ax 2 then drhoF (x (ax 2)) * partial1 k (dihF 2) x else 0)
              + (if k = ax 2 then drhoF (x (ax 2)) * partial1 j (dihF 2) x else 0)
              + (if j = ax 2 then
                  (if k = ax 2 then drho2F (x (ax 2)) * dihF 2 x else 0) else 0)))
            = -(h2Val x 0 j k) + -(h2Val x 1 j k) + -(h2Val x 2 j k) := by
          simp only [h2Val]
          ring
        rw [hval]
        exact hm

#print axioms h2Encl_sound

end Hess829
end Kepler.Text.TaylorSecond
