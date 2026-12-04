/-
Kepler.Text.TaylorSecond.Hess829.VChan — lane `829-hessian-lean-w1` (2026-12-03).

The value channel: a rational enclosure of `f2` at the box centre
(mirror of the point evaluation in `m4b_f2_upper`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.AsmH

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-- The centre of a box as a real point. -/
noncomputable def QBox.cval (bx : QBox) : Fin 6 → ℝ := fun j => ((bx.c j).toQ : ℝ)

theorem QBox.cval_mem (bx : QBox) : bx.cval ∈ (⟨bx.c, bx.c⟩ : QBox).set := by
  intro j
  exact ⟨le_rfl, le_rfl⟩

/-- The `π(1+c1) − 0.026` bracket. -/
def vConstQI : QI :=
  roundQI ⟨(dPIlo20.mul ((⟨1, 0⟩ : QR).add dC1lo)).sub ⟨13, 499⟩,
    (dPIhi20.mul ((⟨1, 0⟩ : QR).add dC1hi)).sub ⟨13, 499⟩⟩

theorem dC1lo_nonneg : (0:ℚ) ≤ dC1lo.toQ := by
  rw [dC1lo, toQ_mul, toQ_sub, toQ_mul, toQ_dPIlo2, atanHiQR_toQ, toQ_dInvSqrt8hi,
    toQ_inv, toQ_dPIhi20]
  apply mul_nonneg
  · norm_num [HOL26.atanHiQ, QR.toQ]
  · apply inv_nonneg.mpr
    norm_num [QR.toQ]

theorem vConst_mem : vConstQI.toQI.mem
    (Real.pi * (1 + HOL26.const1r) - 0.026) := by
  have hc1 := c1QI_mem
  have hc1lo : ((dC1lo.toQ : ℚ) : ℝ) ≤ HOL26.const1r := hc1.1
  have hc1hi : HOL26.const1r ≤ ((dC1hi.toQ : ℚ) : ℝ) := hc1.2
  have hlo0r : (0:ℝ) ≤ ((dC1lo.toQ : ℚ) : ℝ) := by
    exact_mod_cast dC1lo_nonneg
  have hpi0r : (0:ℝ) ≤ ((dPIlo20.toQ : ℚ) : ℝ) := by
    have : (0:ℚ) ≤ dPIlo20.toQ := by
      rw [toQ_dPIlo20]
      norm_num
    exact_mod_cast this
  have hpi1r : (0:ℝ) ≤ ((dPIhi20.toQ : ℚ) : ℝ) := by
    have : (0:ℚ) ≤ dPIhi20.toQ := by
      rw [toQ_dPIhi20]
      norm_num
    exact_mod_cast this
  have hprod1 : ((dPIlo20.toQ : ℚ) : ℝ) * (1 + ((dC1lo.toQ : ℚ) : ℝ))
      ≤ Real.pi * (1 + HOL26.const1r) :=
    mul_le_mul dPIlo20_mem (by linarith) (by linarith)
      (le_trans hpi0r dPIlo20_mem)
  have hprod2 : Real.pi * (1 + HOL26.const1r)
      ≤ ((dPIhi20.toQ : ℚ) : ℝ) * (1 + ((dC1hi.toQ : ℚ) : ℝ)) :=
    mul_le_mul dPIhi20_mem (by linarith) (by linarith) hpi1r
  apply mem_roundQI
  constructor
  · have e1 : (((dPIlo20.mul ((⟨1, 0⟩ : QR).add dC1lo)).sub ⟨13, 499⟩).toQ : ℝ)
        = ((dPIlo20.toQ : ℚ) : ℝ) * (1 + ((dC1lo.toQ : ℚ) : ℝ)) - 0.026 := by
      rw [toQ_sub, toQ_mul, toQ_add]
      have h1 : ((⟨1, 0⟩ : QR).toQ : ℚ) = 1 := by norm_num [QR.toQ]
      have h2 : ((⟨13, 499⟩ : QR).toQ : ℚ) = 0.026 := by norm_num [QR.toQ]
      rw [h1, h2]
      push_cast
      ring
    show (((dPIlo20.mul ((⟨1, 0⟩ : QR).add dC1lo)).sub ⟨13, 499⟩).toQ : ℝ) ≤ _
    rw [e1]
    linarith [hprod1]
  · have e2 : (((dPIhi20.mul ((⟨1, 0⟩ : QR).add dC1hi)).sub ⟨13, 499⟩).toQ : ℝ)
        = ((dPIhi20.toQ : ℚ) : ℝ) * (1 + ((dC1hi.toQ : ℚ) : ℝ)) - 0.026 := by
      rw [toQ_sub, toQ_mul, toQ_add]
      have h1 : ((⟨1, 0⟩ : QR).toQ : ℚ) = 1 := by norm_num [QR.toQ]
      have h2 : ((⟨13, 499⟩ : QR).toQ : ℚ) = 0.026 := by norm_num [QR.toQ]
      rw [h1, h2]
      push_cast
      ring
    show _ ≤ (((dPIhi20.mul ((⟨1, 0⟩ : QR).add dC1hi)).sub ⟨13, 499⟩).toQ : ℝ)
    rw [e2]
    linarith [hprod2]

/-- The point-value enclosure of f2 at the centre. -/
def vEncl (bx : QBox) (brs : List QI) : Option QI :=
  let pt : QBox := ⟨bx.c, bx.c⟩
  match hEval pt (.poly deltaT) brs with
  | none => none
  | some Dc =>
    match hEval pt (.poly (d4T 0)) brs with
    | none => none
    | some d40 =>
      match hEval pt (.poly (d4T 1)) brs with
      | none => none
      | some d41 =>
        match hEval pt (.poly (d4T 2)) brs with
        | none => none
        | some d42 =>
          match dihEncl ⟨pt.lo 0, pt.hi 0⟩ Dc d40 brs with
          | none => none
          | some dh0 =>
            match dihEncl ⟨pt.lo 1, pt.hi 1⟩ Dc d41 brs with
            | none => none
            | some dh1 =>
              match dihEncl ⟨pt.lo 2, pt.hi 2⟩ Dc d42 brs with
              | none => none
              | some dh2 =>
                match hEval pt (rhoQ 0) brs with
                | none => none
                | some R0 =>
                  match hEval pt (rhoQ 1) brs with
                  | none => none
                  | some R1 =>
                    match hEval pt (rhoQ 2) brs with
                    | none => none
                    | some R2 =>
                      some (qsub (qsub (qsub vConstQI (qmul R0 dh0))
                        (qmul R1 dh1)) (qmul R2 dh2))

theorem vEncl_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (brs : List QI) (V : QI)
    (h : vEncl bx brs = some V)
    (hAllc : GoodAll bx.cval) :
    V.toQI.mem (f2F bx.cval) := by
  have hptpos : ∀ j, (0:ℚ) < ((⟨bx.c, bx.c⟩ : QBox).lo j).toQ := by
    intro j
    show (0:ℚ) < (bx.c j).toQ
    simp only [QBox.c]
    rw [toQ_mul, toQ_add]
    have h1 : ((⟨1, 1⟩ : QR).toQ) = 1 / 2 := by norm_num [QR.toQ]
    rw [h1]
    have h2 := hpos j
    have h3 := hne j
    linarith
  have hptne : ∀ j, ((⟨bx.c, bx.c⟩ : QBox).lo j).toQ
      ≤ ((⟨bx.c, bx.c⟩ : QBox).hi j).toQ := fun j => le_rfl
  have hxc := bx.cval_mem
  simp only [vEncl] at h
  split at h
  · exact absurd h (by simp)
  · rename_i Dc hDc
    split at h
    · exact absurd h (by simp)
    · rename_i d40 hd40
      split at h
      · exact absurd h (by simp)
      · rename_i d41 hd41
        split at h
        · exact absurd h (by simp)
        · rename_i d42 hd42
          split at h
          · exact absurd h (by simp)
          · rename_i dh0 hdh0
            split at h
            · exact absurd h (by simp)
            · rename_i dh1 hdh1
              split at h
              · exact absurd h (by simp)
              · rename_i dh2 hdh2
                split at h
                · exact absurd h (by simp)
                · rename_i R0 hR0
                  split at h
                  · exact absurd h (by simp)
                  · rename_i R1 hR1
                    split at h
                    · exact absurd h (by simp)
                    · rename_i R2 hR2
                      obtain rfl := Option.some_injective _ h
                      have hDcm : Dc.toQI.mem (Df bx.cval) :=
                        hEval_sound _ hptpos hptne _ _ _ hDc hxc
                      have hd40m : d40.toQI.mem (d4f 0 bx.cval) :=
                        hEval_sound _ hptpos hptne _ _ _ hd40 hxc
                      have hd41m : d41.toQI.mem (d4f 1 bx.cval) :=
                        hEval_sound _ hptpos hptne _ _ _ hd41 hxc
                      have hd42m : d42.toQI.mem (d4f 2 bx.cval) :=
                        hEval_sound _ hptpos hptne _ _ _ hd42 hxc
                      have hdh0m : dh0.toQI.mem (dihF 0 bx.cval) :=
                        dihEncl_sound 0 bx.cval hAllc.1.1 ⟨bx.c 0, bx.c 0⟩ Dc d40
                          dh0 brs (hxc (ax 0)) hDcm hd40m hdh0
                      have hdh1m : dh1.toQI.mem (dihF 1 bx.cval) :=
                        dihEncl_sound 1 bx.cval hAllc.2.1.1 ⟨bx.c 1, bx.c 1⟩ Dc d41
                          dh1 brs (hxc (ax 1)) hDcm hd41m hdh1
                      have hdh2m : dh2.toQI.mem (dihF 2 bx.cval) :=
                        dihEncl_sound 2 bx.cval hAllc.2.2.1 ⟨bx.c 2, bx.c 2⟩ Dc d42
                          dh2 brs (hxc (ax 2)) hDcm hd42m hdh2
                      have hR0m : R0.toQI.mem (rhoF (bx.cval (ax 0))) := by
                        have h := hEval_sound _ hptpos hptne (rhoQ 0) _ _ hR0 hxc
                        rwa [rhoQ_denote] at h
                      have hR1m : R1.toQI.mem (rhoF (bx.cval (ax 1))) := by
                        have h := hEval_sound _ hptpos hptne (rhoQ 1) _ _ hR1 hxc
                        rwa [rhoQ_denote] at h
                      have hR2m : R2.toQI.mem (rhoF (bx.cval (ax 2))) := by
                        have h := hEval_sound _ hptpos hptne (rhoQ 2) _ _ hR2 hxc
                        rwa [rhoQ_denote] at h
                      have hm := mem_qsub (mem_qsub (mem_qsub vConst_mem
                        (mem_qmul hR0m hdh0m)) (mem_qmul hR1m hdh1m))
                        (mem_qmul hR2m hdh2m)
                      have hval : f2F bx.cval
                          = ((Real.pi * (1 + HOL26.const1r) - 0.026
                            - rhoF (bx.cval (ax 0)) * dihF 0 bx.cval)
                            - rhoF (bx.cval (ax 1)) * dihF 1 bx.cval)
                            - rhoF (bx.cval (ax 2)) * dihF 2 bx.cval := by
                        simp only [f2F, ax]
                        ring
                      rw [hval]
                      exact hm

#print axioms vEncl_sound

end Hess829
end Kepler.Text.TaylorSecond
