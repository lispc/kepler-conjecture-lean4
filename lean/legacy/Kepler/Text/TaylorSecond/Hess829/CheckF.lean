/-
Kepler.Text.TaylorSecond.Hess829.CheckF — lane `829-dyadic-backend-w1` (2026-12-04).

The Dyadic-backend leaf checker: the Phase-2 checker (`checkLeafS`, shared
atom environment DAG + degree-specialized fuel + sign fast path) with the
atom environment built by the Dyadic scan (`pevT1SF`).  The towers
(guard/dih/h2/g2/v/s1/s2) are the baseline ones, reused unchanged — the
environment is literally equal to the Phase-2 environment, so
`checkLeafF_eq` is a one-rewrite transport and the leaf theorem's statement
is identical to `leaf0_sound`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.PevF

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.HOL2 (roundB)
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-- The Dyadic-backend atom environment. -/
def atomEnvOfSF (tabs : List Poly6) (bx : QBox) : AtomEnv :=
  tabs.map fun t => (t, pevT1SF bx t)

theorem atomEnvOfSF_eq (tabs : List Poly6) (bx : QBox) :
    atomEnvOfSF tabs bx = atomEnvOfS tabs bx := by
  simp only [atomEnvOfSF, atomEnvOfS]
  apply List.map_congr_left
  intro t _
  exact congrArg (fun v => (t, v)) (pevT1SF_eq bx t)

/-- The Dyadic-backend leaf checker: `checkLeafS` over the Dyadic
environment. -/
def checkLeafF (bx : QBox) (tabsB tabsP : List Poly6) (brs : List QI) :
    Option (QI × (Fin 6 → QI) × (Fin 6 → Fin 6 → QI) × QR) :=
  let pt : QBox := ⟨bx.c, bx.c⟩
  let A := atomEnvOfSF tabsB bx
  let Ap := atomEnvOfSF tabsP pt
  let D := hEvalA bx A (.poly deltaT) brs
  let dB0 := hEvalA bx A (.poly (d4T 0)) brs
  let dB1 := hEvalA bx A (.poly (d4T 1)) brs
  let dB2 := hEvalA bx A (.poly (d4T 2)) brs
  let Dc := hEvalA pt Ap (.poly deltaT) brs
  let d40 := hEvalA pt Ap (.poly (d4T 0)) brs
  let d41 := hEvalA pt Ap (.poly (d4T 1)) brs
  let d42 := hEvalA pt Ap (.poly (d4T 2)) brs
  let Rp : Fin 3 → Option QI := fun i => hEval pt (rhoQ i) brs
  let DRp : Fin 3 → Option QI := fun i => hEval pt (drhoQ i) brs
  match guardLayerH D bx brs with
  | none => none
  | some _ =>
    match dihBoxAllH D dB0 dB1 dB2 bx brs with
    | none => none
    | some dhvB =>
      match h2AllA bx A dhvB brs with
      | none => none
      | some H2 =>
        match dihPointAllH Dc d40 d41 d42 bx brs with
        | none => none
        | some dhvC =>
          match g2AllA pt Ap dhvC brs Rp DRp with
          | none => none
          | some g2 =>
            match vEnclH bx brs Dc d40 d41 d42 Rp with
            | none => none
            | some v =>
              if ((v.hi.add (s1Of bx g2)).add (s2Of bx H2)).lt ⟨0, 0⟩ then
                some (v, g2, H2, (v.hi.add (s1Of bx g2)).add (s2Of bx H2))
              else none

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **Value equality of the Dyadic-backend checker with the Phase-2
checker** (hence, via `checkLeafS_eq`/`checkLeafA_eq`/`checkLeafH_eq`, with
the baseline checker). -/
theorem checkLeafF_eq (bx : QBox) (tabsB tabsP : List Poly6) (brs : List QI) :
    checkLeafF bx tabsB tabsP brs = checkLeafS bx tabsB tabsP brs := by
  unfold checkLeafF checkLeafS
  simp only [atomEnvOfSF_eq]
  try rfl

/-- **Soundness of the Dyadic-backend checker** (transported through the
equalities; statement unchanged). -/
theorem checkLeafF_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (tabsB tabsP : List Poly6) (brs : List QI) (hcov : CoversOk bx tabsB tabsP)
    (v : QI) (g2 : Fin 6 → QI) (H2 : Fin 6 → Fin 6 → QI) (ub : QR)
    (h : checkLeafF bx tabsB tabsP brs = some (v, g2, H2, ub)) :
    ∀ x ∈ bx.set, f2F x < 0 :=
  checkLeafS_sound bx hpos hne tabsB tabsP brs hcov v g2 H2 ub
    (checkLeafF_eq bx tabsB tabsP brs ▸ h)

#print axioms checkLeafF_eq
#print axioms checkLeafF_sound

end Hess829
end Kepler.Text.TaylorSecond
