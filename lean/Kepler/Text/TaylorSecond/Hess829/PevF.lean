/-
Kepler.Text.TaylorSecond.Hess829.PevF — lane `829-dyadic-backend-w1` (2026-12-04).

The polynomial-evaluation scan over the Dyadic backend: the Phase-2
specialized scan stack (`qpowIS`/`powIVS`/`termWithS`/`pevWithS`/`pevMonoS`/
`pevPointS`/`pevT1DS`/`pevT1S`) with every rounded interval op replaced by
its Dyadic fast path (`qaddF`/`qsubF`/`qmulF`/`qinterF`) and every constant
exactly pre-aligned (`qconstF`, value-preserving).  Each layer is
**unconditionally literally equal** to the Phase-2 layer (op equalities are
unconditional; constant alignment is value-preserving and washed out by the
rounded ops via `qadd_congr`/`qmul_congr`), so the whole soundness chain
transports back to the baseline checker unchanged.  The exact-scalar Taylor
radius `t1radG` is kept as the baseline definition (its exactness is
load-bearing for the literal equalities).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.DAdapt
import Kepler.Text.TaylorSecond.Hess829.PevS

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.HOL2 (roundB)
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-- `qpowI` with the Dyadic fast product and pre-aligned constants. -/
def qpowIF (b : QR) : ℕ → QI
  | 0 => qconstF ⟨1, 0⟩
  | e + 1 => qmulF (qpowIF b e) (qconstF b)

/-- The fast power family is value-equal to the baseline one. -/
theorem qpowIF_QEq (b : QR) (e : ℕ) : QEq (qpowIF b e) (qpowI b e) := by
  induction e with
  | zero => exact qconstF_QEq ⟨1, 0⟩
  | succ e ih =>
      rw [qpowIF, qpowI, qmulF_eq]
      exact QEq.of_eq (qmul_congr ih (qconstF_QEq b))

/-- Power brackets with the fast product. -/
def powIVF (bx : QBox) (j : Fin 6) (e : ℕ) : QI :=
  ⟨(qpowIF (bx.lo j) e).lo, (qpowIF (bx.hi j) e).hi⟩

theorem powIVF_QEq (bx : QBox) (j : Fin 6) (e : ℕ) :
    QEq (powIVF bx j e) (powIV bx j e) := by
  obtain ⟨h1, h2⟩ := qpowIF_QEq (bx.lo j) e
  obtain ⟨h3, h4⟩ := qpowIF_QEq (bx.hi j) e
  exact ⟨h1, h4⟩

/-- Monomial term with the fast product and pre-aligned coefficient. -/
def termWithF (pw : Fin 6 → ℕ → QI) (e : Mono6) (c : QR) : QI :=
  qmulF (qmulF (qmulF (qmulF (qmulF (qmulF (qconstF c) (pw 0 (e 0))) (pw 1 (e 1)))
    (pw 2 (e 2))) (pw 3 (e 3))) (pw 4 (e 4))) (pw 5 (e 5))

/-- The fast term equals the baseline term over any value-equal power
family. -/
theorem termWithF_eq (pw pw' : Fin 6 → ℕ → QI)
    (h : ∀ j e, QEq (pw j e) (pw' j e)) (e : Mono6) (c : QR) :
    termWithF pw e c = termWith pw' e c := by
  simp only [termWithF, termWith, qmulF_eq]
  exact qmul_congr
    (QEq.of_eq (qmul_congr
      (QEq.of_eq (qmul_congr
        (QEq.of_eq (qmul_congr
          (QEq.of_eq (qmul_congr
            (QEq.of_eq (qmul_congr (qconstF_QEq c) (h 0 (e 0))))
              (h 1 (e 1))))
          (h 2 (e 2))))
        (h 3 (e 3))))
      (h 4 (e 4))))
    (h 5 (e 5))

/-- Table scan with the fast add. -/
def pevWithF (pw : Fin 6 → ℕ → QI) : Poly6 → QI
  | [] => qconst ⟨0, 0⟩
  | t :: tl => qaddF (pevWithF pw tl) (termWithF pw t.1 t.2)

/-- The fast scan equals the baseline scan over any value-equal power
family. -/
theorem pevWithF_eq (pw pw' : Fin 6 → ℕ → QI)
    (h : ∀ j e, QEq (pw j e) (pw' j e)) (p : Poly6) :
    pevWithF pw p = pevWith pw' p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨e, c⟩ := hd
      rw [pevWithF, pevWith, qaddF_eq]
      apply qadd_congr _ (QEq.of_eq (termWithF_eq pw pw' h e c))
      rw [ih]
      exact QEq.refl _

/-- Monomial enclosure, Dyadic backend. -/
def pevMonoF (bx : QBox) (p : Poly6) : QI := pevWithF (powIVF bx) p

theorem pevMonoF_eq (bx : QBox) (p : Poly6) : pevMonoF bx p = pevMono bx p :=
  pevWithF_eq (powIVF bx) (powIV bx) (powIVF_QEq bx) p

/-- Point evaluation at the centre, Dyadic backend. -/
def pevPointF (bx : QBox) (p : Poly6) : QI := pevWithF (fun j e => qpowIF (bx.c j) e) p

theorem pevPointF_eq (bx : QBox) (p : Poly6) : pevPointF bx p = pevPoint bx p :=
  pevWithF_eq (fun j e => qpowIF (bx.c j) e) (fun j e => qpowI (bx.c j) e)
    (fun j e => qpowIF_QEq (bx.c j) e) p

/-- Taylor-1 recursion with the Dyadic scan; the exact-scalar radius stays
the baseline `t1radG`. -/
def pevT1DSF : ℕ → QBox → Poly6 → QI
  | 0, bx, p => pevMonoF bx p
  | d + 1, bx, p =>
      let grad : Poly6 → QI := fun q => pevT1DSF d bx q
      let rad := t1radG bx grad p
      let pc := pevPointF bx p
      qinterF (roundQI ⟨pc.lo.sub rad, pc.hi.add rad⟩) (pevMonoF bx p)

theorem pevT1DSF_eq (d : ℕ) (bx : QBox) (p : Poly6) :
    pevT1DSF d bx p = pevT1DS d bx p := by
  induction d generalizing p with
  | zero => exact (pevMonoF_eq bx p).trans (pevMonoS_eq bx p).symm
  | succ d ih =>
      have hg : (fun q => pevT1DSF d bx q) = (fun q => pevT1DS d bx q) :=
        funext fun q => ih q
      rw [pevT1DSF, pevT1DS, pevMonoF_eq, pevPointF_eq, hg, qinterF_eq,
        pevMonoS_eq, pevPointS_eq]

/-- Degree-aware atom evaluation on the Dyadic backend. -/
def pevT1SF (bx : QBox) (p : Poly6) : QI :=
  if p.isEmpty then pevT1D 3 bx p
  else if deg0B p then pevT1DSF 0 bx p
  else if deg1B p then pevT1DSF 1 bx p
  else if deg2B p then pevT1DSF 2 bx p
  else pevT1DSF 3 bx p

/-- **The Dyadic atom evaluator is literally the Phase-2 one.** -/
theorem pevT1SF_eq (bx : QBox) (p : Poly6) : pevT1SF bx p = pevT1S bx p := by
  unfold pevT1SF pevT1S
  by_cases h0 : p.isEmpty = true
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : deg0B p = true
    · rw [if_pos h1, if_pos h1, pevT1DSF_eq]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : deg1B p = true
      · rw [if_pos h2, if_pos h2, pevT1DSF_eq]
      · rw [if_neg h2, if_neg h2]
        by_cases h3 : deg2B p = true
        · rw [if_pos h3, if_pos h3, pevT1DSF_eq]
        · rw [if_neg h3, if_neg h3, pevT1DSF_eq]

/-- **The Dyadic atom evaluator is literally the baseline one** (via
`pevT1S_eq`). -/
theorem pevT1SF_eq_pevT1 (bx : QBox) (p : Poly6) : pevT1SF bx p = pevT1 bx p :=
  (pevT1SF_eq bx p).trans (pevT1S_eq bx p)

#print axioms qpowIF_QEq
#print axioms termWithF_eq
#print axioms pevWithF_eq
#print axioms pevT1DSF_eq
#print axioms pevT1SF_eq

end Hess829
end Kepler.Text.TaylorSecond
