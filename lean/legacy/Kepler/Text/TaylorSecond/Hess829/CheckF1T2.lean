/-
Kepler.Text.TaylorSecond.Hess829.CheckF1T2 — lane `829-f1-t2-w1` (2026-12-04).

The **Taylor-2** f1 leaf checker of the 829 channel (x-space branch), aligned
with the numeric engine's `f1_hi`
(`829-sparse-hessian-w1/kit/jet6_v2.py`: `VB(J) = J.v ± (sum2q + errq/2)`).

Object (`Hess829.F1PolyT`): the merged polynomial
`1000·f1 = 4000·x₁·Δ − 833·Δ₄²` as one 46-monomial integer table, with
`Poly6.eval f1PolyT x = 1000 * f1F x` proven by `ring` (so a certificate of
`1000·f1 < 0` is one of `f1 < 0`).

Certificate over a box `bx`:

    v  = pevPoint bx f1PolyT                          -- value at the centre
    gⱼ = pevPoint bx (f1PolyT.pdiff j)                -- centre gradient
    H  = pevT1D 1 bx (∂ᵢ∂ⱼ f1PolyT)                   -- box Hessian (Taylor-1)
    ub = v.hi + Σⱼ wⱼ|gⱼ| + ½ Σⱼ wⱼ(wⱼ|H_jj| + Σ_{k<j} 2w_k|H_jk|)
    accept iff ub < 0

`H` is symmetrised by construction (the `if` picks the same table on `(i,j)`
and `(j,i)`), so `s2Of` (the checker's exact-scalar lower-triangular form,
`Checker.lean`) equals `½ Σᵢ Σⱼ wᵢ wⱼ eᵢⱼ` via `s1Cast`/`s2Cast` and
`double_sum_eq`, and `NLI6.taylorN_upper` (the same second-order bound that
closes f2 in `Checker.lean`) yields `checkF1T2_sound`.

Tightness (exact-rational mirror `scripts/t2mirror.py`, 524 engine f1 leaves
of subs 3/4/278): raw closure 524/524 = 100% with `pevT1D 1` for `H`
(86.6% with plain monomial IA), including the sub-3 path `LLLLLFFF` leaf that
the Taylor-1 checker `checkF1` fails on.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.F1PolyT
import Kepler.Text.TaylorSecond.Hess829.Checker

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-! ## The certificate functions -/

/-- Centre-gradient enclosures of the merged f1 table (exact centre point). -/
def g1T2 (bx : QBox) : Fin 6 → QI :=
  fun j => pevPoint bx (f1PolyT.pdiff j)

/-- Symmetric box Hessian enclosures of the merged f1 table, Taylor-1
tightened (`pevT1D 1`); the `if` makes `h1T2 bx i j = h1T2 bx j i` hold by
construction (both sides pick the same table). -/
def h1T2 (bx : QBox) (i j : Fin 6) : QI :=
  if (i : ℕ) ≤ (j : ℕ) then pevT1D 1 bx ((f1PolyT.pdiff i).pdiff j)
  else pevT1D 1 bx ((f1PolyT.pdiff j).pdiff i)

/-- **The f1 Taylor-2 checker**: accept iff the second-order upper bound at the
box centre is negative. -/
def checkF1T2 (bx : QBox) : Option QR :=
  let v := pevPoint bx f1PolyT
  let ub := (v.hi.add (s1Of bx (g1T2 bx))).add (s2Of bx (h1T2 bx))
  if ub.lt ⟨0, 0⟩ then some ub else none

/-- Symmetry of the Hessian enclosure function. -/
theorem h1T2_sym (bx : QBox) (i j : Fin 6) : h1T2 bx i j = h1T2 bx j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-! ## Soundness -/

set_option maxRecDepth 64000 in
/-- **Checker soundness**: a closed f1-Taylor-2 leaf proves `f1 < 0` on the
whole box. -/
theorem checkF1T2_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (ub : QR) (h : checkF1T2 bx = some ub) :
    ∀ x ∈ bx.set, f1F x < 0 := by
  intro x hx
  simp only [checkF1T2] at h
  split at h
  · rename_i hlt
    obtain rfl := Option.some_injective _ h
    set V : QI := pevPoint bx f1PolyT with hV
    set S1 : QR := s1Of bx (g1T2 bx) with hS1
    set S2 : QR := s2Of bx (h1T2 bx) with hS2
    -- the Taylor-2 inputs
    have hcmem : bx.cval ∈ bx.set := bx.centre_mem hne
    have hwb : ∀ y ∈ bx.set, ∀ j, |y j - bx.cval j| ≤ ((bx.w j).toQ : ℝ) :=
      fun y hy j => bx.width_bound hy (fun i => bx.c_cast i) j
    have hconv : ∀ y ∈ bx.set, ∀ t ∈ Set.Icc (0:ℝ) 1,
        (fun i => bx.cval i + t * (y i - bx.cval i)) ∈ bx.set :=
      fun y hy t ht => bx.convex_seg hy _ hcmem t ht
    have hC2 : ∀ y ∈ bx.set, ContDiffAt ℝ 2 (Poly6.eval f1PolyT) y :=
      fun y _ => (contDiff_eval 2 f1PolyT).contDiffAt
    have hv : Poly6.eval f1PolyT bx.cval ≤ ((V.hi.toQ : ℚ) : ℝ) := by
      rw [hV]
      exact (mem_pevPoint bx f1PolyT).2
    have hg : ∀ j, |partial1 j (Poly6.eval f1PolyT) bx.cval|
        ≤ ((((g1T2 bx j).iabs.toQ : ℚ) : ℝ)) := by
      intro j
      have hm := mem_pevPoint bx (f1PolyT.pdiff j)
      have hpe : partial1 j (Poly6.eval f1PolyT) bx.cval
          = (f1PolyT.pdiff j).eval bx.cval := partial1_eval f1PolyT j bx.cval
      rw [hpe]
      exact abs_le_qiabs hm
    have hH : ∀ y ∈ bx.set, ∀ i j,
        |partial2 j i (Poly6.eval f1PolyT) y|
          ≤ ((((h1T2 bx i j).iabs.toQ : ℚ) : ℝ)) := by
      intro y hy i j
      by_cases hij : (i : ℕ) ≤ (j : ℕ)
      · have hT : h1T2 bx i j = pevT1D 1 bx ((f1PolyT.pdiff i).pdiff j) := by
          simp only [h1T2, if_pos hij]
        have hpe : ((f1PolyT.pdiff i).pdiff j).eval y
            = partial2 j i (Poly6.eval f1PolyT) y :=
          (partial2_eval f1PolyT j i y).symm
        rw [hT, ← hpe]
        exact abs_le_qiabs (pevT1D_sound 1 bx hpos hne _ hy)
      · have hT : h1T2 bx i j = pevT1D 1 bx ((f1PolyT.pdiff j).pdiff i) := by
          simp only [h1T2, if_neg hij]
        have hpe : ((f1PolyT.pdiff j).pdiff i).eval y
            = partial2 i j (Poly6.eval f1PolyT) y :=
          (partial2_eval f1PolyT i j y).symm
        have hcom : partial2 j i (Poly6.eval f1PolyT) y
            = partial2 i j (Poly6.eval f1PolyT) y :=
          partial2_comm ((contDiff_eval 2 f1PolyT).contDiffAt) j i
        rw [hT, hcom, ← hpe]
        exact abs_le_qiabs (pevT1D_sound 1 bx hpos hne _ hy)
    -- the second-order bound
    have key := NLI6.taylorN_upper (f := Poly6.eval f1PolyT) (D := bx.set)
      (c := bx.cval) (w := fun j => ((bx.w j).toQ : ℝ))
      (fc := ((V.hi.toQ : ℚ) : ℝ))
      (g := fun j => (((g1T2 bx j).iabs.toQ : ℚ) : ℝ))
      (e := fun i j => (((h1T2 bx i j).iabs.toQ : ℚ) : ℝ))
      hcmem hconv hC2 hwb hv hg hH
    have hs1 : ((S1.toQ : ℚ) : ℝ)
        = ∑ j, ((bx.w j).toQ : ℝ) * (((g1T2 bx j).iabs.toQ : ℚ) : ℝ) := by
      rw [hS1]
      exact s1Cast bx (g1T2 bx)
    have hs2 : ((S2.toQ : ℚ) : ℝ)
        = (1/2) * ∑ i, ∑ j, ((bx.w i).toQ : ℝ) * ((bx.w j).toQ : ℝ)
          * (((h1T2 bx i j).iabs.toQ : ℚ) : ℝ) := by
      rw [hS2, s2Cast bx (h1T2 bx)]
      exact (double_sum_eq _ _ (fun i j => by rw [h1T2_sym bx i j])).symm
    have hubval : ((((V.hi.add S1).add S2).toQ : ℚ) : ℝ)
        = ((V.hi.toQ : ℚ) : ℝ) + ((S1.toQ : ℚ) : ℝ) + ((S2.toQ : ℚ) : ℝ) := by
      rw [toQ_add, toQ_add]
      push_cast
      ring
    have hubr : ((((V.hi.add S1).add S2).toQ : ℚ) : ℝ) < 0 := by
      have h1 := (toQ_lt _ _).mp hlt
      rw [show ((⟨0, 0⟩ : QR).toQ) = 0 by norm_num [QR.toQ]] at h1
      exact_mod_cast h1
    have hx' := key x hx
    have hp0 : Poly6.eval f1PolyT x < 0 := by
      rw [hubval, hs1, hs2] at hubr
      linarith
    have h1000 : Poly6.eval f1PolyT x = 1000 * f1F x := f1PolyT_eval x
    rw [h1000] at hp0
    linarith
  · exact absurd h (by simp)

#print axioms h1T2_sym
#print axioms checkF1T2_sound

end Hess829
end Kepler.Text.TaylorSecond
