/-
LocalAuto11: port of three Flyspeck chapters feeding the LP / fan layer,

  - `scripts/local/lp_details.hl` (1768 lines, 1 def + 40 theorems) —
    "Treatment of special inequalities for the linear programs"
    (T. C. Hales, 2013): the quadratic-root kit behind the quad
    inequalities, the IVT/monotonicity machinery for `delta_x` /
    `delta_y`, the two LP lemmas `LEMMA_8673686234` /
    `LEMMA_5691615370`, the `lindihpi` line, the `atn (sqrt _)` numeric
    bounds, and the quad registry statements `quad_4240815464_a` /
    `quad_3862621143_revised` (consumers of `quad_nonlinear_v10`).
  - `scripts/local/PQCSXWG.hl` (320 lines, 1 def + 14 theorems) —
    sqrt-continuity suite (J. Harrison) and `mk_simplex1`: the
    unit-circumradius simplex completion `v3` of a triangle with the
    first three Cayley–Menger coordinates prescribed, its translation
    invariance, continuity, and the distance-realization statement
    `PQCSXWG1`.
  - `scripts/local/TECOXBM.hl` (1742 lines, 0 defs + 8 theorems) —
    (H. M. Le Truong) `B_SY1`-fan properties: `CROSS_DOT_POS_SY`,
    the `ivs_rho_node1` edge/inverse lemmas, row separation,
    `AFF_GT_INTER_AFF_SY`, and the TECOXBM1/2/TECOXBM wedge-coverage
    conclusions for short non-edge vertex pairs.

FILE MAP
  Section A (lp_details): quadratic-root kit (`quadraticRootPlus`,
    `deltaX1f_p11`, `edge2FlatD_x1f_p11`), the `ineq_p11` renderer of
    HOL `Sphere.ineq`, the `y_of_x` functional, the registry types
    (`quadNonlinearV10`, `getQuadNonlinear_p11`), then the 40 lp
    theorems in source order.
  Section B (PQCSXWG): `mkSimplex1_p11` (+ `deltaX5`), the eight
    sqrt-continuity lemmas, `MK_SIMPLEX_TRANSLATION`, the two
    `*_concl` registry props, `PQCSXWG1` and the continuity chain.
  Section C (TECOXBM): `wedgeInFanGt_p11` (localization.hl:79), the
    ℕ-indexed lift `liftAB_p11` of the `Fin`-indexed coefficient
    tables, and the 8 TECOXBM theorems.

ENCODING NOTES
  - HOL `real^3` ↔ `V3` (Kepler.Geom); `real^N` (sqrt suite) ↔ an
    arbitrary topological space; `dist(v,w) pow 2` ↔ `dist v w ^ 2`;
    `vec 0` ↔ `0`; `sqrt8` ↔ `Real.sqrt 8`; `h0`/`cstab` are the
    PackingAuto2/LocalAuto4 constants (1.26 / 3.01); NO
    `native_decide` anywhere.
  - Name plan: historically every declaration carried the `_p11`
    suffix.  The
    sphere.hl kit `atn2`/`delta_x`/`delta_x4`/`dih_x`/`dih_y`/`sol_y`
    USED TO exist TWICE in the corpus (`PackingAuto20` via LocalAuto2,
    `PackingAuto21` via PackingAuto25, verbatim-identical bodies),
    making a dual import fatal.  DEDUP (atn2-merge wave 3, plan
    §5.15): the kit is now single-sourced in `Kepler.Text.SphereKit`
    (via LocalAuto2 → PackingAuto20); the Section-A `_p11`
    aliases/pins (`atn2_p11`, `deltaXf_p11`, `deltaX4f_p11`,
    `dihXf_p11`, `dihY_p11`) and the verbatim copies SphereKit hosts
    (`upsX_p11`, `deltaY_p11`, `quadraticRootPlus_p11`, `deltaX5f_p11`,
    `yOfX_p11`, `delta4Y_p11`, `taum_p11`) are deleted, and every use
    is renamed to the canonical name (plan §4).  `deltaX1f_p11` STAYS
    (SphereKit does not host `delta_x1`), as do the lane-own ports
    `edge2_flatD_x1`, `delta_234_x`, `ineq`, `dart_std4`, `tauq`,
    `x1_delta_y`, `delta4_squared_y`, `mk_simplex1`,
    `wedge_in_fan_gt` (`_p11` copies here).  With the clash resolved,
    `LocalAuto1` + `LocalAuto2` are co-importable again (dual-import
    probe verified 2026-09-18).
  - `delta_x1` (Nonlin_def.hl, not in the corpus) is recovered as the
    x1-partial of `delta_x`, the sibling recovery of `deltaX4`
    (ex-`deltaX4f`, PackingAuto20.lean:80): it satisfies both consumers
    checked here — `delta_x1 x1.. - delta_x1 x1'.. = 2*x4*(x1'-x1)`
    (lp_details.hl:390) and the quadratic normal form in
    `edge2_flatD_x1_quadratic_root_plus` (lp_details.hl:233).
    Same recovery for `delta_x5` (used by `mk_simplex1`), now
    canonical `deltaX5` in SphereKit.
  - `edge2_flatD_x1` is rendered through `quadratic_root_plus`
    (lp_details.hl:221-227 identifies the two forms; Nonlin_def.hl's
    own expanded body is not in the corpus).
  - HOL `Sphere.ineq [(lo,x,hi); ...] u` ("bounds imply u") is the
    recursive `ineq_p11`.  `dart_std4`/`tauq` (Ineq.hl / sphere.hl,
    not in the corpus) are carried as opaque constants — only their
    signatures are consumed by the quad registry statements.  `taum`
    (Terminal.hl) is now the REAL body in `Kepler.Text.SphereKit`
    (the old opaque `taum` stub is deleted); the registry
    statements consume it by signature only, so the stub→real-body
    upgrade is meaning-preserving for this file (plan §6.3).
  - HOL `quad_nonlinear` (lp_details.hl:71) defines `quad_nonlinear_v10`
    as the 17-fold conjunction of registry inequalities selected by
    `quad_idv`; the registry itself lives in
    main_nonlinear_terminal_v11 (another wave), so the conjunction is
    parameterised over the 17 statements in `quad_idv` order:
    6184614449, 6078657299, 8384429938, 9893763499, 5429228381,
    3508342905, 2327525027, 1611600345x, 2608321088x, JNTEFVP 1,
    8425800388, 3253650737, 6723997360, 1968758929, 6404645741,
    2513405547, 8293089898.
  - The HOL `real_continuous` / `continuous atreal` / `continuous`
    trichotomy on reals collapses to Mathlib's `ContinuousWithinAt` /
    `ContinuousAt`; the 8 sqrt-suite lemmas are kept as separate
    statements for 1:1 traceability (several share one Lean body).
    HOL `lift`/`drop` disappear in the rendering.
  - TECOXBM: `stable_system`, `B_SY1`, `V_SY`, `E_SY`, `F_SY`,
    `vecmats`, `local_fan`, `ivs_rho_node1`, `rho_node1` are the
    LocalAuto4 (`*_p4`) / LocalAuto2 (`*_p2`) ports; `dimindex(:M)=k`
    becomes the `Fin k` row indexing, `row (SUC (i MOD dimindex(:M)))`
    becomes `finNext i`; the HOL 1-based rows `1<=i<=dimindex` are
    0-based `Fin k` indices.  The ℕ-indexed `stable_system` consumes
    the `Fin k`-indexed `a b` through `liftAB_p11`.  HOL
    `collinear ({vec 0} ∪ {u,w})` ↔ `Collinear3 0 u w`; HOL
    `aff {vec 0, y}` ↔ `affineSpan ℝ {0, y}`; `wedge (vec 0) v w d` is
    Kepler.Geom.wedge (Azim.lean:63); `aff`-kit from Kepler.Geom.Aff.
  - `atn (sqrt _)` numeric facts (`atn_sqrt_*`) were discharged in HOL
    by `Flyspeck_constants.calc` (rigorous interval arithmetic); they
    are sorry'd here pending an interval tactic (DISCHARGES).
  - The 8 TECOXBM statements and the giants `LEMMA_8673686234`,
    `LEMMA_5691615370`, `PQCSXWG1`, the `lindihpi` pair, the IVT
    family and `quad_*` registry theorems are the chapter's contract
    registry (sorry'd; DISCHARGES convention — later waves prove them
    and the `sorry` disappears).

DISCHARGES: nothing yet (registry items keep `sorry`).
-/

import Kepler.Text.LocalAuto2
import Kepler.Text.LocalAuto4
import Kepler.Geom.Aff
import Kepler.Geom.Azim
import Mathlib

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ## Section A: lp_details.hl — quadratic-root and delta_x kit -/

/- DEDUP (atn2-merge wave 3, plan §5.15): the Section-A ambiguity
aliases `atn2_p11`/`deltaXf_p11`/`deltaX4f_p11`/`dihXf_p11`/`dihY_p11`
(the kit pinned to the PackingAuto20 copies while the PackingAuto21 side
was unimportable) and the verbatim twins SphereKit hosts — `upsX_p11`,
`deltaY_p11`, `quadraticRootPlus_p11`, `deltaX5f_p11`, `yOfX_p11`,
`delta4Y_p11`, `taum_p11` — are deleted; every use now resolves to the
canonical `Kepler.Text.SphereKit` names (`atn2`, `deltaX`, `deltaX4`,
`dihXf`, `dihY`, `upsX`, `deltaY`, `quadraticRootPlus`, `deltaX5`,
`yOfX`, `delta4Y`, `taum`).  `deltaX1f_p11` and the lane-own ports
below stay (`delta_x1` has no canonical home yet). -/

/-- HOL `delta_x1` (Nonlin_def.hl; partial of `delta_x` at `x1`; see the
encoding notes — sibling recovery of `deltaX4`; no canonical home yet). -/
noncomputable def deltaX1f_p11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x4 * (-x1 + x2 + x3 - x4 + x5 + x6) - x1 * x4 +
    x2 * x5 + x3 * x6 - x2 * x6 - x3 * x5

/- DEDUP (atn2-merge wave 3): `deltaX5f_p11` deleted — canonical
`Kepler.Text.deltaX5` (SphereKit) carries the same corrected 6-term
body (term order differs only up to `ring`), so `mkSimplex1_p11` and
its theorems are value-identical under the rename. -/

/-- HOL `edge2_flatD_x1` (Nonlin_def.hl), rendered through
`quadratic_root_plus` (lp_details.hl:221-227). -/
noncomputable def edge2FlatD_x1f_p11 (d x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  quadraticRootPlus x4 (-(deltaX1f_p11 0 x2 x3 x4 x5 x6))
    (d - deltaX 0 x2 x3 x4 x5 x6)

/-- HOL `delta_234_x` (sphere.hl): `delta_x` with the x1/x5/x6 slots
frozen (curried first); argument shape recovered from the two lp_details
call sites (lp_details.hl:1535). -/
noncomputable def delta234X_p11 (x1 x5 x6 x2 x3 x4 : ℝ) : ℝ :=
  deltaX x1 x2 x3 x4 x5 x6

/-- HOL `x1_delta_y` (sphere.hl:842): `y_of_x x1_delta_x` with
`x1_delta_x = x1 * delta_x` (sphere.hl:840).  PORT-FIX (atn2-merge
follow-up wave, LA11 lane): the body previously multiplied by
`deltaX1f_p11` (the `delta_x1` partial) — a mis-transcription of
sphere.hl:840 (`delta_x`, not `delta_x1`) that froze
`lindihpi_lt_y_small_p11` into a FALSE statement (counterexample
y=(1,2,2,2,2,2), b=3.4).  No other declaration consumes this def, so
the body is corrected to the HOL-verbatim spelling; signatures of all
consuming theorems are unchanged. -/
noncomputable def x1DeltaY_p11 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y1 * y1 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
    (y6 * y6)

/-- HOL `delta4_squared_y` (sphere.hl): `y_of_x (delta_x4 ^ 2)`. -/
noncomputable def delta4SquaredY_p11 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ^ 2

/-- HOL `ineq` (sphere.hl): `ineq [(lo,x,hi); ...] u` = "the bounds imply
`u`", read disjunctively. -/
def ineq_p11 : List (ℝ × ℝ × ℝ) → Prop → Prop
  | [], u => u
  | (p, x, q) :: t, u => x < p ∨ q < x ∨ ineq_p11 t u

/-- NEEDS: HOL `dart_std4` (Ineq.hl, not in the corpus): the standard
9-slot dart bounds list `(lo,x,hi)` consumed by `quad_4240815464_a`;
only the signature is needed for the registry statement, so the value
is carried opaquely until the Ineq wave lands. -/
noncomputable def dartStd4_p11 (y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ) :
    List (ℝ × ℝ × ℝ) := sorry

/-- NEEDS: HOL `tauq` (sphere.hl): the tau functional of a quad
(9 y-slots); opaque registry signature. -/
noncomputable def tauq_p11 (y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ) : ℝ := sorry

/- DEDUP (atn2-merge wave 3): the opaque `sorry` stub `taum_p11` is
deleted; the canonical `Kepler.Text.taum` (SphereKit) now carries the
real body (taumP19 rendering).  This file's registry statements consume
`taum` by signature only, so the stub→real-body upgrade preserves every
statement (plan §6.3). -/

/-- HOL `quad_nonlinear` (lp_details.hl:71-77): `quad_nonlinear_v10` is
the 17-fold conjunction of the `quad_idv` registry inequalities; the
registry entries (main_nonlinear_terminal_v11) are parameters here, in
`quad_idv` order (see the header). -/
def quadNonlinearV10 (Q : Fin 17 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, ∀ i : Fin 17, Q i y1 y2 y3 y4 y5 y6

/-- HOL `get_quad_nonlinear` (lp_details.hl:79-86): the conjunct
selector at index `i`. -/
theorem getQuadNonlinear_p11 {Q : Fin 17 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h : quadNonlinearV10 Q) (i : Fin 17) (y1 y2 y3 y4 y5 y6 : ℝ) :
    Q i y1 y2 y3 y4 y5 y6 := h y1 y2 y3 y4 y5 y6 i

/-! ### The quadratic-root kit -/

/-- Helper (Tame_lemmas.quadratic_root_plus_works): `quadraticRootPlus`
is a root of the quadratic whenever the discriminant is nonnegative
(`a ≠ 0` suffices; HOL states `0 < a`). -/
theorem quadRootPlus_works_p11 {a b c : ℝ} (ha : a ≠ 0)
    (hD : 0 ≤ b ^ 2 - 4 * a * c) :
    a * quadraticRootPlus a b c ^ 2 + b * quadraticRootPlus a b c + c = 0 := by
  have hsq : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := by
    rw [pow_two]; exact Real.mul_self_sqrt hD
  have hden : ((2:ℝ) * a) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero ha)
  have key : ((2:ℝ) * a) ^ 2 * (a * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) /
      ((2:ℝ) * a)) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) /
      ((2:ℝ) * a)) + c)
      = a * Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 - a * b ^ 2 + 4 * a ^ 2 * c := by
    field_simp
    ring
  rw [hsq] at key
  have key2 : ((2:ℝ) * a) ^ 2 * (a * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) /
      ((2:ℝ) * a)) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) /
      ((2:ℝ) * a)) + c) = 0 := by rw [key]; ring
  rcases mul_eq_zero.mp key2 with h0 | h0
  · exact absurd h0 hden
  · exact h0

/-- lp_details.hl:89 `quadratic_root_plus_disc`. -/
theorem quadratic_root_plus_disc_p11 {a b c x : ℝ} (ha : 0 < a)
    (h : a * x ^ 2 + b * x + c ≤ 0) : 0 ≤ b ^ 2 - 4 * a * c := by
  have h1 : 0 ≤ (2 * a * x + b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ -4 * a * (a * x ^ 2 + b * x + c) := by nlinarith
  nlinarith [h1, h2]

/-- lp_details.hl:114 `quadratic_root_exists`. -/
theorem quadratic_root_exists_p11 {a b c x : ℝ} (ha : 0 < a)
    (h : a * x ^ 2 + b * x + c ≤ 0) :
    ∃ y, x ≤ y ∧ a * y ^ 2 + b * y + c = 0 := by
  have key : (b + 2 * a * x) ^ 2 - 4 * a * (a * x ^ 2 + b * x + c)
      = b ^ 2 - 4 * a * c := by ring
  have hD : 0 ≤ b ^ 2 - 4 * a * c := quadratic_root_plus_disc_p11 ha h
  have hX : 0 ≤ -(4 * a * (a * x ^ 2 + b * x + c)) := by nlinarith
  have hnum : 0 ≤ -(b + 2 * a * x) + Real.sqrt ((b + 2 * a * x) ^ 2
      - 4 * a * (a * x ^ 2 + b * x + c)) := by
    have hmono : Real.sqrt ((b + 2 * a * x) ^ 2)
        ≤ Real.sqrt ((b + 2 * a * x) ^ 2 - 4 * a * (a * x ^ 2 + b * x + c)) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg (b + 2 * a * x), hX])
    have habs : b + 2 * a * x ≤ Real.sqrt ((b + 2 * a * x) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]; exact le_abs_self (a := b + 2 * a * x)
    linarith
  have ha2 : 0 ≤ (2:ℝ) * a := by linarith
  refine ⟨x + quadraticRootPlus a (b + 2 * a * x) (a * x ^ 2 + b * x + c),
    ?_, ?_⟩
  · unfold quadraticRootPlus
    exact le_add_of_nonneg_right (div_nonneg hnum ha2)
  · have hw := quadRootPlus_works_p11 (a := a) (b := b + 2 * a * x)
      (c := a * x ^ 2 + b * x + c) (by linarith) (by rw [key]; exact hD)
    set q := quadraticRootPlus a (b + 2 * a * x) (a * x ^ 2 + b * x + c) with hq
    calc a * (x + q) ^ 2 + b * (x + q) + c
        = a * q ^ 2 + (b + 2 * a * x) * q + (a * x ^ 2 + b * x + c) := by ring
      _ = 0 := hw

/-- lp_details.hl:149 `quadratic_root_pos_exists`. -/
theorem quadratic_root_pos_exists_p11 {a b c x : ℝ} (ha : a < 0)
    (h : 0 ≤ a * x ^ 2 + b * x + c) :
    ∃ y, x ≤ y ∧ a * y ^ 2 + b * y + c = 0 := by
  obtain ⟨y, hy1, hy2⟩ := quadratic_root_exists_p11
    (a := -a) (b := -b) (c := -c) (x := x) (by linarith) (by nlinarith)
  exact ⟨y, hy1, by linarith [hy2]⟩

/-- lp_details.hl:164 `delta_x_root_exists`. -/
theorem delta_x_root_exists_p11 {x1 x2 x3 x4 x5 x6 : ℝ}
    (h : 0 ≤ deltaX x1 x2 x3 x4 x5 x6) (hx1 : 0 < x1) :
    ∃ x4', x4 ≤ x4' ∧ deltaX x1 x2 x3 x4' x5 x6 = 0 := by
  have hquad : ∀ z : ℝ, deltaX x1 x2 x3 z x5 x6
      = (-x1) * z ^ 2 + deltaX4 x1 x2 x3 0 x5 x6 * z
        + deltaX x1 x2 x3 0 x5 x6 := by
    intro z; simp only [deltaX, deltaX, deltaX4, deltaX4]; ring
  obtain ⟨y, hy1, hy2⟩ := quadratic_root_pos_exists_p11
    (a := -x1) (b := deltaX4 x1 x2 x3 0 x5 x6)
    (c := deltaX x1 x2 x3 0 x5 x6) (x := x4) (by linarith)
    (by have := hquad x4; linarith)
  exact ⟨y, hy1, by rw [hquad y]; exact hy2⟩

/-- lp_details.hl:186 `delta_y_root_exists`. -/
theorem delta_y_root_exists_p11 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) (hy1 : 0 < y1) (hy4 : 0 < y4) :
    ∃ y4', y4 ≤ y4' ∧ deltaY y1 y2 y3 y4' y5 y6 = 0 := by
  have hy4nn : 0 ≤ y4 := le_of_lt hy4
  have hx1p : 0 < y1 * y1 := by nlinarith
  obtain ⟨x4', hx4'1, hx4'2⟩ := delta_x_root_exists_p11
    (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x4 := y4 * y4)
    (x5 := y5 * y5) (x6 := y6 * y6) h hx1p
  have hx4'0 : 0 ≤ x4' := by nlinarith [sq_nonneg y4, hx4'1]
  refine ⟨Real.sqrt x4', ?_, ?_⟩
  · have h1 : Real.sqrt (y4 * y4) ≤ Real.sqrt x4' := Real.sqrt_le_sqrt hx4'1
    rwa [Real.sqrt_mul_self hy4nn] at h1
  · have hsq : Real.sqrt x4' * Real.sqrt x4' = x4' := Real.mul_self_sqrt hx4'0
    show deltaX (y1 * y1) (y2 * y2) (y3 * y3) (Real.sqrt x4' * Real.sqrt x4')
      (y5 * y5) (y6 * y6) = 0
    rwa [hsq]

/-- lp_details.hl:221 `edge2_flatD_x1_quadratic_root_plus` (a defining
identity under the `quadraticRootPlus` rendering of
`edge2_flatD_x1`). -/
theorem edge2_flatD_x1_quadratic_root_plus_p11 (d x2 x3 x4 x5 x6 : ℝ) :
    edge2FlatD_x1f_p11 d x2 x3 x4 x5 x6 =
      quadraticRootPlus x4 (-(deltaX1f_p11 0 x2 x3 x4 x5 x6))
        (d - deltaX 0 x2 x3 x4 x5 x6) := rfl

/-- lp_details.hl:242 `edge2_flatD_x1_expanded`. -/
theorem edge2_flatD_x1_expanded_p11 (d x2 x3 x4 x5 x6 : ℝ) :
    edge2FlatD_x1f_p11 d x2 x3 x4 x5 x6 =
      (deltaX1f_p11 0 x2 x3 x4 x5 x6 +
        Real.sqrt (upsX x2 x3 x4 * upsX x4 x5 x6 - 4 * x4 * d)) /
        (2 * x4) := by
  rw [edge2_flatD_x1_quadratic_root_plus_p11]
  have hid : (-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) ^ 2
      - 4 * x4 * (d - deltaX 0 x2 x3 x4 x5 x6)
      = upsX x2 x3 x4 * upsX x4 x5 x6 - 4 * x4 * d := by
    simp only [deltaX1f_p11, deltaX, deltaX, upsX]; ring
  show (-(-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) +
      Real.sqrt ((-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) ^ 2 -
        4 * x4 * (d - deltaX 0 x2 x3 x4 x5 x6))) / (2 * x4)
    = (deltaX1f_p11 0 x2 x3 x4 x5 x6 +
        Real.sqrt (upsX x2 x3 x4 * upsX x4 x5 x6 - 4 * x4 * d)) / (2 * x4)
  rw [hid, neg_neg]

/-- HOL `derived_form` (Calc_derivative.hl) at the `T`/univ guard, the
only form consumed in this corpus: `f` has derivative `f'` at `x` (the
continuity conjunct follows from `HasDerivAt`). -/
def DerivedForm_p11 (f : ℝ → ℝ) (f' : ℝ → ℝ) (x : ℝ) : Prop :=
  HasDerivAt f (f' x) x

/-- lp_details.hl:265 `derived_form_edge2_flatD_x1` (giant: needs the
explicit derivative formula of `edge2_flatD_x1`; DISCHARGES). -/
theorem derived_form_edge2_flatD_x1_p11 {x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 < upsX x2 x3 x4) (h2 : 0 < upsX x4 x5 x6) (hx4 : 0 < x4) :
    ∃ f' : ℝ → ℝ,
      DerivedForm_p11 (fun q => edge2FlatD_x1f_p11 0 q x3 x4 x5 x6) f' x2 := by
  sorry

/-- lp_details.hl:288 `edge2_flatD_x1_continuous`. -/
theorem edge2_flatD_x1_continuous_p11 {x2 x3 x4 x5 x6 : ℝ}
    (_h1 : 0 < upsX x2 x3 x4) (_h2 : 0 < upsX x4 x5 x6) (hx4 : 0 < x4) :
    ContinuousAt (fun q => edge2FlatD_x1f_p11 0 q x3 x4 x5 x6) x2 := by
  have hfun : (fun q => edge2FlatD_x1f_p11 0 q x3 x4 x5 x6)
      = (fun q => (deltaX1f_p11 0 q x3 x4 x5 x6 +
          Real.sqrt (upsX q x3 x4 * upsX x4 x5 x6)) / (2 * x4)) := by
    funext q
    have hrw := edge2_flatD_x1_expanded_p11 0 q x3 x4 x5 x6
    simp only [mul_zero, sub_zero] at hrw
    exact hrw
  rw [hfun]
  have hpoly : ContinuousAt (fun q => deltaX1f_p11 0 q x3 x4 x5 x6) x2 := by
    simp only [deltaX1f_p11]
    fun_prop
  have hups : ContinuousAt (fun q => upsX q x3 x4) x2 := by
    simp only [upsX]
    fun_prop
  have hprod : ContinuousAt (fun q => upsX q x3 x4 * upsX x4 x5 x6) x2 :=
    hups.mul continuousAt_const
  have hsum : ContinuousAt (fun q => deltaX1f_p11 0 q x3 x4 x5 x6 +
      Real.sqrt (upsX q x3 x4 * upsX x4 x5 x6)) x2 :=
    hpoly.add hprod.sqrt
  exact hsum.div continuousAt_const (mul_ne_zero two_ne_zero (ne_of_gt hx4))

/-- lp_details.hl:301 `IVT_edge2_flatD_x1`; NEEDS the Pent_hex
`edge2_flatD_x1_delta_lemma2` (not in this corpus; DISCHARGES). -/
theorem IVT_edge2_flatD_x1_p11 {x1m x1M x2m x2M x3 x4 x5 x6 : ℝ}
    (hups1 : ∀ x2 : ℝ, x2m ≤ x2 ∧ x2 ≤ x2M → 0 < upsX x2 x3 x4)
    (hups2 : 0 < upsX x4 x5 x6) (hx4 : 0 < x4) (h1mM : x1m ≤ x1M)
    (h2mM : x2m ≤ x2M) (hroot : deltaX x1M x2M x3 x4 x5 x6 = 0)
    (hdec : ∀ x1 x2 : ℝ, x1m ≤ x1 ∧ x1 ≤ x1M ∧ x2m ≤ x2 ∧ x2 ≤ x2M →
      deltaX1f_p11 x1 x2 x3 x4 x5 x6 < 0) :
    (∃ x2, x2m ≤ x2 ∧ x2 ≤ x2M ∧
        edge2FlatD_x1f_p11 0 x2 x3 x4 x5 x6 = x1m) ∨
      (x1m < edge2FlatD_x1f_p11 0 x2m x3 x4 x5 x6) := by
  sorry

/-- lp_details.hl:354 `edge2_flatD_x1_works`. -/
theorem edge2_flatD_x1_works_p11 {x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 ≤ upsX x2 x3 x4) (h2 : 0 ≤ upsX x4 x5 x6) (hx4 : x4 ≠ 0) :
    deltaX (edge2FlatD_x1f_p11 0 x2 x3 x4 x5 x6) x2 x3 x4 x5 x6 = 0 := by
  have hquad : ∀ z : ℝ, 0 - deltaX z x2 x3 x4 x5 x6
      = x4 * z ^ 2 + (-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) * z
        + (0 - deltaX 0 x2 x3 x4 x5 x6) := by
    intro z; simp only [deltaX1f_p11, deltaX, deltaX]; ring
  have hid : (-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) ^ 2
      - 4 * x4 * (0 - deltaX 0 x2 x3 x4 x5 x6)
      = upsX x2 x3 x4 * upsX x4 x5 x6 := by
    simp only [deltaX1f_p11, deltaX, deltaX, upsX]; ring
  have hD : 0 ≤ (-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) ^ 2
      - 4 * x4 * (0 - deltaX 0 x2 x3 x4 x5 x6) := by
    rw [hid]; nlinarith
  show deltaX (edge2FlatD_x1f_p11 0 x2 x3 x4 x5 x6) x2 x3 x4 x5 x6 = 0
  have hz : (0:ℝ) - deltaX (edge2FlatD_x1f_p11 0 x2 x3 x4 x5 x6) x2 x3 x4 x5 x6 = 0 := by
    rw [hquad (edge2FlatD_x1f_p11 0 x2 x3 x4 x5 x6)]
    exact quadRootPlus_works_p11 hx4 hD
  linarith

/-- lp_details.hl:383 `delta_x1_decreasing`. -/
theorem delta_x1_decreasing_p11 {x1 x2 x3 x4 x5 x6 x1' : ℝ} (hle : x1 ≤ x1')
    (hx4 : 0 ≤ x4) :
    deltaX1f_p11 x1' x2 x3 x4 x5 x6 ≤ deltaX1f_p11 x1 x2 x3 x4 x5 x6 := by
  have hid : deltaX1f_p11 x1 x2 x3 x4 x5 x6 - deltaX1f_p11 x1' x2 x3 x4 x5 x6
      = 2 * x4 * (x1' - x1) := by simp only [deltaX1f_p11]; ring
  have hpos : 0 ≤ deltaX1f_p11 x1 x2 x3 x4 x5 x6 - deltaX1f_p11 x1' x2 x3 x4 x5 x6 := by
    rw [hid]; nlinarith
  linarith

/-- lp_details.hl:447 `delta_x1_sym`. -/
theorem delta_x1_sym_p11 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX1f_p11 x1 x3 x2 x4 x6 x5 = deltaX1f_p11 x1 x2 x3 x4 x5 x6 ∧
    deltaX1f_p11 x1 x5 x6 x4 x2 x3 = deltaX1f_p11 x1 x2 x3 x4 x5 x6 := by
  constructor <;> simp only [deltaX1f_p11] <;> ring

/-! ### The IVT family and the square bijection -/

/-- lp_details.hl:403 `IVT_delta_x` (giant through
`IVT_edge2_flatD_x1`; DISCHARGES). -/
theorem IVT_delta_x_p11 {x1m x1M x2m x2M x3 x4 x5 x6 : ℝ}
    (hups1 : ∀ x2 : ℝ, x2m ≤ x2 ∧ x2 ≤ x2M → 0 < upsX x2 x3 x4)
    (hups2 : 0 < upsX x4 x5 x6) (hx4 : 0 < x4) (h1mM : x1m ≤ x1M)
    (h2mM : x2m ≤ x2M) (hroot : deltaX x1M x2M x3 x4 x5 x6 = 0)
    (hdec : ∀ x2 : ℝ, x2m ≤ x2 ∧ x2 ≤ x2M →
      deltaX1f_p11 x1m x2 x3 x4 x5 x6 < 0) :
    (∃ x2, x2m ≤ x2 ∧ x2 ≤ x2M ∧ deltaX x1m x2 x3 x4 x5 x6 = 0) ∨
    (∃ x1, x1m < x1 ∧ deltaX x1 x2m x3 x4 x5 x6 = 0) := by
  sorry

/-- lp_details.hl:458 `IVT_delta_x_3` (giant; DISCHARGES). -/
theorem IVT_delta_x_3_p11 {x1m x1M x2 x3m x3M x4 x5 x6 : ℝ}
    (hups1 : ∀ x3 : ℝ, x3m ≤ x3 ∧ x3 ≤ x3M → 0 < upsX x2 x3 x4)
    (hups2 : 0 < upsX x4 x5 x6) (hx4 : 0 < x4) (h1mM : x1m ≤ x1M)
    (h3mM : x3m ≤ x3M) (hroot : deltaX x1M x2 x3M x4 x5 x6 = 0)
    (hdec : ∀ x3 : ℝ, x3m ≤ x3 ∧ x3 ≤ x3M →
      deltaX1f_p11 x1m x2 x3 x4 x5 x6 < 0) :
    (∃ x3, x3m ≤ x3 ∧ x3 ≤ x3M ∧ deltaX x1m x2 x3 x4 x5 x6 = 0) ∨
    (∃ x1, x1m < x1 ∧ deltaX x1 x2 x3m x4 x5 x6 = 0) := by
  sorry

/-- lp_details.hl:492 `IVT_delta_x_5` (giant; DISCHARGES). -/
theorem IVT_delta_x_5_p11 {x1m x1M x2 x3 x4 x5m x5M x6 : ℝ}
    (hups1 : ∀ x5 : ℝ, x5m ≤ x5 ∧ x5 ≤ x5M → 0 < upsX x4 x5 x6)
    (hups2 : 0 < upsX x2 x3 x4) (hx4 : 0 < x4) (h1mM : x1m ≤ x1M)
    (h5mM : x5m ≤ x5M) (hroot : deltaX x1M x2 x3 x4 x5M x6 = 0)
    (hdec : ∀ x5 : ℝ, x5m ≤ x5 ∧ x5 ≤ x5M →
      deltaX1f_p11 x1m x2 x3 x4 x5 x6 < 0) :
    (∃ x5, x5m ≤ x5 ∧ x5 ≤ x5M ∧ deltaX x1m x2 x3 x4 x5 x6 = 0) ∨
    (∃ x1, x1m < x1 ∧ deltaX x1 x2 x3 x4 x5m x6 = 0) := by
  sorry

/-- lp_details.hl:523 `IVT_delta_x_6` (giant; DISCHARGES). -/
theorem IVT_delta_x_6_p11 {x1m x1M x2 x3 x4 x5 x6m x6M : ℝ}
    (hups1 : ∀ x6 : ℝ, x6m ≤ x6 ∧ x6 ≤ x6M → 0 < upsX x4 x5 x6)
    (hups2 : 0 < upsX x2 x3 x4) (hx4 : 0 < x4) (h1mM : x1m ≤ x1M)
    (h6mM : x6m ≤ x6M) (hroot : deltaX x1M x2 x3 x4 x5 x6M = 0)
    (hdec : ∀ x6 : ℝ, x6m ≤ x6 ∧ x6 ≤ x6M →
      deltaX1f_p11 x1m x2 x3 x4 x5 x6 < 0) :
    (∃ x6, x6m ≤ x6 ∧ x6 ≤ x6M ∧ deltaX x1m x2 x3 x4 x5 x6 = 0) ∨
    (∃ x1, x1m < x1 ∧ deltaX x1 x2 x3 x4 x5 x6m = 0) := by
  sorry

/-- lp_details.hl:554 `IVT_delta_x_full` (giant; DISCHARGES). -/
theorem IVT_delta_x_full_p11 {x1m x1M x2m x2M x3m x3M x4 x5m x5M x6m x6M : ℝ}
    (hx4 : 0 < x4)
    (hups1 : ∀ x2 x3 : ℝ, x2m ≤ x2 ∧ x2 ≤ x2M ∧ x3m ≤ x3 ∧ x3 ≤ x3M →
      0 < upsX x2 x3 x4)
    (hups2 : ∀ x5 x6 : ℝ, x5m ≤ x5 ∧ x5 ≤ x5M ∧ x6m ≤ x6 ∧ x6 ≤ x6M →
      0 < upsX x4 x5 x6)
    (h1 : x1m ≤ x1M) (h2 : x2m ≤ x2M) (h3 : x3m ≤ x3M) (h5 : x5m ≤ x5M)
    (h6 : x6m ≤ x6M)
    (hroot : deltaX x1M x2M x3M x4 x5M x6M = 0)
    (hdec : ∀ x2 x3 x5 x6 : ℝ, x2m ≤ x2 ∧ x2 ≤ x2M ∧ x3m ≤ x3 ∧ x3 ≤ x3M ∧
      x5m ≤ x5 ∧ x5 ≤ x5M ∧ x6m ≤ x6 ∧ x6 ≤ x6M →
      deltaX1f_p11 x1m x2 x3 x4 x5 x6 < 0) :
    (∃ x2 x3 x5 x6, x2m ≤ x2 ∧ x2 ≤ x2M ∧ x3m ≤ x3 ∧ x3 ≤ x3M ∧
        x5m ≤ x5 ∧ x5 ≤ x5M ∧ x6m ≤ x6 ∧ x6 ≤ x6M ∧
        deltaX x1m x2 x3 x4 x5 x6 = 0) ∨
    (∃ x1, x1m < x1 ∧ deltaX x1 x2m x3m x4 x5m x6m = 0) := by
  sorry

/-- lp_details.hl:662 `FORALL_BIJ_SQUARE`. -/
theorem FORALL_BIJ_SQUARE_p11 {P : ℝ → Prop} {ym yM : ℝ} (h1 : 0 ≤ ym)
    (h2 : 0 ≤ yM) :
    ((∀ x, ym * ym ≤ x ∧ x ≤ yM * yM → P x) ↔
      ∀ y, ym ≤ y ∧ y ≤ yM → P (y * y)) := by
  constructor
  · intro hP y hy
    obtain ⟨hy1, hy2⟩ := hy
    exact hP (y * y) ⟨by nlinarith, by nlinarith⟩
  · intro hP x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hx0 : 0 ≤ x := by nlinarith [sq_nonneg ym, hx1]
    have hy4 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    have e1 : ym ≤ Real.sqrt x := by
      have hle : Real.sqrt (ym * ym) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx1
      rwa [Real.sqrt_mul_self h1] at hle
    have e2 : Real.sqrt x ≤ yM := by
      have hle : Real.sqrt x ≤ Real.sqrt (yM * yM) := Real.sqrt_le_sqrt hx2
      rwa [Real.sqrt_mul_self h2] at hle
    have hv := hP (Real.sqrt x) ⟨e1, e2⟩
    have hx' : x = Real.sqrt x * Real.sqrt x := hy4.symm
    rw [hx']
    exact hv

/-- lp_details.hl:698 `EXISTS_BIJ_SQUARE`. -/
theorem EXISTS_BIJ_SQUARE_p11 {P : ℝ → Prop} {ym yM : ℝ} (h1 : 0 ≤ ym)
    (h2 : 0 ≤ yM) :
    ((∃ x, ym * ym ≤ x ∧ x ≤ yM * yM ∧ P x) ↔
      ∃ y, ym ≤ y ∧ y ≤ yM ∧ P (y * y)) := by
  constructor
  · rintro ⟨x, hx1, hx2, hxP⟩
    have hx0 : 0 ≤ x := by nlinarith [sq_nonneg ym, hx1]
    have hy4 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    refine ⟨Real.sqrt x, ?_, ?_, ?_⟩
    · have hle : Real.sqrt (ym * ym) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx1
      rwa [Real.sqrt_mul_self h1] at hle
    · have hle : Real.sqrt x ≤ Real.sqrt (yM * yM) := Real.sqrt_le_sqrt hx2
      rwa [Real.sqrt_mul_self h2] at hle
    · rw [hy4]
      exact hxP
  · rintro ⟨y, hy1, hy2, hyP⟩
    exact ⟨y * y, by nlinarith, by nlinarith, hyP⟩

/-- lp_details.hl:713 `IVT_delta_y_full` (giant through
`IVT_delta_x_full`; DISCHARGES). -/
theorem IVT_delta_y_full_p11 {y1m y1M y2m y2M y3m y3M y4 y5m y5M y6m y6M : ℝ}
    (hy4 : 0 < y4) (hy1m : 0 ≤ y1m) (hy2m : 0 ≤ y2m) (hy3m : 0 ≤ y3m)
    (hy5m : 0 ≤ y5m) (hy6m : 0 ≤ y6m)
    (hups1 : ∀ y2 y3 : ℝ, y2m ≤ y2 ∧ y2 ≤ y2M ∧ y3m ≤ y3 ∧ y3 ≤ y3M →
      0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hups2 : ∀ y5 y6 : ℝ, y5m ≤ y5 ∧ y5 ≤ y5M ∧ y6m ≤ y6 ∧ y6 ≤ y6M →
      0 < upsX (y4 * y4) (y5 * y5) (y6 * y6))
    (h1 : y1m ≤ y1M) (h2 : y2m ≤ y2M) (h3 : y3m ≤ y3M) (h5 : y5m ≤ y5M)
    (h6 : y6m ≤ y6M)
    (hroot : deltaY y1M y2M y3M y4 y5M y6M = 0)
    (hdec : ∀ y2 y3 y5 y6 : ℝ, y2m ≤ y2 ∧ y2 ≤ y2M ∧ y3m ≤ y3 ∧ y3 ≤ y3M ∧
      y5m ≤ y5 ∧ y5 ≤ y5M ∧ y6m ≤ y6 ∧ y6 ≤ y6M →
      yOfX (fun x1 x2 x3 x4 x5 x6 => deltaX1f_p11 x1 x2 x3 x4 x5 x6)
        y1m y2 y3 y4 y5 y6 < 0) :
    (∃ y2 y3 y5 y6, y2m ≤ y2 ∧ y2 ≤ y2M ∧ y3m ≤ y3 ∧ y3 ≤ y3M ∧
        y5m ≤ y5 ∧ y5 ≤ y5M ∧ y6m ≤ y6 ∧ y6 ≤ y6M ∧
        deltaY y1m y2 y3 y4 y5 y6 = 0) ∨
    (∃ y1, y1m < y1 ∧ deltaY y1 y2m y3m y4 y5m y6m = 0) := by
  sorry

/-! ### The WLOG lemmas and the two LP lemmas -/

/-- lp_details.hl:797 `REAL_WLOG_DS_LEMMA`. -/
theorem REAL_WLOG_DS_LEMMA_p11 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h23 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, P y1 y2 y3 y4 y5 y6 ↔ P y1 y3 y2 y4 y6 y5)
    (h56 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, P y1 y2 y3 y4 y5 y6 ↔ P y1 y5 y6 y4 y2 y3)
    (hmax : ∀ y1 y2 y3 y4 y5 y6 : ℝ, y3 ≤ y2 → y5 ≤ y2 → y6 ≤ y2 →
      P y1 y2 y3 y4 y5 y6) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, P y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6
  have hne : ({y2, y3, y5, y6} : Finset ℝ).Nonempty := ⟨y2, by simp⟩
  have ha1 : ({y2, y3, y5, y6} : Finset ℝ).max' hne ∈ {y2, y3, y5, y6} :=
    Finset.max'_mem _ hne
  have ha2 : ∀ x ∈ ({y2, y3, y5, y6} : Finset ℝ),
      x ≤ ({y2, y3, y5, y6} : Finset ℝ).max' hne := fun x hx => Finset.le_max' _ x hx
  rcases Finset.mem_insert.mp ha1 with heq | ha1
  · have b3 := ha2 y3 (by simp); rw [heq] at b3
    have b5 := ha2 y5 (by simp); rw [heq] at b5
    have b6 := ha2 y6 (by simp); rw [heq] at b6
    exact hmax y1 y2 y3 y4 y5 y6 b3 b5 b6
  rcases Finset.mem_insert.mp ha1 with heq | ha1
  · have b2 := ha2 y2 (by simp); rw [heq] at b2
    have b5 := ha2 y5 (by simp); rw [heq] at b5
    have b6 := ha2 y6 (by simp); rw [heq] at b6
    rw [← h23 y1 y3 y2 y4 y6 y5]
    exact hmax y1 y3 y2 y4 y6 y5 b2 b6 b5
  rcases Finset.mem_insert.mp ha1 with heq | ha1
  · have b2 := ha2 y2 (by simp); rw [heq] at b2
    have b3 := ha2 y3 (by simp); rw [heq] at b3
    have b6 := ha2 y6 (by simp); rw [heq] at b6
    rw [← h56 y1 y5 y6 y4 y2 y3]
    exact hmax y1 y5 y6 y4 y2 y3 b6 b2 b3
  · rcases Finset.mem_singleton.mp ha1 with heq
    have b2 := ha2 y2 (by simp); rw [heq] at b2
    have b3 := ha2 y3 (by simp); rw [heq] at b3
    have b5 := ha2 y5 (by simp); rw [heq] at b5
    rw [← h56 y1 y5 y6 y4 y2 y3, ← h23 y1 y6 y5 y4 y3 y2]
    exact hmax y1 y6 y5 y4 y3 y2 b5 b3 b2


/-- lp_details.hl:818 `WLOG_8673686234`: as stated in HOL the hypothesis
and conclusion coincide (the WLOG content is `REAL_WLOG_DS_LEMMA_p11`
consumption). -/
theorem WLOG_8673686234_p11 :
    (∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
        [(Real.sqrt 8, y1, 3.0), (2, y2, 2 * h0), (2, y3, 2 * h0),
         (Real.sqrt 8, y4, 4 * h0), (2, y5, 2 * h0), (2, y6, 2 * h0)]
        (y2 + y3 + y5 + y6 - 7.99 > 2.75 * (y1 - Real.sqrt 8) ∨
          deltaY y1 y2 y3 y4 y5 y6 < 0 ∨ y4 < y1)) →
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
        [(Real.sqrt 8, y1, 3.0), (2, y2, 2 * h0), (2, y3, 2 * h0),
         (Real.sqrt 8, y4, 4 * h0), (2, y5, 2 * h0), (2, y6, 2 * h0)]
        (y2 + y3 + y5 + y6 - 7.99 > 2.75 * (y1 - Real.sqrt 8) ∨
          deltaY y1 y2 y3 y4 y5 y6 < 0 ∨ y4 < y1) := fun h => h

/-- lp_details.hl:864 `LEMMA_8673686234` (giant; uses "6170936724",
"8673686234 a/b/c" through the WLOG + IVT kit; DISCHARGES). -/
theorem LEMMA_8673686234_p11 :
    (∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
        [(3, y1, 3), (2, y2, 2.52), (2, y3, 2.52), (Real.sqrt 8, y4, 4 * h0),
         (2, y5, 2.52), (2, y6, 2.52)]
        (yOfX (fun x1 x2 x3 x4 x5 x6 => deltaX1f_p11 x1 x2 x3 x4 x5 x6)
          y1 y2 y3 y4 y5 y6 < 0)) ∧
    (∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
        [(Real.sqrt 8, y1, 3.0), (2, y2, 2.07), (2, y3, 2.07),
         (Real.sqrt 8, y4, 4 * h0), (2, y5, 2.07), (2, y6, 2.07)]
        (y2 + y3 + y5 + y6 - 7.99 - 0.00385 * deltaY y1 y2 y3 y4 y5 y6 >
          2.75 * ((y1 + y4) / 2 - Real.sqrt 8))) ∧
    (∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
        [(Real.sqrt 8, y1, 3.0), (2.07, y2, 2 * h0), (2, y3, 2 * h0),
         (3.0, y4, 3.0), (2, y5, 2 * h0), (2, y6, 2 * h0)]
        (y2 + y3 + y5 + y6 - 7.99 > 2.75 * (y1 - Real.sqrt 8) ∨
          deltaY y1 y2 y3 y4 y5 y6 < 0)) ∧
    (∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
        [(Real.sqrt 8, y1, 3.0), (2.07, y2, 2 * h0), (2, y3, 2 * h0),
         (Real.sqrt 8, y4, 3.0), (2, y5, 2 * h0), (2, y6, 2 * h0)]
        (y2 + y3 + y5 + y6 - 7.99 > 2.75 * ((y1 + y4) / 2 - Real.sqrt 8) ∨
          y2 + y3 + y5 + y6 - 7.99 - 0.00385 * deltaY y1 y2 y3 y4 y5 y6 >
            2.75 * ((y1 + y4) / 2 - Real.sqrt 8) ∨
          deltaY y1 y2 y3 y4 y5 y6 < 0)) →
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
        [(Real.sqrt 8, y1, 3.0), (2, y2, 2 * h0), (2, y3, 2 * h0),
         (Real.sqrt 8, y4, 4 * h0), (2, y5, 2 * h0), (2, y6, 2 * h0)]
        (y2 + y3 + y5 + y6 - 7.99 > 2.75 * (y1 - Real.sqrt 8) ∨
          deltaY y1 y2 y3 y4 y5 y6 < 0 ∨ y4 < y1) := by
  sorry

/-- lp_details.hl:1052 `WLOG_5691615370` (giant: needs Terminal's
`REAL_WLOG_SQUARE2_LEMMA`, not in this corpus; DISCHARGES). -/
theorem WLOG_5691615370_p11 :
    (∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
        [(3.0, y1, 3.0), (2, y2, 2.52), (2, y3, 2.52), (3.0, y4, 3.0),
         (2, y5, 2.52), (2, y6, 2.52)]
        (deltaY y1 y2 y3 y4 y5 y6 < 0 ∨
          y2 + y3 + y5 + y6 > 8.472 ∨ y2 < y3 ∨ y2 < y5 ∨ y2 < y6 ∨
            y3 < y6)) →
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
        [(3.0, y1, 3.0), (2, y2, 2.52), (2, y3, 2.52), (3.0, y4, 3.0),
         (2, y5, 2.52), (2, y6, 2.52)]
        (deltaY y1 y2 y3 y4 y5 y6 < 0 ∨ y2 + y3 + y5 + y6 > 8.472) := by
  sorry

/-- lp_details.hl:1096 `LEMMA_5691615370` (giant; uses "5584033259",
"6170936724", "5691615370"; DISCHARGES). -/
theorem LEMMA_5691615370_p11 :
    (∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
        [(3, y1, 4 * h0), (2, y2, 2.472), (2, y3, 2.472), (3, y4, 4 * h0),
         (2, y5, 2.472), (2, y6, 2.472)]
        (y1 < 4 ∨ deltaY y1 y2 y3 y4 y5 y6 < 0)) ∧
    (∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
        [(3, y1, 3), (2, y2, 2.52), (2, y3, 2.52), (Real.sqrt 8, y4, 4 * h0),
         (2, y5, 2.52), (2, y6, 2.52)]
        (yOfX (fun x1 x2 x3 x4 x5 x6 => deltaX1f_p11 x1 x2 x3 x4 x5 x6)
          y1 y2 y3 y4 y5 y6 < 0)) ∧
    (∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
        [(3.0, y1, 3.0), (2, y2, 2.52), (2, y3, 2.52), (3.0, y4, 3.0),
         (2, y5, 2.52), (2, y6, 2.52)]
        (deltaY y1 y2 y3 y4 y5 y6 < 0 ∨
          y2 + y3 + y5 + y6 > 8.472 ∨ y2 < y3 ∨ y2 < y5 ∨ y2 < y6 ∨
            y3 < y6)) →
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
        [(3.0, y1, 4 * h0), (2, y2, 2.52), (2, y3, 2.52), (3.0, y4, 4 * h0),
         (2, y5, 2.52), (2, y6, 2.52)]
        (deltaY y1 y2 y3 y4 y5 y6 < 0 ∨ y2 + y3 + y5 + y6 > 8.472) := by
  sorry

/-! ### The `lindihpi` line and the numeric `atn (sqrt _)` bounds -/

/-- Mirror-of-PA21 (PackingAuto21 `mi_atn2_pos_x`/`mi_atn2_pos_y`,
HEAD b5f64641): the negative-second-argument clause of HOL
`Trigonometry1.ATN2_BREAKDOWN` (trig1.hl:341-353).  The PA21 templates
discharge the `delta_x4 < 0` arm of the merge_ineq `lindihpi` line
through the positive-y clause; the same-root `lp_details` item
`lindihpi_lt_small` (lp_details.hl:1272) lives in the `delta_x4 > 0`
quadrant, where the second `atn2` argument `-(delta_x4)` is NEGATIVE,
so the branch selection is swapped to this clause (valid for every
first argument, mirroring the all-`y` shape of `mi_atn2_pos_x`). -/
private theorem la11_atn2_neg_y {x y : ℝ} (hy : y < 0) :
    atn2 x y = -(Real.pi / 2) - Real.arctan (x / y) := by
  rw [atn2]
  by_cases h1 : |y| < x
  · rw [if_pos h1]
    have hx : 0 < x := by linarith [abs_nonneg y]
    have hxy : y / x < 0 := by
      have h2 : y / x = -((-y) / x) := by ring
      rw [h2]
      exact neg_lt_zero.mpr (div_pos (neg_pos.mpr hy) hx)
    have hinv := Real.arctan_inv_of_neg hxy
    rw [inv_div] at hinv
    linarith
  · rw [if_neg h1, if_neg (show ¬(0:ℝ) < y from by linarith), if_pos hy]

/-- lp_details.hl:1272 `lindihpi_lt_small` (quadrant analysis of `atn2`;
DISCHARGES).
BODY (atn2-merge follow-up wave): PA21 `mi_lindihpi_lt` template with
the atn2 branch swapped — `la11_atn2_neg_y` unfolds `dihXf` to
`-arctan(sqrt / -(deltaX4))`, then the same `strictMonoOn_tan` +
`tan_arctan` bridge, with the multiplication flip now on the POSITIVE
`deltaX4` (`div_lt_iff₀`). -/
theorem lindihpi_lt_small_p11 {u x1 x2 x3 x4 x5 x6 : ℝ}
    (habs : |u| < Real.pi / 2) (hx1 : 0 < x1)
    (hd4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6) :
    (dihXf x1 x2 x3 x4 x5 x6 < u ↔
      Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        < Real.tan u * deltaX4 x1 x2 x3 x4 x5 x6) := by
  have hdneg : -(deltaX4 x1 x2 x3 x4 x5 x6) < 0 := by linarith
  have hbreak : dihXf x1 x2 x3 x4 x5 x6
      = -(Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6))) := by
    show Real.pi / 2 + atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6))
      = -(Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6)))
    rw [la11_atn2_neg_y hdneg]
    ring
  have hu_mem : -u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_lt.mp habs], by linarith [abs_lt.mp habs]⟩
  have hmono : -(Real.tan u) < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        / -(deltaX4 x1 x2 x3 x4 x5 x6) ↔
      -u < Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6)) := by
    have h := Real.strictMonoOn_tan.lt_iff_lt hu_mem
      (Real.arctan_mem_Ioo (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6)))
    rwa [Real.tan_neg, Real.tan_arctan] at h
  have hbridge : Real.tan u * deltaX4 x1 x2 x3 x4 x5 x6
      = -(Real.tan u) * -(deltaX4 x1 x2 x3 x4 x5 x6) := by ring
  constructor
  · intro hlt
    rw [hbreak] at hlt
    have h3 := (lt_div_iff_of_neg hdneg).mp (hmono.mpr (by linarith))
    rwa [← hbridge] at h3
  · intro hR
    rw [hbreak]
    have hR' : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        < -(Real.tan u) * -(deltaX4 x1 x2 x3 x4 x5 x6) := by rwa [← hbridge]
    linarith [hmono.mp ((lt_div_iff_of_neg hdneg).mpr hR')]

/-- lp_details.hl:1296 `lindihpi_lt_y_small` (through
`lindihpi_lt_small_p11`; DISCHARGES).
BODY (atn2-merge follow-up wave): the x-space core at
`u = arctan (sqrt b)`, `x_i = y_i^2`, then `la11_sqrt_lt_sq` with
`(sqrt b)^2 = b` (`Real.sq_sqrt`); `deltaY`/`delta4Y`/`dihY` are the
x-space kit at squared lengths by definition, so the goal converts by
`show` after unfolding `x1DeltaY_p11`. -/
theorem lindihpi_lt_y_small_p11 {b y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1)
    (hb : 0 < b) (hd : 0 ≤ deltaY y1 y2 y3 y4 y5 y6)
    (hd4 : 0 < delta4Y y1 y2 y3 y4 y5 y6) :
    (4 * x1DeltaY_p11 y1 y2 y3 y4 y5 y6
        < b * delta4SquaredY_p11 y1 y2 y3 y4 y5 y6 ↔
      dihY y1 y2 y3 y4 y5 y6 < Real.arctan (Real.sqrt b)) := by
  have hy1sq : 0 < y1 * y1 := by positivity
  have hA : 4 * x1DeltaY_p11 y1 y2 y3 y4 y5 y6
      = 4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3)
          (y4 * y4) (y5 * y5) (y6 * y6) := by
    simp only [x1DeltaY_p11]; ring
  rw [hA]
  show 4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
      (y5 * y5) (y6 * y6)
      < b * (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
          (y6 * y6) ^ 2) ↔
    dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      < Real.arctan (Real.sqrt b)
  have hb2 : b * (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
        (y6 * y6) ^ 2)
      = (Real.sqrt b * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
          (y5 * y5) (y6 * y6)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb.le]
  have hA0 : 0 ≤ 4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3)
      (y4 * y4) (y5 * y5) (y6 * y6) :=
    mul_nonneg (mul_nonneg (by positivity) hy1sq.le) hd
  have hB0 : 0 < Real.sqrt b * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3)
      (y4 * y4) (y5 * y5) (y6 * y6) :=
    mul_pos (Real.sqrt_pos.mpr hb) hd4
  have hcore := lindihpi_lt_small_p11 (u := Real.arctan (Real.sqrt b))
    (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x4 := y4 * y4)
    (x5 := y5 * y5) (x6 := y6 * y6)
    (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan (Real.sqrt b),
      Real.arctan_lt_pi_div_two (Real.sqrt b)⟩) hy1sq hd4
  rw [Real.tan_arctan] at hcore
  rw [hb2, ← Real.sqrt_lt' hB0]
  exact hcore.symm

/-- lp_details.hl:1348 `dih_y_imp_delta_y_nz`. -/
theorem dih_y_imp_delta_y_nz_p11 {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1)
    (hpi : dihY y1 y2 y3 y4 y5 y6 < Real.pi)
    (hd4 : delta4Y y1 y2 y3 y4 y5 y6 < 0) :
    deltaY y1 y2 y3 y4 y5 y6 ≠ 0 := by
  intro h0
  -- BODY-FIX (atn2-merge wave 3): the old set `[deltaY_p11, deltaXf_p11,
  -- delta4Y_p11, deltaX4f_p11]` unfolded the y-space twins and stopped at
  -- the plain kit names, keeping `h0`/`hd4` in `deltaXf`/`deltaX4f`
  -- spelling.  With the aliases deleted we stop at the canonical
  -- `deltaX`/`deltaX4` spellings instead (NOT unfolded) — same rewrite
  -- shape, now matching the canonical `dihXf` body below; `yOfX` is
  -- included because canonical `delta4Y` routes through `yOfX`
  -- (`yOfX deltaX4 …` → `deltaX4 (y1*y1) …`), which the old inline body
  -- did not.
  simp only [deltaY, delta4Y, yOfX] at h0 hd4
  simp only [dihY, dihXf] at hpi
  have hsqrt : Real.sqrt
      ((4:ℝ) * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (y4 * y4) (y5 * y5) (y6 * y6)) = 0 := by
    simp only [h0, mul_zero, Real.sqrt_zero]
  have harg : atn2 (Real.sqrt
      ((4:ℝ) * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (y4 * y4) (y5 * y5) (y6 * y6)))
      (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
        (y6 * y6))) = Real.pi / 2 := by
    simp only [atn2, hsqrt]
    simp [hd4]
  rw [harg] at hpi
  linarith

/-! ### The numeric `atn (sqrt _)` bounds

The HOL proofs are `Flyspeck_constants.calc` interval evaluations; the
discharge route is the PA25 zero-certificate-chain kit (PackingAuto25
`c2089`/`c1946`, HEAD 239e9c53): the complement identity
`arctan x + arctan (x⁻¹) = π/2` and the polynomial Taylor envelopes for
`arctan` on `[0,∞)` (FTC at 0), evaluated at RATIONAL squeeze points,
with the only transcendental anchor being Mathlib's own `π` bounds
(`pi_gt_d20`/`pi_lt_d6`).  The five private lemmas below are verbatim
mirrors of the PA25 private kit (docstring-documented; PA25 keeps them
`private`, so they cannot be imported) plus one tan-addition split
`arctan t = π/4 + arctan ((t-1)/(t+1))` for the two items whose
squeeze point sits above 1 after complementing. -/

/-- Mirror-of-PA25 (`p25_arctan_add_arctan_inv`): complement identity
`arctan x + arctan x⁻¹ = π/2` (`0 < x`). -/
private theorem la11_arctan_add_arctan_inv (x : ℝ) (hx : 0 < x) :
    Real.arctan x + Real.arctan (x⁻¹) = Real.pi / 2 := by
  have hpos1 : (0:ℝ) < Real.arctan x := by
    have h := Real.arctan_lt_arctan_iff.2 hx
    rwa [Real.arctan_zero] at h
  have hpos2 : (0:ℝ) < Real.arctan (x⁻¹) := by
    have h := Real.arctan_lt_arctan_iff.2 (inv_pos.2 hx)
    rwa [Real.arctan_zero] at h
  have hcos : Real.cos (Real.arctan x + Real.arctan (x⁻¹)) = 0 := by
    rw [Real.cos_add]
    have e1 : Real.sin (Real.arctan x) * Real.sin (Real.arctan (x⁻¹))
        = Real.cos (Real.arctan x) * Real.cos (Real.arctan (x⁻¹)) := by
      rw [Real.sin_arctan, Real.sin_arctan, Real.cos_arctan, Real.cos_arctan]
      field_simp
    linarith
  have hrange1 : Real.arctan x + Real.arctan (x⁻¹) ∈ Icc (0:ℝ) Real.pi :=
    ⟨le_of_lt (by linarith),
      by linarith [Real.arctan_lt_pi_div_two x, Real.arctan_lt_pi_div_two (x⁻¹),
        Real.pi_pos]⟩
  have hrange2 : (Real.pi / 2 : ℝ) ∈ Icc (0:ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have heq := Real.strictAntiOn_cos.injOn hrange1 hrange2
    (by rw [Real.cos_pi_div_two]; exact hcos)
  linarith

/-- Mirror-of-PA25 (`p25_arctan_ge_taylor6`): Taylor lower envelope
`arctan t ≥ t - t³/3 + t⁵/5 - t⁷/7 + t⁹/9 - t¹¹/11` on `[0,∞)` (the
derivative error `u¹²/(1+u²) ≥ 0`, FTC at 0). -/
private theorem la11_arctan_ge_taylor6 (t : ℝ) (ht : 0 ≤ t) :
    t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11 ≤ Real.arctan t := by
  have h3 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 3).div_const 3
  have h5 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 5 / 5) (u ^ 4) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 5).div_const 5
  have h7 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 7 / 7) (u ^ 6) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 7).div_const 7
  have h9 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 9 / 9) (u ^ 8) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 9).div_const 9
  have h11 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 11 / 11) (u ^ 10) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 11).div_const 11
  have hpoly : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7
      + v ^ 9 / 9 - v ^ 11 / 11) (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10) u := by
    intro u
    have s1 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3) (1 - u ^ 2) u :=
      (hasDerivAt_id u).sub (h3 u)
    have s2 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5)
        (1 - u ^ 2 + u ^ 4) u := s1.add (h5 u)
    have s3 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7)
        (1 - u ^ 2 + u ^ 4 - u ^ 6) u := s2.sub (h7 u)
    have s4 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7
        + v ^ 9 / 9) (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8) u := s3.add (h9 u)
    exact s4.sub (h11 u)
  have hf' : deriv (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11))
      = fun u => u ^ 12 / (1 + u ^ 2) := by
    funext u
    have hd : HasDerivAt (fun v : ℝ => Real.arctan v
        - (v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7 + v ^ 9 / 9 - v ^ 11 / 11))
        (1 / (1 + u ^ 2) - (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10)) u :=
      HasDerivAt.sub (Real.hasDerivAt_arctan u) (hpoly u)
    rw [hd.deriv]
    field_simp
    ring
  have hdiff : ∀ x ∈ uIcc (0:ℝ) t, DifferentiableAt ℝ (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11)) x := by
    intro x _
    have hp : DifferentiableAt ℝ (fun u : ℝ =>
        u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11) x := by fun_prop
    exact DifferentiableAt.sub (Real.differentiableAt_arctan x) hp
  have hcont : Continuous (fun u : ℝ => u ^ 12 / (1 + u ^ 2)) := by
    have hnum : Continuous (fun u : ℝ => u ^ 12) := by fun_prop
    have hden : Continuous (fun u : ℝ => 1 + u ^ 2) := by fun_prop
    exact Continuous.div hnum hden (fun u => ne_of_gt (by positivity : (0:ℝ) < 1 + u ^ 2))
  have hftc := intervalIntegral.integral_deriv_eq_sub'
    (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11)) hf' hdiff
    hcont.continuousOn
  have hint : ∫ y in (0:ℝ)..t, y ^ 12 / (1 + y ^ 2)
      = Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11) := by
    have hzero : (fun u => Real.arctan u
        - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11)) (0:ℝ) = 0 := by
      simp [Real.arctan_zero]
    simpa [hzero] using hftc
  have hnonneg : (0:ℝ) ≤ ∫ y in (0:ℝ)..t, y ^ 12 / (1 + y ^ 2) :=
    intervalIntegral.integral_nonneg ht
      (fun y (hy : y ∈ Icc (0:ℝ) t) => div_nonneg (pow_nonneg hy.1 12) (by positivity))
  linarith

/-- Mirror-of-PA25 (`p25_arctan_le_taylor5`): Taylor upper envelope
`arctan t ≤ t - t³/3 + t⁵/5 - t⁷/7 + t⁹/9` on `[0,∞)` (the derivative
error `-u¹⁰/(1+u²) ≤ 0`, FTC at 0). -/
private theorem la11_arctan_le_taylor5 (t : ℝ) (ht : 0 ≤ t) :
    Real.arctan t ≤ t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 := by
  have h3 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 3).div_const 3
  have h5 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 5 / 5) (u ^ 4) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 5).div_const 5
  have h7 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 7 / 7) (u ^ 6) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 7).div_const 7
  have h9 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 9 / 9) (u ^ 8) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 9).div_const 9
  have hpoly : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7
      + v ^ 9 / 9) (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8) u := by
    intro u
    have s1 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3) (1 - u ^ 2) u :=
      (hasDerivAt_id u).sub (h3 u)
    have s2 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5)
        (1 - u ^ 2 + u ^ 4) u := s1.add (h5 u)
    have s3 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7)
        (1 - u ^ 2 + u ^ 4 - u ^ 6) u := s2.sub (h7 u)
    exact s3.add (h9 u)
  have hf' : deriv (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9))
      = fun u => -(u ^ 10 / (1 + u ^ 2)) := by
    funext u
    have hd : HasDerivAt (fun v : ℝ => Real.arctan v
        - (v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7 + v ^ 9 / 9))
        (1 / (1 + u ^ 2) - (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8)) u :=
      HasDerivAt.sub (Real.hasDerivAt_arctan u) (hpoly u)
    rw [hd.deriv]
    field_simp
    ring
  have hdiff : ∀ x ∈ uIcc (0:ℝ) t, DifferentiableAt ℝ (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9)) x := by
    intro x _
    have hp : DifferentiableAt ℝ (fun u : ℝ =>
        u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9) x := by fun_prop
    exact DifferentiableAt.sub (Real.differentiableAt_arctan x) hp
  have hcont : Continuous (fun u : ℝ => -(u ^ 10 / (1 + u ^ 2))) := by
    have hnum : Continuous (fun u : ℝ => u ^ 10) := by fun_prop
    have hden : Continuous (fun u : ℝ => 1 + u ^ 2) := by fun_prop
    exact (Continuous.div hnum hden (fun u => ne_of_gt (by positivity : (0:ℝ) < 1 + u ^ 2))).neg
  have hftc := intervalIntegral.integral_deriv_eq_sub'
    (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9)) hf' hdiff hcont.continuousOn
  have hint : ∫ y in (0:ℝ)..t, -(y ^ 10 / (1 + y ^ 2))
      = Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9) := by
    have hzero : (fun u => Real.arctan u
        - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9)) (0:ℝ) = 0 := by
      simp [Real.arctan_zero]
    simpa [hzero] using hftc
  have hpos : (0:ℝ) ≤ ∫ y in (0:ℝ)..t, y ^ 10 / (1 + y ^ 2) :=
    intervalIntegral.integral_nonneg ht
      (fun y (hy : y ∈ Icc (0:ℝ) t) => div_nonneg (pow_nonneg hy.1 10) (by positivity))
  have hneg : (∫ y in (0:ℝ)..t, -(y ^ 10 / (1 + y ^ 2))) ≤ 0 := by
    have hne : (∫ y in (0:ℝ)..t, -(y ^ 10 / (1 + y ^ 2)))
        = -(∫ y in (0:ℝ)..t, y ^ 10 / (1 + y ^ 2)) :=
      intervalIntegral.integral_neg (f := fun y : ℝ => y ^ 10 / (1 + y ^ 2))
    linarith [hne, hpos]
  linarith

/-- Tan-addition split `arctan t = π/4 + arctan ((t-1)/(t+1))`
(`0 < t`), through Mathlib `Real.arctan_add` at `(1, w)`.  Used where
the complement point `x⁻¹` exceeds 1 (`atn_sqrt_1914`,
`atn_sqrt_833`), where the Taylor envelopes decay too slowly. -/
private theorem la11_arctan_eq_pi4_add {t : ℝ} (ht : 0 < t) :
    Real.arctan t = Real.pi / 4 + Real.arctan ((t - 1) / (t + 1)) := by
  have htp1 : 0 < t + 1 := by linarith
  have hwlt : (t - 1) / (t + 1) < 1 := by
    rw [div_lt_iff₀ htp1]; linarith
  have h := Real.arctan_add (x := (1:ℝ)) (y := (t - 1) / (t + 1)) (by linarith)
  rw [Real.arctan_one] at h
  have heq : (1 + (t - 1) / (t + 1)) / (1 - 1 * ((t - 1) / (t + 1))) = t := by
    field_simp; ring
  rw [heq] at h
  exact h.symm

/-- lp_details.hl:1367 `atn_sqrt_39609` (HOL: `Flyspeck_constants.calc`
interval evaluation; needs an interval tactic; DISCHARGES).
BODY: zero-certificate-chain route (mirror of PA25 `c2089`): complement
identity + six-term Taylor lower envelope at the rational squeeze point
`r = 502461/10⁷ ≤ (√396.09)⁻¹`; `π` anchor `pi_gt_d20` (the true
margin is ~2.2e-7, so the 6-digit `pi_gt_d6` is NOT enough here). -/
theorem atn_sqrt_39609_p11 :
    (1.621:ℝ) < Real.pi - Real.arctan (Real.sqrt 396.09) := by
  have hcomp := la11_arctan_add_arctan_inv (Real.sqrt 396.09) (by positivity)
  have hz : (502461 / 10000000:ℝ) ≤ (Real.sqrt 396.09)⁻¹ := by
    have h1 : Real.sqrt 396.09 ≤ (10000000 / 502461:ℝ) :=
      (Real.sqrt_le_sqrt (by norm_num : (396.09:ℝ) ≤ (10000000 / 502461) ^ 2)).trans
        (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10000000 / 502461)).le
    have h2 := (inv_le_inv₀ (by positivity : (0:ℝ) < 10000000 / 502461)
      (by positivity)).2 h1
    rwa [inv_div] at h2
  have hmono := Real.arctan_le_arctan_iff.mpr hz
  have hlow := la11_arctan_ge_taylor6 (502461 / 10000000:ℝ) (by positivity)
  have hV : (0.0502037:ℝ) ≤ (502461 / 10000000:ℝ) - (502461 / 10000000:ℝ) ^ 3 / 3
      + (502461 / 10000000:ℝ) ^ 5 / 5 - (502461 / 10000000:ℝ) ^ 7 / 7
      + (502461 / 10000000:ℝ) ^ 9 / 9 - (502461 / 10000000:ℝ) ^ 11 / 11 := by
    norm_num
  have h1 : Real.arctan (Real.sqrt 396.09)
      = Real.pi / 2 - Real.arctan ((Real.sqrt 396.09)⁻¹) := by linarith
  rw [h1]
  linarith [hmono, hlow, hV, Real.pi_gt_d20]

/-- lp_details.hl:1375 `atn_sqrt_3418` (DISCHARGES).
BODY: complement identity + Taylor lower envelope at
`r = 67612/125000 ≤ (√3.418)⁻¹`, `π < 3.141593`. -/
theorem atn_sqrt_3418_p11 :
    Real.arctan (Real.sqrt 3.418) < (2.15:ℝ) / 2 := by
  have hcomp := la11_arctan_add_arctan_inv (Real.sqrt 3.418) (by positivity)
  have hz : (67612 / 125000:ℝ) ≤ (Real.sqrt 3.418)⁻¹ := by
    have h1 : Real.sqrt 3.418 ≤ (125000 / 67612:ℝ) :=
      (Real.sqrt_le_sqrt (by norm_num : (3.418:ℝ) ≤ (125000 / 67612) ^ 2)).trans
        (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 125000 / 67612)).le
    have h2 := (inv_le_inv₀ (by positivity : (0:ℝ) < 125000 / 67612)
      (by positivity)).2 h1
    rwa [inv_div] at h2
  have hmono := Real.arctan_le_arctan_iff.mpr hz
  have hlow := la11_arctan_ge_taylor6 (67612 / 125000:ℝ) (by positivity)
  have hV : (0.495804:ℝ) ≤ (67612 / 125000:ℝ) - (67612 / 125000:ℝ) ^ 3 / 3
      + (67612 / 125000:ℝ) ^ 5 / 5 - (67612 / 125000:ℝ) ^ 7 / 7
      + (67612 / 125000:ℝ) ^ 9 / 9 - (67612 / 125000:ℝ) ^ 11 / 11 := by
    norm_num
  have h1 : Real.arctan (Real.sqrt 3.418)
      = Real.pi / 2 - Real.arctan ((Real.sqrt 3.418)⁻¹) := by linarith
  rw [h1]
  linarith [hmono, hlow, hV, Real.pi_lt_d6]

/-- lp_details.hl:1383 `atn_sqrt_38` (DISCHARGES).
BODY: complement identity + Taylor lower envelope at
`r = 811107/5000000 ≤ (√38)⁻¹`, `π < 3.141593`. -/
theorem atn_sqrt_38_p11 : Real.arctan (Real.sqrt 38.0) < (1.41:ℝ) := by
  have hcomp := la11_arctan_add_arctan_inv (Real.sqrt 38.0) (by positivity)
  have hz : (811107 / 5000000:ℝ) ≤ (Real.sqrt 38.0)⁻¹ := by
    have h1 : Real.sqrt 38.0 ≤ (5000000 / 811107:ℝ) :=
      (Real.sqrt_le_sqrt (by norm_num : (38.0:ℝ) ≤ (5000000 / 811107) ^ 2)).trans
        (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5000000 / 811107)).le
    have h2 := (inv_le_inv₀ (by positivity : (0:ℝ) < 5000000 / 811107)
      (by positivity)).2 h1
    rwa [inv_div] at h2
  have hmono := Real.arctan_le_arctan_iff.mpr hz
  have hlow := la11_arctan_ge_taylor6 (811107 / 5000000:ℝ) (by positivity)
  have hV : (0.16082:ℝ) ≤ (811107 / 5000000:ℝ) - (811107 / 5000000:ℝ) ^ 3 / 3
      + (811107 / 5000000:ℝ) ^ 5 / 5 - (811107 / 5000000:ℝ) ^ 7 / 7
      + (811107 / 5000000:ℝ) ^ 9 / 9 - (811107 / 5000000:ℝ) ^ 11 / 11 := by
    norm_num
  have h1 : Real.arctan (Real.sqrt 38.0)
      = Real.pi / 2 - Real.arctan ((Real.sqrt 38.0)⁻¹) := by linarith
  rw [h1]
  linarith [hmono, hlow, hV, Real.pi_lt_d6]

/-- lp_details.hl:1391 `atn_sqrt_405` (DISCHARGES).
BODY: complement identity + Taylor lower envelope at
`r = 4969/10⁴ ≤ (√4.05)⁻¹`, `π < 3.141593`. -/
theorem atn_sqrt_405_p11 : Real.arctan (Real.sqrt 4.05) < (1.11:ℝ) := by
  have hcomp := la11_arctan_add_arctan_inv (Real.sqrt 4.05) (by positivity)
  have hz : (4969 / 10000:ℝ) ≤ (Real.sqrt 4.05)⁻¹ := by
    have h1 : Real.sqrt 4.05 ≤ (10000 / 4969:ℝ) :=
      (Real.sqrt_le_sqrt (by norm_num : (4.05:ℝ) ≤ (10000 / 4969) ^ 2)).trans
        (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10000 / 4969)).le
    have h2 := (inv_le_inv₀ (by positivity : (0:ℝ) < 10000 / 4969)
      (by positivity)).2 h1
    rwa [inv_div] at h2
  have hmono := Real.arctan_le_arctan_iff.mpr hz
  have hlow := la11_arctan_ge_taylor6 (4969 / 10000:ℝ) (by positivity)
  have hV : (0.46115:ℝ) ≤ (4969 / 10000:ℝ) - (4969 / 10000:ℝ) ^ 3 / 3
      + (4969 / 10000:ℝ) ^ 5 / 5 - (4969 / 10000:ℝ) ^ 7 / 7
      + (4969 / 10000:ℝ) ^ 9 / 9 - (4969 / 10000:ℝ) ^ 11 / 11 := by
    norm_num
  have h1 : Real.arctan (Real.sqrt 4.05)
      = Real.pi / 2 - Real.arctan ((Real.sqrt 4.05)⁻¹) := by linarith
  rw [h1]
  linarith [hmono, hlow, hV, Real.pi_lt_d6]

/-- lp_details.hl:1399 `atn_sqrt_29` (DISCHARGES).
BODY: complement identity + Taylor lower envelope at
`r = 367/625 ≤ (√2.9)⁻¹`, `π < 3.141593`. -/
theorem atn_sqrt_29_p11 : Real.arctan (Real.sqrt 2.9) < (1.04:ℝ) := by
  have hcomp := la11_arctan_add_arctan_inv (Real.sqrt 2.9) (by positivity)
  have hz : (367 / 625:ℝ) ≤ (Real.sqrt 2.9)⁻¹ := by
    have h1 : Real.sqrt 2.9 ≤ (625 / 367:ℝ) :=
      (Real.sqrt_le_sqrt (by norm_num : (2.9:ℝ) ≤ (625 / 367) ^ 2)).trans
        (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 625 / 367)).le
    have h2 := (inv_le_inv₀ (by positivity : (0:ℝ) < 625 / 367)
      (by positivity)).2 h1
    rwa [inv_div] at h2
  have hmono := Real.arctan_le_arctan_iff.mpr hz
  have hlow := la11_arctan_ge_taylor6 (367 / 625:ℝ) (by positivity)
  have hV : (0.5308945:ℝ) ≤ (367 / 625:ℝ) - (367 / 625:ℝ) ^ 3 / 3
      + (367 / 625:ℝ) ^ 5 / 5 - (367 / 625:ℝ) ^ 7 / 7
      + (367 / 625:ℝ) ^ 9 / 9 - (367 / 625:ℝ) ^ 11 / 11 := by
    norm_num
  have h1 : Real.arctan (Real.sqrt 2.9)
      = Real.pi / 2 - Real.arctan ((Real.sqrt 2.9)⁻¹) := by linarith
  rw [h1]
  linarith [hmono, hlow, hV, Real.pi_lt_d6]

/-- lp_details.hl:1407 `atn_sqrt_1914` (DISCHARGES).
BODY: the complement point `(√1.914)⁻¹ > 1`, where the envelopes decay
too slowly, so use the `π/4` split `la11_arctan_eq_pi4_add` with
`w = (t-1)/(t+1) ≤ 767/4767` and the five-term Taylor UPPER envelope at
that rational point, `π < 3.141593`. -/
theorem atn_sqrt_1914_p11 : Real.arctan (Real.sqrt 1.914) < (0.945:ℝ) := by
  have ht : 0 < Real.sqrt 1.914 := by positivity
  have ht1 : Real.sqrt 1.914 ≤ (2767 / 2000:ℝ) :=
    (Real.sqrt_le_sqrt (by norm_num : (1.914:ℝ) ≤ (2767 / 2000) ^ 2)).trans
      (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2767 / 2000)).le
  have hw : (Real.sqrt 1.914 - 1) / (Real.sqrt 1.914 + 1) ≤ 767 / 4767 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [ht1]
  have hmono := Real.arctan_le_arctan_iff.mpr hw
  have hupp := la11_arctan_le_taylor5 (767 / 4767:ℝ) (by positivity)
  have hV : (767 / 4767:ℝ) - (767 / 4767:ℝ) ^ 3 / 3 + (767 / 4767:ℝ) ^ 5 / 5
      - (767 / 4767:ℝ) ^ 7 / 7 + (767 / 4767:ℝ) ^ 9 / 9 ≤ (0.159532:ℝ) := by
    norm_num
  rw [la11_arctan_eq_pi4_add ht]
  linarith [hmono, hupp, hV, Real.pi_lt_d6]

/-- lp_details.hl:1415 `atn_sqrt_68158` (DISCHARGES).
BODY: complement identity + Taylor lower envelope at
`r = 30643/80000 ≤ (√6.8158)⁻¹`, `π < 3.141593`. -/
theorem atn_sqrt_68158_p11 : Real.arctan (Real.sqrt 6.8158) < (1.205:ℝ) := by
  have hcomp := la11_arctan_add_arctan_inv (Real.sqrt 6.8158) (by positivity)
  have hz : (30643 / 80000:ℝ) ≤ (Real.sqrt 6.8158)⁻¹ := by
    have h1 : Real.sqrt 6.8158 ≤ (80000 / 30643:ℝ) :=
      (Real.sqrt_le_sqrt (by norm_num : (6.8158:ℝ) ≤ (80000 / 30643) ^ 2)).trans
        (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 80000 / 30643)).le
    have h2 := (inv_le_inv₀ (by positivity : (0:ℝ) < 80000 / 30643)
      (by positivity)).2 h1
    rwa [inv_div] at h2
  have hmono := Real.arctan_le_arctan_iff.mpr hz
  have hlow := la11_arctan_ge_taylor6 (30643 / 80000:ℝ) (by positivity)
  have hV : (0.365798:ℝ) ≤ (30643 / 80000:ℝ) - (30643 / 80000:ℝ) ^ 3 / 3
      + (30643 / 80000:ℝ) ^ 5 / 5 - (30643 / 80000:ℝ) ^ 7 / 7
      + (30643 / 80000:ℝ) ^ 9 / 9 - (30643 / 80000:ℝ) ^ 11 / 11 := by
    norm_num
  have h1 : Real.arctan (Real.sqrt 6.8158)
      = Real.pi / 2 - Real.arctan ((Real.sqrt 6.8158)⁻¹) := by linarith
  rw [h1]
  linarith [hmono, hlow, hV, Real.pi_lt_d6]

/-- lp_details.hl:1423 `atn_sqrt_833` (DISCHARGES).
BODY: `√0.833 < 1`, so the complement point exceeds 1; use the `π/4`
split `la11_arctan_eq_pi4_add`: `arctan √0.833 = π/4 + arctan w` with
`w = (t-1)/(t+1) ≤ -87/1913`, bounded through `arctan_neg` and the
six-term Taylor lower envelope at `87/1913`, `π < 3.141593`. -/
theorem atn_sqrt_833_p11 : Real.arctan (Real.sqrt 0.833) < (0.74:ℝ) := by
  have ht : 0 < Real.sqrt 0.833 := by positivity
  have ht1 : Real.sqrt 0.833 ≤ 913 / 1000 :=
    (Real.sqrt_le_sqrt (by norm_num : (0.833:ℝ) ≤ (913 / 1000) ^ 2)).trans
      (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 913 / 1000)).le
  have hw : 87 / 1913 ≤ (1 - Real.sqrt 0.833) / (1 + Real.sqrt 0.833) := by
    rw [le_div_iff₀ (by linarith)]
    field_simp; linarith [ht1]
  have hmono := Real.arctan_le_arctan_iff.mpr hw
  have hlow := la11_arctan_ge_taylor6 (87 / 1913:ℝ) (by positivity)
  have hV : (0.045446:ℝ) ≤ (87 / 1913:ℝ) - (87 / 1913:ℝ) ^ 3 / 3
      + (87 / 1913:ℝ) ^ 5 / 5 - (87 / 1913:ℝ) ^ 7 / 7
      + (87 / 1913:ℝ) ^ 9 / 9 - (87 / 1913:ℝ) ^ 11 / 11 := by
    norm_num
  have hneg : Real.arctan ((Real.sqrt 0.833 - 1) / (Real.sqrt 0.833 + 1))
      ≤ -(0.045446:ℝ) := by
    have hsplit : (Real.sqrt 0.833 - 1) / (Real.sqrt 0.833 + 1)
        = -((1 - Real.sqrt 0.833) / (1 + Real.sqrt 0.833)) := by ring
    rw [hsplit, Real.arctan_neg]
    linarith [hmono, hlow, hV]
  rw [la11_arctan_eq_pi4_add ht]
  linarith [hneg, Real.pi_lt_d6]

/-! ### The quad registry statements -/

/-- lp_details.hl:1431 `quad_4240815464_a` (registry giant through
`quad_nonlinear_v10` conjuncts "6184614449".."2608321088x"; DISCHARGES). -/
theorem quad_4240815464_a_p11 {Q : Fin 17 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (hQ : quadNonlinearV10 Q) :
    ∀ y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ,
      ineq_p11 (dartStd4_p11 y1 y2 y3 y4 y5 y6 y7 y8 y9)
        (tauq_p11 y1 y2 y3 y4 y5 y6 y7 y8 y9 < 0.206 ∨
          y2 + y3 < y4 ∨
          tauq_p11 y1 y2 y3 y4 y5 y6 y7 y8 y9
              + 0.7573 * dihY y1 y2 y3 y4 y5 y6 - 1.433 > 0.0 ∨
          deltaY y1 y2 y3 y4 y5 y6 < 0) := by
  sorry

/-- lp_details.hl:1548 `quad_3862621143_revised_wlog` (registry giant;
DISCHARGES). -/
theorem quad_3862621143_revised_wlog_p11
    {Q : Fin 17 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (hQ : quadNonlinearV10 Q) :
    ∀ y0 y1 y2 y3 y5 y6 y7 y8 y9 : ℝ,
      ineq_p11
        [(3.01, y0, 4 * h0), (2.0, y1, 2 * h0), (2.0, y2, 2 * h0),
         (2.0, y3, 2 * h0), (2.0, y5, 2 * h0), (2.0, y6, 2 * h0),
         (2.0, y7, 2 * h0), (2.0, y8, 2 * h0), (2.0, y9, 2 * h0)]
        (taum y1 y2 y7 y9 y0 y6 + taum y1 y3 y7 y8 y0 y5 < 0.206 ∨
          taum y1 y2 y7 y9 y0 y6 + taum y1 y3 y7 y8 y0 y5
              - 0.453 * (dihY y1 y2 y7 y9 y0 y6 +
                dihY y1 y3 y7 y8 y0 y5) + 0.777 > 0.0 ∨
          deltaY y1 y2 y7 y9 y0 y6 < 0 ∨
          deltaY y1 y3 y7 y8 y0 y5 < 0 ∨
          dihY y1 y3 y7 y8 y0 y5 < dihY y1 y2 y7 y9 y0 y6) := by
  sorry

/-- lp_details.hl:1732 `quad_3862621143_revised` (registry giant through
the wlog + `taum_sym2`/`dih_y_sym`; DISCHARGES). -/
theorem quad_3862621143_revised_p11
    {Q : Fin 17 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (hQ : quadNonlinearV10 Q) :
    ∀ y0 y1 y2 y3 y5 y6 y7 y8 y9 : ℝ,
      ineq_p11
        [(3.01, y0, 4 * h0), (2.0, y1, 2 * h0), (2.0, y2, 2 * h0),
         (2.0, y3, 2 * h0), (2.0, y5, 2 * h0), (2.0, y6, 2 * h0),
         (2.0, y7, 2 * h0), (2.0, y8, 2 * h0), (2.0, y9, 2 * h0)]
        (taum y1 y2 y7 y9 y0 y6 + taum y1 y3 y7 y8 y0 y5 < 0.206 ∨
          taum y1 y2 y7 y9 y0 y6 + taum y1 y3 y7 y8 y0 y5
              - 0.453 * (dihY y1 y2 y7 y9 y0 y6 +
                dihY y1 y3 y7 y8 y0 y5) + 0.777 > 0.0 ∨
          deltaY y1 y2 y7 y9 y0 y6 < 0 ∨
          deltaY y1 y3 y7 y8 y0 y5 < 0) := by
  sorry

/-! ## Section B: PQCSXWG.hl — sqrt continuity and `mk_simplex1` -/

/-- HOL `mk_simplex1` (PQCSXWG.hl:94, corrected Flyspeck definition): the
unit-sphere simplex completion of a triangle `v0 v1 v2` with prescribed
squared coordinates `x1 = |v1-v0|²`, `x2 = |v2-v0|²`, `x6 = |v1-v2|²` and
Cayley–Menger data `x3 x4 x5`.  `uinv % v` renders as `uinv • v`. -/
noncomputable def mkSimplex1_p11 (v0 v1 v2 : V3) (x1 x2 x3 x4 x5 x6 : ℝ) : V3 :=
  let uinv := 1 / upsX x1 x2 x6
  let d := deltaX x1 x2 x3 x4 x5 x6
  let d5 := deltaX5 x1 x2 x3 x4 x5 x6
  let d4 := deltaX4 x1 x2 x3 x4 x5 x6
  let vcross : V3 :=
    (WithLp.toLp 2 (crossProduct (WithLp.ofLp (v1 - v0))
      (WithLp.ofLp (v2 - v0))) : V3)
  v0 + uinv • ((2 * Real.sqrt d) • vcross + d5 • (v1 - v0) + d4 • (v2 - v0))

/-! ### The sqrt-continuity suite (PQCSXWG.hl:16-88)

HOL states these for `real^N` with `lift`/`drop` round-trips and the
`real_continuous`/`atreal` refinements; the Lean rendering is uniform in
`ContinuousWithinAt`/`ContinuousAt` (Mathlib's `Real.sqrt` is continuous
everywhere, so the sign disjunction is carried in the statement only). -/

/-- PQCSXWG.hl:16 `CONTINUOUS_WITHIN_SQRT_COMPOSE`. -/
theorem CONTINUOUS_WITHIN_SQRT_COMPOSE_p11 {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {s : Set α} {a : α}
    (hf : ContinuousWithinAt f s a) (_h : 0 < f a ∨ ∀ x ∈ s, 0 ≤ f x) :
    ContinuousWithinAt (fun x => Real.sqrt (f x)) s a :=
  hf.sqrt

/-- PQCSXWG.hl:34 `CONTINUOUS_AT_SQRT_COMPOSE`. -/
theorem CONTINUOUS_AT_SQRT_COMPOSE_p11 {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {a : α}
    (hf : ContinuousAt f a) (_h : 0 < f a ∨ ∀ x, 0 ≤ f x) :
    ContinuousAt (fun x => Real.sqrt (f x)) a :=
  hf.sqrt

/-- PQCSXWG.hl:43 `REAL_CONTINUOUS_WITHIN_SQRT_COMPOSE` (same Lean body
as `CONTINUOUS_WITHIN_SQRT_COMPOSE_p11` after the `lift`-collapse). -/
theorem REAL_CONTINUOUS_WITHIN_SQRT_COMPOSE_p11 {α : Type*}
    [TopologicalSpace α] {f : α → ℝ} {s : Set α} {a : α}
    (hf : ContinuousWithinAt f s a) (_h : 0 < f a ∨ ∀ x ∈ s, 0 ≤ f x) :
    ContinuousWithinAt (fun x => Real.sqrt (f x)) s a :=
  hf.sqrt

/-- PQCSXWG.hl:51 `REAL_CONTINUOUS_AT_SQRT_COMPOSE`. -/
theorem REAL_CONTINUOUS_AT_SQRT_COMPOSE_p11 {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {a : α}
    (hf : ContinuousAt f a) (_h : 0 < f a ∨ ∀ x, 0 ≤ f x) :
    ContinuousAt (fun x => Real.sqrt (f x)) a :=
  hf.sqrt

/-- PQCSXWG.hl:59 `CONTINUOUS_WITHINREAL_SQRT_COMPOSE`. -/
theorem CONTINUOUS_WITHINREAL_SQRT_COMPOSE_p11 {f : ℝ → ℝ} {s : Set ℝ}
    {a : ℝ}
    (hf : ContinuousWithinAt f s a) (_h : 0 < f a ∨ ∀ x ∈ s, 0 ≤ f x) :
    ContinuousWithinAt (fun x => Real.sqrt (f x)) s a :=
  hf.sqrt

/-- PQCSXWG.hl:68 `CONTINUOUS_ATREAL_SQRT_COMPOSE`. -/
theorem CONTINUOUS_ATREAL_SQRT_COMPOSE_p11 {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (_h : 0 < f a ∨ ∀ x, 0 ≤ f x) :
    ContinuousAt (fun x => Real.sqrt (f x)) a :=
  hf.sqrt

/-- PQCSXWG.hl:76 `REAL_CONTINUOUS_WITHINREAL_SQRT_COMPOSE`. -/
theorem REAL_CONTINUOUS_WITHINREAL_SQRT_COMPOSE_p11 {f : ℝ → ℝ} {s : Set ℝ}
    {a : ℝ}
    (hf : ContinuousWithinAt f s a) (_h : 0 < f a ∨ ∀ x ∈ s, 0 ≤ f x) :
    ContinuousWithinAt (fun x => Real.sqrt (f x)) s a :=
  hf.sqrt

/-- PQCSXWG.hl:83 `REAL_CONTINUOUS_ATREAL_SQRT_COMPOSE`. -/
theorem REAL_CONTINUOUS_ATREAL_SQRT_COMPOSE_p11 {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (_h : 0 < f a ∨ ∀ x, 0 ≤ f x) :
    ContinuousAt (fun x => Real.sqrt (f x)) a :=
  hf.sqrt

/-- PQCSXWG.hl:102 `MK_SIMPLEX_TRANSLATION` (the HOL
`add_translation_invariants` registration is implicit: Lean has no
invariant database, consumers apply the lemma directly). -/
theorem MK_SIMPLEX_TRANSLATION_p11 (a v0 v1 v2 : V3) (x1 x2 x3 x4 x5 x6 : ℝ) :
    mkSimplex1_p11 (a + v0) (a + v1) (a + v2) x1 x2 x3 x4 x5 x6
      = a + mkSimplex1_p11 v0 v1 v2 x1 x2 x3 x4 x5 x6 := by
  simp only [mkSimplex1_p11, add_sub_add_left_eq_sub]
  rw [add_assoc]

/-- PQCSXWG.hl:117 `PQCSXWG1_concl` (statement-registry term; carried as
a Prop def, cf. the LocalAuto1 `*_concl` convention). -/
def PQCSXWG1_concl_p11 : Prop :=
  ∀ v0 v1 v2 v3 : V3, ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    0 < x1 ∧ 0 < x2 ∧ 0 < x3 ∧ 0 < x4 ∧ 0 < x5 ∧ 0 < x6 ∧
      ¬Collinear3 v0 v1 v2 ∧
      x1 = dist v1 v0 ^ 2 ∧ x2 = dist v2 v0 ^ 2 ∧ x6 = dist v1 v2 ^ 2 ∧
      0 < deltaX x1 x2 x3 x4 x5 x6 ∧
      v3 = mkSimplex1_p11 v0 v1 v2 x1 x2 x3 x4 x5 x6 →
      x3 = dist v3 v0 ^ 2 ∧ x5 = dist v3 v1 ^ 2 ∧ x4 = dist v3 v2 ^ 2 ∧
        0 < (v1 - v0) ⬝ᵥ (WithLp.toLp 2
          (crossProduct (WithLp.ofLp (v2 - v0)) (WithLp.ofLp (v3 - v0))) : V3)

private noncomputable def w5pq_crossV (a b : V3) : V3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))

private theorem w5pq_crossV_ofLp (a b : V3) :
    (w5pq_crossV a b).ofLp = crossProduct (WithLp.ofLp a) (WithLp.ofLp b) :=
  coe_toLp _

private theorem w5pq_crossV_add (a x y : V3) : w5pq_crossV a (x + y) = w5pq_crossV a x + w5pq_crossV a y := by
  simp only [w5pq_crossV, WithLp.ofLp_add, map_add, WithLp.toLp_add]

private theorem w5pq_crossV_smul (a : V3) (c : ℝ) (x : V3) : w5pq_crossV a (c • x) = c • w5pq_crossV a x := by
  simp only [w5pq_crossV, WithLp.ofLp_smul, map_smul, WithLp.toLp_smul]

private theorem inner_w5pq_crossV_left (a b : V3) : inner ℝ (w5pq_crossV a b) a = 0 := by
  rw [Kepler.Geom.inner_eq_dot, w5pq_crossV_ofLp, dotProduct_comm]
  exact dot_self_cross (WithLp.ofLp a) (WithLp.ofLp b)

private theorem inner_w5pq_crossV_right (a b : V3) : inner ℝ (w5pq_crossV a b) b = 0 := by
  rw [Kepler.Geom.inner_eq_dot, w5pq_crossV_ofLp, dotProduct_comm]
  exact dot_cross_self (WithLp.ofLp a) (WithLp.ofLp b)

private theorem inner_self_w5pq_crossV_left (a b : V3) : inner ℝ a (w5pq_crossV a b) = 0 := by
  rw [Kepler.Geom.inner_eq_dot, w5pq_crossV_ofLp]
  exact dot_self_cross (WithLp.ofLp a) (WithLp.ofLp b)

private theorem inner_self_w5pq_crossV_right (a b : V3) : inner ℝ a (w5pq_crossV b a) = 0 := by
  rw [Kepler.Geom.inner_eq_dot, w5pq_crossV_ofLp]
  exact dot_cross_self (WithLp.ofLp b) (WithLp.ofLp a)

private theorem inner_w5pq_crossV_self_right (a b : V3) : inner ℝ a (w5pq_crossV b b) = 0 := by
  rw [Kepler.Geom.inner_eq_dot, w5pq_crossV_ofLp, cross_self]
  exact dotProduct_zero _

private theorem inner_w5pq_crossV_w5pq_crossV (a b : V3) :
    inner ℝ a (w5pq_crossV b (w5pq_crossV a b)) = inner ℝ (w5pq_crossV a b) (w5pq_crossV a b) := by
  rw [Kepler.Geom.inner_eq_dot, Kepler.Geom.inner_eq_dot, w5pq_crossV_ofLp, w5pq_crossV_ofLp]
  calc WithLp.ofLp a ⬝ᵥ crossProduct (WithLp.ofLp b)
        (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))
      = WithLp.ofLp b ⬝ᵥ crossProduct
          (crossProduct (WithLp.ofLp a) (WithLp.ofLp b)) (WithLp.ofLp a) :=
        triple_product_permutation _ _ _
    _ = crossProduct (WithLp.ofLp a) (WithLp.ofLp b) ⬝ᵥ
          crossProduct (WithLp.ofLp a) (WithLp.ofLp b) :=
        triple_product_permutation _ _ _

private theorem w5pq_norm_sq_three {S u w : V3} {a b c A B C G : ℝ}
    (hSu : inner ℝ S u = 0) (hSw : inner ℝ S w = 0)
    (huu : inner ℝ u u = A) (hww : inner ℝ w w = B) (huw : inner ℝ u w = C)
    (hSS : inner ℝ S S = G) :
    ‖a • S + b • u + c • w‖ ^ 2 = a ^ 2 * G + b ^ 2 * A + c ^ 2 * B + 2 * b * c * C := by
  rw [norm_add_sq_real (a • S + b • u) (c • w), norm_add_sq_real (a • S) (b • u)]
  have h1 : ‖a • S‖ ^ 2 = a ^ 2 * G := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq S, hSS]
  have h2 : ‖b • u‖ ^ 2 = b ^ 2 * A := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq u, huu]
  have h3 : ‖c • w‖ ^ 2 = c ^ 2 * B := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq w, hww]
  have h4 : inner ℝ (a • S) (b • u) = 0 := by
    rw [inner_smul_left, inner_smul_right, hSu, mul_zero, mul_zero]
  have h5 : inner ℝ (a • S) (c • w) = 0 := by
    rw [inner_smul_left, inner_smul_right, hSw, mul_zero, mul_zero]
  have h6 : inner ℝ (b • u) (c • w) = b * c * C := by
    rw [inner_smul_left, inner_smul_right, huw]
    rw [show (starRingEnd ℝ) b = b from rfl]
    ring
  rw [h1, h2, h3, h4, inner_add_left, h5, h6]
  ring

/-- PQCSXWG.hl:130 `PQCSXWG1` (giant: the distance-realization identity
for `mk_simplex1`; DISCHARGES).  PROVED by the vector route: with
`u = v1 - v0`, `w = v2 - v0`, `S = u x w` the `mkSimplex1` displacement is
`(1/upsX)(2 sqrt deltaX . S + deltaX5 . u + deltaX4 . w)`; the three distance
identities and the triple-product positivity reduce to the polynomial
identities of `deltaX`/`deltaX4`/`deltaX5`/`upsX` (all by `ring`), using
`upsX = 4 * ||S||^2` and non-collinearity to keep `upsX` nonzero. -/
theorem PQCSXWG1_p11 : PQCSXWG1_concl_p11 := by
  intro v0 v1 v2 v3 x1 x2 x3 x4 x5 x6 h
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hnc, hd1, hd2, hd6, hD, hv3⟩ := h
  set u : V3 := v1 - v0 with hu
  set w : V3 := v2 - v0 with hw
  set S : V3 := w5pq_crossV u w with hS
  set U : ℝ := upsX x1 x2 x6 with hU
  set D : ℝ := deltaX x1 x2 x3 x4 x5 x6 with hDdef
  set D4 : ℝ := deltaX4 x1 x2 x3 x4 x5 x6 with hD4def
  set D5 : ℝ := deltaX5 x1 x2 x3 x4 x5 x6 with hD5def
  -- ### metric facts
  have hx1' : ‖u‖ ^ 2 = x1 := by rw [hu, hd1, dist_eq_norm]
  have hx2' : ‖w‖ ^ 2 = x2 := by rw [hw, hd2, dist_eq_norm]
  have hx6' : ‖w - u‖ ^ 2 = x6 := by
    have hsub : w - u = v2 - v1 := by rw [hu, hw]; abel
    rw [hsub, hd6, dist_eq_norm, norm_sub_rev]
  have huu : inner ℝ u u = x1 := by
    rw [real_inner_self_eq_norm_sq, hx1']
  have hww : inner ℝ w w = x2 := by
    rw [real_inner_self_eq_norm_sq, hx2']
  have hc : inner ℝ u w = (x1 + x2 - x6) / 2 := by
    have hexp : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 + ‖u‖ ^ 2 - 2 * inner ℝ w u := by
      rw [norm_sub_sq_real]; ring
    rw [hexp, hx1', hx2'] at hx6'
    have hcomm : inner ℝ w u = inner ℝ u w := real_inner_comm u w
    rw [← hcomm]
    linarith
  -- ### cross-product facts
  have hSu : inner ℝ S u = 0 := by rw [hS]; exact inner_w5pq_crossV_left u w
  have hSw : inner ℝ S w = 0 := by rw [hS]; exact inner_w5pq_crossV_right u w
  have hSS' : inner ℝ S S = x1 * x2 - ((x1 + x2 - x6) / 2) ^ 2 := by
    rw [hS, Kepler.Geom.inner_eq_dot, w5pq_crossV_ofLp, cross_dot_cross]
    have e1 : WithLp.ofLp u ⬝ᵥ WithLp.ofLp u = x1 := by
      rw [← Kepler.Geom.inner_eq_dot]; exact huu
    have e2 : WithLp.ofLp w ⬝ᵥ WithLp.ofLp w = x2 := by
      rw [← Kepler.Geom.inner_eq_dot]; exact hww
    have e3 : WithLp.ofLp u ⬝ᵥ WithLp.ofLp w = (x1 + x2 - x6) / 2 := by
      rw [← Kepler.Geom.inner_eq_dot]; exact hc
    have e4 : WithLp.ofLp w ⬝ᵥ WithLp.ofLp u = (x1 + x2 - x6) / 2 := by
      rw [← Kepler.Geom.inner_eq_dot, real_inner_comm]; exact hc
    rw [e1, e2, e3, e4]
    ring
  have hSS : inner ℝ S S = U / 4 := by
    rw [hSS', hU]
    simp only [upsX]
    ring
  have hSne : S ≠ 0 := by
    intro hS0
    have hz : crossProduct (WithLp.ofLp u) (WithLp.ofLp w) = 0 := by
      have := congrArg WithLp.ofLp hS0
      simpa [hS, w5pq_crossV] using this
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0] at hx1'
      simp at hx1'
      linarith
    have hu0' : u.ofLp ≠ 0 := by
      intro h0
      apply hu0
      apply WithLp.ofLp_injective 2
      simpa using h0
    have hnli : ¬ LinearIndependent ℝ ![u.ofLp, w.ofLp] := by
      intro hli
      exact (crossProduct_ne_zero_iff_linearIndependent.mpr hli) hz
    have hex : ∃ a : ℝ, a • u.ofLp = w.ofLp := by
      by_contra hcon
      push Not at hcon
      exact hnli ((LinearIndependent.pair_iff' hu0').mpr hcon)
    obtain ⟨a, ha⟩ := hex
    have haV : a • u = w := by
      apply WithLp.ofLp_injective 2
      rw [WithLp.ofLp_smul]
      exact ha
    apply hnc
    show Collinear ℝ ({v0, v1, v2} : Set V3)
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨v0, u, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp
    · subst p; exact ⟨0, by simp⟩
    · subst p; exact ⟨1, by simp [hu]⟩
    · subst p; refine ⟨a, ?_⟩
      have ha' : a • u = v2 - v0 := by rw [haV, hw]
      rw [vadd_eq_add, ha']
      abel
  have hUpos : 0 < U := by
    have hpos : 0 < inner ℝ S S := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr hSne) 2
    rw [hSS] at hpos
    linarith
  have hUne : U ≠ 0 := ne_of_gt hUpos
  -- ### the constructed point
  have hV : mkSimplex1_p11 v0 v1 v2 x1 x2 x3 x4 x5 x6
      = v0 + (1 / U) • ((2 * Real.sqrt D) • S + D5 • u + D4 • w) := by
    simp only [mkSimplex1_p11, hU, hDdef, hD4def, hD5def, hS, hu, hw, w5pq_crossV]
  rw [hv3, hV] at *
  clear hv3 hV
  set V : V3 := v0 + (1 / U) • ((2 * Real.sqrt D) • S + D5 • u + D4 • w) with hVdef
  -- ### polynomial identities
  have key3 : D * U + D5 ^ 2 * x1 + D4 ^ 2 * x2
      + 2 * D5 * D4 * ((x1 + x2 - x6) / 2) = x3 * U ^ 2 := by
    rw [hDdef, hD4def, hD5def, hU]
    simp only [deltaX, deltaX4, deltaX5, upsX]
    ring
  have key5 : (x3 + x1 - x5) * U
      = 2 * (D5 * x1 + D4 * ((x1 + x2 - x6) / 2)) := by
    rw [hD4def, hD5def, hU]
    simp only [deltaX, deltaX4, deltaX5, upsX]
    ring
  have key4 : (x3 + x2 - x4) * U
      = 2 * (D4 * x2 + D5 * ((x1 + x2 - x6) / 2)) := by
    rw [hD4def, hD5def, hU]
    simp only [deltaX, deltaX4, deltaX5, upsX]
    ring
  -- ### the vector name
  have hVeq : V = v0 + (1 / U) • ((2 * Real.sqrt D) • S + D5 • u + D4 • w) := hVdef
  -- ### norm of the displacement
  have hsqD : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt (le_of_lt hD)
  have hnorm3 : ‖V - v0‖ ^ 2 = x3 := by
    have hX : V - v0 = (1 / U) • ((2 * Real.sqrt D) • S + D5 • u + D4 • w) := by
      rw [hVeq]; abel
    rw [hX, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [w5pq_norm_sq_three (S := S) (u := u) (w := w) (a := 2 * Real.sqrt D) (b := D5)
      (c := D4) (A := x1) (B := x2) (C := (x1 + x2 - x6) / 2) (G := U / 4)
      hSu hSw huu hww hc hSS]
    have hval : (2 * Real.sqrt D) ^ 2 * (U / 4) + D5 ^ 2 * x1 + D4 ^ 2 * x2
        + 2 * D5 * D4 * ((x1 + x2 - x6) / 2) = x3 * U ^ 2 := by
      have h4D : (2 * Real.sqrt D) ^ 2 = 4 * D := by
        rw [mul_pow, hsqD]; norm_num
      rw [h4D]
      linear_combination key3
    rw [hval]
    field_simp
  -- ### inner products of the displacement
  have hVu : inner ℝ (V - v0) u = (D5 * x1 + D4 * ((x1 + x2 - x6) / 2)) / U := by
    have hX : V - v0 = (1 / U) • ((2 * Real.sqrt D) • S + D5 • u + D4 • w) := by
      rw [hVeq]; abel
    rw [hX, inner_smul_left, inner_add_left, inner_add_left, inner_smul_left,
      inner_smul_left, inner_smul_left, hSu, huu, real_inner_comm u w, hc]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hVw : inner ℝ (V - v0) w = (D4 * x2 + D5 * ((x1 + x2 - x6) / 2)) / U := by
    have hX : V - v0 = (1 / U) • ((2 * Real.sqrt D) • S + D5 • u + D4 • w) := by
      rw [hVeq]; abel
    rw [hX, inner_smul_left, inner_add_left, inner_add_left, inner_smul_left,
      inner_smul_left, inner_smul_left, hSw, hc, hww]
    simp only [starRingEnd_apply, star_trivial]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- x3 = dist V v0 ^ 2
    show x3 = dist V v0 ^ 2
    rw [dist_eq_norm, ← hnorm3]
  · -- x5 = dist V v1 ^ 2
    show x5 = dist V v1 ^ 2
    have hVv1 : V - v1 = (V - v0) - u := by rw [hu]; abel
    rw [dist_eq_norm, hVv1, norm_sub_sq_real, hnorm3,
      ← real_inner_self_eq_norm_sq u, huu, hVu]
    field_simp
    linarith [key5]
  · -- x4 = dist V v2 ^ 2
    show x4 = dist V v2 ^ 2
    have hVv2 : V - v2 = (V - v0) - w := by rw [hw]; abel
    rw [dist_eq_norm, hVv2, norm_sub_sq_real, hnorm3,
      ← real_inner_self_eq_norm_sq w, hww, hVw]
    field_simp
    linarith [key4]
  · -- positivity of the triple product
    have hVsub : V - v0 = (1 / U) • ((2 * Real.sqrt D) • S + D5 • u + D4 • w) := by
      rw [hVeq]; abel
    have htri : inner ℝ u (w5pq_crossV w (V - v0)) = (1 / U) * (2 * Real.sqrt D) *
        inner ℝ u (w5pq_crossV w S) := by
      rw [hVsub, w5pq_crossV_smul, inner_smul_right]
      rw [w5pq_crossV_add, w5pq_crossV_add, w5pq_crossV_smul, w5pq_crossV_smul, w5pq_crossV_smul]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_w5pq_crossV_self_right u w, inner_self_w5pq_crossV_right u w,
        mul_zero, mul_zero, add_zero, add_zero]
      ring
    have hGS : inner ℝ u (w5pq_crossV w S) = inner ℝ S S := by
      rw [hS]; exact inner_w5pq_crossV_w5pq_crossV u w
    have hpos : 0 < inner ℝ u (w5pq_crossV w (V - v0)) := by
      rw [htri, hGS, hSS]
      have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
      have : (1 / U) * (2 * Real.sqrt D) * (U / 4) = Real.sqrt D / 2 := by
        field_simp
        ring
      rw [this]
      linarith
    have hgoal : (v1 - v0) ⬝ᵥ (WithLp.toLp 2 (crossProduct (WithLp.ofLp (v2 - v0))
        (WithLp.ofLp (V - v0))) : V3) = inner ℝ u (w5pq_crossV w (V - v0)) := by
      rw [← hu, ← hw, Kepler.Geom.inner_eq_dot, w5pq_crossV_ofLp, WithLp.ofLp_toLp]
    rw [hgoal]
    exact hpos

/-! ### w11 kit for the `PQCSXWG2` continuity chain

Private helpers for `CONTINUOUS_MK_SIMPLEX_WITHINREAL_p11` /
`PQCSXWG2_WITHINREAL_p11`.  `w11_cos_law` is the cosine law (Gram bracket
`2·(x·y) = ‖x‖² + ‖y‖² − dist x y²`), `w11_upsX_pos_of_noncollinear` is the
`Collect_geom2.NOT_COL_EQ_UPS_X_POS` bridge re-derived on this import lane
(`ups_x = 4·(‖u‖²‖w‖² − (u·w)²)` via `w11_cos_law` + the Cauchy–Schwarz
equality case), and `w11_continuousWithinAt_crossV` is the cross-product
continuity (`CONTINUOUS_CROSS` in HOL) through the component formula. -/

private theorem w11_coe_sub (a b : V3) :
    ((a - b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) - (b : Fin 3 → ℝ) := rfl

private theorem w11_cos_law (x y : V3) :
    2 * (x ⬝ᵥ y) = ‖x‖ * ‖x‖ + ‖y‖ * ‖y‖ - dist x y * dist x y := by
  have h1 : dist x y * dist x y
      = ((x - y : V3) : Fin 3 → ℝ) ⬝ᵥ ((x - y : V3) : Fin 3 → ℝ) := by
    rw [dist_eq_norm, ← pow_two]
    exact norm_sq_eq_dot (x - y)
  have h2 : ‖x‖ * ‖x‖ = (x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ) := by
    rw [← norm_sq_eq_dot, pow_two]
  have h3 : ‖y‖ * ‖y‖ = (y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ) := by
    rw [← norm_sq_eq_dot, pow_two]
  rw [h1, h2, h3, w11_coe_sub]
  simp only [dotProduct_sub, dotProduct_comm]
  ring

private theorem w11_collinear_dup (a b : V3) : Collinear ℝ ({a, a, b} : Set V3) := by
  have h : ({a, a, b} : Set V3) = {a, b} := by ext z; simp
  rw [h]
  exact collinear_pair ℝ a b

private theorem w11_continuous_cross :
    Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => crossProduct p.1 p.2) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp [cross_apply, Matrix.cons_val] <;> fun_prop

set_option maxHeartbeats 20000000 in
private theorem w11_continuousWithinAt_crossV {u w : ℝ → V3} {s : Set ℝ} {a : ℝ}
    (hu : ContinuousWithinAt u s a) (hw : ContinuousWithinAt w s a) :
    ContinuousWithinAt (fun t => (WithLp.toLp 2 (crossProduct (WithLp.ofLp (u t))
      (WithLp.ofLp (w t))) : V3)) s a := by
  have h1 : ContinuousWithinAt (fun t => (u t : Fin 3 → ℝ)) s a :=
    (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin 3 => ℝ)).continuousAt.comp_continuousWithinAt
      hu
  have h2 : ContinuousWithinAt (fun t => (w t : Fin 3 → ℝ)) s a :=
    (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin 3 => ℝ)).continuousAt.comp_continuousWithinAt
      hw
  have h3 : ContinuousWithinAt (fun t => crossProduct (u t : Fin 3 → ℝ)
      (w t : Fin 3 → ℝ)) s a :=
    w11_continuous_cross.continuousAt.comp_continuousWithinAt (h1.prodMk h2)
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 => ℝ)).continuousAt.comp_continuousWithinAt
    h3

private theorem w11_upsX_pos_of_noncollinear {v0 v1 v2 : V3} {x1 x2 x6 : ℝ}
    (hnc : ¬ Collinear3 v0 v1 v2)
    (hx1 : x1 = dist v1 v0 ^ 2) (hx2 : x2 = dist v2 v0 ^ 2)
    (hx6 : x6 = dist v1 v2 ^ 2) :
    0 < upsX x1 x2 x6 := by
  set u : V3 := v1 - v0 with hu
  set w : V3 := v2 - v0 with hw
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hnc
    have hv1 : v1 = v0 := sub_eq_zero.mp (by rw [← hu]; exact h0)
    rw [hv1]
    exact w11_collinear_dup v0 v2
  have hnc' : ∀ c : ℝ, w ≠ c • u := by
    intro c hc
    apply hnc
    by_cases hv1 : v1 = v0
    · rw [hv1]
      exact w11_collinear_dup v0 v2
    · rw [collinear3_iff_smul hv1]
      exact ⟨c, by rw [← hu, ← hw]; exact hc⟩
  have hgram : 0 < (‖u‖ * ‖u‖) * (‖w‖ * ‖w‖) - (u ⬝ᵥ w) * (u ⬝ᵥ w) := by
    by_contra hle
    have hAB : (‖u‖ * ‖u‖) * (‖w‖ * ‖w‖) ≤ (u ⬝ᵥ w) * (u ⬝ᵥ w) :=
      by linarith [not_lt.mp hle]
    have hcs : |u ⬝ᵥ w| ≤ ‖u‖ * ‖w‖ := by
      rw [← inner_eq_dot]
      exact abs_real_inner_le_norm (x := u) (y := w)
    have hBA : (u ⬝ᵥ w) * (u ⬝ᵥ w) ≤ (‖u‖ * ‖u‖) * (‖w‖ * ‖w‖) := by
      calc (u ⬝ᵥ w) * (u ⬝ᵥ w)
          = |u ⬝ᵥ w| * |u ⬝ᵥ w| := (abs_mul_abs_self _).symm
        _ ≤ (‖u‖ * ‖w‖) * (‖u‖ * ‖w‖) := by
            nlinarith [hcs, abs_nonneg (u ⬝ᵥ w),
              mul_nonneg (norm_nonneg u) (norm_nonneg w)]
        _ = (‖u‖ * ‖u‖) * (‖w‖ * ‖w‖) := by ring
    have habs : |u ⬝ᵥ w| = ‖u‖ * ‖w‖ := by
      refine (mul_self_inj_of_nonneg (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
      rw [abs_mul_abs_self]
      linarith
    have hinner : ‖inner ℝ u w‖ = ‖u‖ * ‖w‖ := by
      rw [inner_eq_dot, Real.norm_eq_abs]
      exact habs
    rcases ((norm_inner_eq_norm_tfae ℝ u w).out 1 3).mp hinner with h0 | ⟨c, hc⟩
    · exact hu_ne h0
    · exact hnc' c hc
  have hups_gram : upsX (‖u‖ * ‖u‖) (‖w‖ * ‖w‖) (dist u w * dist u w)
      = 4 * ((‖u‖ * ‖u‖) * (‖w‖ * ‖w‖) - (u ⬝ᵥ w) * (u ⬝ᵥ w)) := by
    have h : 2 * (u ⬝ᵥ w) = ‖u‖ * ‖u‖ + ‖w‖ * ‖w‖ - dist u w * dist u w :=
      w11_cos_law u w
    simp only [upsX]
    linear_combination
      (2 * (u ⬝ᵥ w) + ‖u‖ * ‖u‖ + ‖w‖ * ‖w‖ - dist u w * dist u w) * h
  have e1 : x1 = ‖u‖ * ‖u‖ := by rw [hx1, dist_eq_norm, ← hu]; ring
  have e2 : x2 = ‖w‖ * ‖w‖ := by rw [hx2, dist_eq_norm, ← hw]; ring
  have hvw : v1 - v2 = u - w := by rw [hu, hw]; abel
  have e6 : x6 = dist u w * dist u w := by
    rw [hx6, dist_eq_norm, hvw, ← dist_eq_norm]
    ring
  rw [e1, e2, e6, hups_gram]
  linarith

/-- PQCSXWG.hl:214 `CONTINUOUS_MK_SIMPLEX_WITHINREAL` (long continuity
choreography; DISCHARGES). -/
theorem CONTINUOUS_MK_SIMPLEX_WITHINREAL_p11
    {v0 v1 v2 : ℝ → V3} {x1 x2 x3 x4 x5 x6 : ℝ → ℝ} {s : Set ℝ} {a : ℝ}
    (hups : upsX (x1 a) (x2 a) (x6 a) ≠ 0)
    (hd : 0 < deltaX (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) (x6 a))
    (hv0 : ContinuousWithinAt v0 s a) (hv1 : ContinuousWithinAt v1 s a)
    (hv2 : ContinuousWithinAt v2 s a)
    (hx1 : ContinuousWithinAt x1 s a) (hx2 : ContinuousWithinAt x2 s a)
    (hx3 : ContinuousWithinAt x3 s a) (hx4 : ContinuousWithinAt x4 s a)
    (hx5 : ContinuousWithinAt x5 s a) (hx6 : ContinuousWithinAt x6 s a) :
    ContinuousWithinAt
      (fun t => mkSimplex1_p11 (v0 t) (v1 t) (v2 t) (x1 t) (x2 t) (x3 t)
        (x4 t) (x5 t) (x6 t)) s a := by
  -- `hd` is not consumed: Mathlib's `Real.sqrt` is continuous everywhere (HOL
  -- needs the sign disjunction only for `sqrt` on `real^N`); kept for fidelity
  -- with the frozen statement.
  have hdne : deltaX (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) (x6 a) ≠ 0 := ne_of_gt hd
  have hfun : (fun t => mkSimplex1_p11 (v0 t) (v1 t) (v2 t) (x1 t) (x2 t) (x3 t)
        (x4 t) (x5 t) (x6 t))
      = fun t => v0 t + (1 / upsX (x1 t) (x2 t) (x6 t)) •
          ((2 * Real.sqrt (deltaX (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t))) •
              ((WithLp.toLp 2 (crossProduct (WithLp.ofLp (v1 t - v0 t))
                (WithLp.ofLp (v2 t - v0 t))) : V3))
            + deltaX5 (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t) • (v1 t - v0 t)
            + deltaX4 (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t) • (v2 t - v0 t)) := rfl
  rw [hfun]
  have hUp : ContinuousWithinAt (fun t => upsX (x1 t) (x2 t) (x6 t)) s a := by
    unfold upsX; fun_prop
  have hU : ContinuousWithinAt (fun t => 1 / upsX (x1 t) (x2 t) (x6 t)) s a :=
    ContinuousWithinAt.div (f := fun _ => (1 : ℝ)) continuousWithinAt_const hUp hups
  have hDp : ContinuousWithinAt
      (fun t => deltaX (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t)) s a := by
    unfold deltaX; fun_prop
  have hS : ContinuousWithinAt
      (fun t => 2 * Real.sqrt (deltaX (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t))) s a :=
    continuousWithinAt_const.mul hDp.sqrt
  have hC : ContinuousWithinAt (fun t => (WithLp.toLp 2 (crossProduct
      (WithLp.ofLp (v1 t - v0 t)) (WithLp.ofLp (v2 t - v0 t))) : V3)) s a :=
    w11_continuousWithinAt_crossV (hv1.sub hv0) (hv2.sub hv0)
  have h5 : ContinuousWithinAt
      (fun t => deltaX5 (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t)) s a := by
    unfold deltaX5; fun_prop
  have h4 : ContinuousWithinAt
      (fun t => deltaX4 (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t)) s a := by
    unfold deltaX4; fun_prop
  have hA : ContinuousWithinAt (fun t =>
      (2 * Real.sqrt (deltaX (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t))) •
        ((WithLp.toLp 2 (crossProduct (WithLp.ofLp (v1 t - v0 t))
          (WithLp.ofLp (v2 t - v0 t))) : V3))) s a := hS.smul hC
  have hB : ContinuousWithinAt (fun t =>
      deltaX5 (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t) • (v1 t - v0 t)) s a :=
    h5.smul (hv1.sub hv0)
  have hD : ContinuousWithinAt (fun t =>
      deltaX4 (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t) • (v2 t - v0 t)) s a :=
    h4.smul (hv2.sub hv0)
  have hInner : ContinuousWithinAt (fun t =>
      (2 * Real.sqrt (deltaX (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t))) •
          ((WithLp.toLp 2 (crossProduct (WithLp.ofLp (v1 t - v0 t))
            (WithLp.ofLp (v2 t - v0 t))) : V3))
        + deltaX5 (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t) • (v1 t - v0 t)
        + deltaX4 (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t) • (v2 t - v0 t)) s a :=
    (hA.add hB).add hD
  exact ContinuousWithinAt.add hv0 (hU.smul hInner)

/-- PQCSXWG.hl:256 `PQCSXWG2_WITHINREAL` (giant through
`CONTINUOUS_MK_SIMPLEX_WITHINREAL_p11` and
`Collect_geom2.NOT_COL_EQ_UPS_X_POS`; DISCHARGES). -/
theorem PQCSXWG2_WITHINREAL_p11
    {v0 v1 v2 : ℝ → V3} {x1 x2 x3 x4 x5 x6 : ℝ → ℝ} {s : Set ℝ} {a : ℝ}
    (hnc : ¬Collinear3 (v0 a) (v1 a) (v2 a))
    (hx1 : x1 a = dist (v1 a) (v0 a) ^ 2)
    (hx2 : x2 a = dist (v2 a) (v0 a) ^ 2)
    (hx6 : x6 a = dist (v1 a) (v2 a) ^ 2)
    (hd : 0 < deltaX (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) (x6 a))
    (hv0 : ContinuousWithinAt v0 s a) (hv1 : ContinuousWithinAt v1 s a)
    (hv2 : ContinuousWithinAt v2 s a)
    (hx1c : ContinuousWithinAt x1 s a) (hx2c : ContinuousWithinAt x2 s a)
    (hx3c : ContinuousWithinAt x3 s a) (hx4c : ContinuousWithinAt x4 s a)
    (hx5c : ContinuousWithinAt x5 s a) (hx6c : ContinuousWithinAt x6 s a) :
    ContinuousWithinAt
      (fun t => mkSimplex1_p11 (v0 t) (v1 t) (v2 t) (x1 t) (x2 t) (x3 t)
        (x4 t) (x5 t) (x6 t)) s a := by
  refine CONTINUOUS_MK_SIMPLEX_WITHINREAL_p11 ?_ hd hv0 hv1 hv2 hx1c hx2c hx3c hx4c hx5c hx6c
  exact ne_of_gt (w11_upsX_pos_of_noncollinear hnc hx1 hx2 hx6)

/-- PQCSXWG.hl:282 `PQCSXWG2_ATREAL`. -/
theorem PQCSXWG2_ATREAL_p11
    {v0 v1 v2 : ℝ → V3} {x1 x2 x3 x4 x5 x6 : ℝ → ℝ} {a : ℝ}
    (hnc : ¬Collinear3 (v0 a) (v1 a) (v2 a))
    (hx1 : x1 a = dist (v1 a) (v0 a) ^ 2)
    (hx2 : x2 a = dist (v2 a) (v0 a) ^ 2)
    (hx6 : x6 a = dist (v1 a) (v2 a) ^ 2)
    (hd : 0 < deltaX (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) (x6 a))
    (hv0 : ContinuousAt v0 a) (hv1 : ContinuousAt v1 a)
    (hv2 : ContinuousAt v2 a)
    (hx1c : ContinuousAt x1 a) (hx2c : ContinuousAt x2 a)
    (hx3c : ContinuousAt x3 a) (hx4c : ContinuousAt x4 a)
    (hx5c : ContinuousAt x5 a) (hx6c : ContinuousAt x6 a) :
    ContinuousAt
      (fun t => mkSimplex1_p11 (v0 t) (v1 t) (v2 t) (x1 t) (x2 t) (x3 t)
        (x4 t) (x5 t) (x6 t)) a := by
  have h := PQCSXWG2_WITHINREAL_p11 (s := Set.univ) hnc hx1 hx2 hx6 hd
    hv0.continuousWithinAt hv1.continuousWithinAt hv2.continuousWithinAt
    hx1c.continuousWithinAt hx2c.continuousWithinAt hx3c.continuousWithinAt
    hx4c.continuousWithinAt hx5c.continuousWithinAt hx6c.continuousWithinAt
  rwa [continuousWithinAt_univ] at h

/-- PQCSXWG.hl:304 `PQCSXWG2_concl` (statement-registry term). -/
def PQCSXWG2_concl_p11 : Prop :=
  ∀ (v0 v1 v2 : V3) (x1 x2 x3 x4 x5 x6 : ℝ),
    0 < x1 ∧ 0 < x2 ∧ 0 < x3 ∧ 0 < x4 ∧ 0 < x5 ∧ 0 < x6 ∧
      ¬Collinear3 v0 v1 v2 ∧
      x1 = dist v1 v0 ^ 2 ∧ x2 = dist v2 v0 ^ 2 ∧ x6 = dist v1 v2 ^ 2 ∧
      0 < deltaX x1 x2 x3 x4 x5 x6 →
      ContinuousAt (fun q => mkSimplex1_p11 v0 v1 v2 x1 x2 x3 x4 q x6) x5

/-- PQCSXWG.hl:314 `PQCSXWG2`. -/
theorem PQCSXWG2_p11 : PQCSXWG2_concl_p11 := by
  intro v0 v1 v2 x1 x2 x3 x4 x5 x6 ⟨h1, h2, h3, h4, h5, h6, hnc, hx1, hx2,
    hx6, hd⟩
  exact PQCSXWG2_ATREAL_p11 hnc hx1 hx2 hx6 hd continuousAt_const
    continuousAt_const continuousAt_const continuousAt_const
    continuousAt_const continuousAt_const continuousAt_const
    continuousAt_id continuousAt_const

/-! ## Section C: TECOXBM.hl — `B_SY1` fan properties -/

/-- NEEDS: HOL `wedge_in_fan_gt` (localization.hl:79): the open wedge of
the dart `e = (v, w)` against `E`, with the two degenerate branches
(`EE v E = {w}`: outside `aff_ge {0,v} {w}`; smaller: outside
`aff {0,v}`).  `wedge (vec 0) v w d` is Kepler.Geom.wedge. -/
noncomputable def wedgeInFanGt_p11 (e : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p4 e.1 E).ncard then
    Kepler.Geom.wedge 0 e.1 e.2 (azimCycle_p4 (EE_p4 e.1 E) 0 e.1 e.2)
  else if EE_p4 e.1 E = {e.2} then
    {x | x ∉ affGe {0, e.1} {e.2}}
  else
    {x | x ∉ affineSpan ℝ ({0, e.1} : Set V3)}

/-- The ℕ-indexed lift of a `Fin k` coefficient table: TECOXBM's
`stable_system` consumes `a b : num#num->real` while LocalAuto4's
`B_SY1_p4` is `Fin k`-indexed; entries outside `k × k` read 0. -/
def liftAB_p11 {k : ℕ} (a : Fin k → Fin k → ℝ) : ℕ → ℕ → ℝ :=
  fun i j => if h : i < k ∧ j < k then a ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- TECOXBM.hl:39 `CROSS_DOT_POS_SY` (giant through the Local_lemmas
`DETERMINE_WEDGE_IN_FAN`/`PGSQVBL`/`AZIM_PI_WEDGE_GE_CROSS_DOT` chain;
DISCHARGES).  `y`/`z` are rows `i`/`finNext i` of `vecmats l`; the HOL
`(y cross z) dot u` renders via the `Fin 3 → ℝ` crossProduct. -/
theorem CROSS_DOT_POS_SY_p11 {k : ℕ} {a b : Fin k → Fin k → ℝ}
    {J : Finset (Finset ℕ)} {d : ℕ} (hk : 2 < k) (l : FinVec k 3) (u : V3)
    (i : Fin k)
    (hss : stableSystem_p4 k d (Finset.Ico 0 k) (liftAB_p11 a) (liftAB_p11 b) J
      (fun n => (n + 1) % k))
    (hu : u ∈ V_SY_p4 (vecmatsV3_p4 l)) (hl : l ∈ B_SY1_p4 a b) :
    0 ≤ (WithLp.toLp 2
        (crossProduct (WithLp.ofLp (vecmatsV3_p4 l i))
          (WithLp.ofLp (vecmatsV3_p4 l (finNext i)))) : V3) ⬝ᵥ u := by
  sorry

/-- TECOXBM.hl:183 `IVS_RHO_NODE_IN_EDGE` (giant through Local_lemmas
`IVS_RHO_IDD`/`LOFA_IMP_EE_TWO_ELMS`; DISCHARGES). -/
theorem IVS_RHO_NODE_IN_EDGE_p11 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (v : V3) (hf : localFan_p4 V E FF) (hv : v ∈ V) :
    {v, ivsRhoNode1_p2 FF v} ∈ E := by
  sorry

/-- TECOXBM.hl:197 `RHO_IVS_IDD` (giant through Local_lemmas
`IVS_RHO_IDD`; DISCHARGES). -/
theorem RHO_IVS_IDD_p11 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (v : V3) (hf : localFan_p4 V E FF) (hv : v ∈ V) :
    rhoNode1_p2 FF (ivsRhoNode1_p2 FF v) = v := by
  sorry

/-- Service lemma (fw1): rows of the re-flattened vector read back as the
original vectors — the `VECMATS_MATVEC_ID` bridge (LA4:176, dih2k.hl:187)
at the `WithLp.ofLp` rendering used by `B_SY1_p4`'s flattening map. -/
private theorem fw1_row {k : ℕ} (v : Fin k → V3) (p : Fin k) :
    vecmatsV3_p4 (matvec_p4 (fun q : Fin k => WithLp.ofLp (v q))) p = v p := by
  show (WithLp.toLp 2
      (vecmats_p4 (matvec_p4 (fun q : Fin k => WithLp.ofLp (v q))) p) : V3) = v p
  rw [VECMATS_MATVEC_ID, WithLp.toLp_ofLp]

/-- TECOXBM.hl:207 `PROPERTIES_OF_FAN_IN_B_SY` (giant: row separation
inside `B_SY1`; DISCHARGES).  HOL proof shape: `B_SY1` membership gives
`CONDITION1_SY` (`a(i,j) ≤ norm(row i − row j)`), `stable_system` clause 2
gives `2 ≤ a(i,j)` for `i ≠ j` (TECOXBM branches only bookkeep the ℕ
`1..dimindex` vs `0..k-1` index shift — absorbed by `Fin k` here); combine
by transitivity (final `REAL_ARITH_TAC`). -/
theorem PROPERTIES_OF_FAN_IN_B_SY_p11 {k : ℕ} {a b : Fin k → Fin k → ℝ}
    {J : Finset (Finset ℕ)} {d : ℕ} (hk : 2 < k) (l : FinVec k 3)
    (i j : Fin k) (hij : i ≠ j)
    (hss : stableSystem_p4 k d (Finset.Ico 0 k) (liftAB_p11 a) (liftAB_p11 b) J
      (fun n => (n + 1) % k))
    (hl : l ∈ B_SY1_p4 a b) :
    (2:ℝ) ≤ ‖vecmatsV3_p4 l i - vecmatsV3_p4 l j‖ := by
  -- stable_system clause 2 (TECOXBM "THYGIANG2", the `2 ≤ a(i,j)` input).
  have h2 : ∀ x ∈ Finset.Ico 0 k, ∀ y ∈ Finset.Ico 0 k, x ≠ y →
      (2:ℝ) ≤ liftAB_p11 a x y := hss.2.1
  -- B_SY1 body (dih2k.hl:122): `l` flattens some `v` satisfying CONDITION1.
  obtain ⟨v, hvbody, hlv⟩ := hl
  have hcond : ∀ p q : Fin k, a p q ≤ ‖v p - v q‖ ∧ ‖v p - v q‖ ≤ b p q :=
    hvbody.2.1
  -- Rows of `l` read back as the `v` vectors (VECMATS_MATVEC_ID).
  have hrow : ∀ p : Fin k, vecmatsV3_p4 l p = v p := by
    intro p
    rw [← hlv]
    exact fw1_row v p
  rw [hrow i, hrow j]
  -- Clause 2 instantiated at the ℕ coe indices (TECOXBM MOD branches).
  have hge := h2 (i : ℕ) (Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.isLt⟩)
      (j : ℕ) (Finset.mem_Ico.mpr ⟨Nat.zero_le _, j.isLt⟩)
      (fun h => hij (Fin.eq_of_val_eq h))
  have hab : liftAB_p11 a (i : ℕ) (j : ℕ) = a i j := by
    unfold liftAB_p11
    rw [dif_pos ⟨i.isLt, j.isLt⟩]
  rw [hab] at hge
  exact hge.trans (hcond i j).1

/-- TECOXBM.hl:311 `AFF_GT_INTER_AFF_SY` (giant; DISCHARGES).  HOL
`aff {vec 0, y, z}` renders as `affineSpan ℝ {0, y, z}`. -/
theorem AFF_GT_INTER_AFF_SY_p11 {k : ℕ} {a b : Fin k → Fin k → ℝ}
    {J : Finset (Finset ℕ)} {d : ℕ} (hk : 2 < k) (l : FinVec k 3) (u w : V3)
    (i : Fin k)
    (hss : stableSystem_p4 k d (Finset.Ico 0 k) (liftAB_p11 a) (liftAB_p11 b) J
      (fun n => (n + 1) % k))
    (hsub : {u, w} ⊆ V_SY_p4 (vecmatsV3_p4 l)) (hn1 : ‖u - w‖ ≤ cstab_p4)
    (hn2 : (2:ℝ) ≤ ‖u - w‖)
    (hE : {u, w} ∉ E_SY_p4 (vecmatsV3_p4 l)) (hl : l ∈ B_SY1_p4 a b) :
    affGt {0} {u, w} ∩
        (affineSpan ℝ
          ({0, vecmatsV3_p4 l i, vecmatsV3_p4 l (finNext i)} : Set V3)) = ∅ := by
  sorry

/-- TECOXBM.hl:1456 `TECOXBM1` (giant through `convex_local_fan` +
`DETERMINE_WEDGE_IN_FAN`; DISCHARGES). -/
theorem TECOXBM1_p11 {k : ℕ} {a b : Fin k → Fin k → ℝ}
    {J : Finset (Finset ℕ)} {d : ℕ} (hk : 2 < k) (l : FinVec k 3) (u w : V3)
    (hss : stableSystem_p4 k d (Finset.Ico 0 k) (liftAB_p11 a) (liftAB_p11 b) J
      (fun n => (n + 1) % k))
    (hsub : {u, w} ⊆ V_SY_p4 (vecmatsV3_p4 l)) (hn1 : ‖u - w‖ ≤ cstab_p4)
    (hn2 : (2:ℝ) ≤ ‖u - w‖)
    (hE : {u, w} ∉ E_SY_p4 (vecmatsV3_p4 l)) (hl : l ∈ B_SY1_p4 a b) :
    ∀ x ∈ F_SY_p4 (vecmatsV3_p4 l),
      affGt {0} {u, w} ⊆ wedgeInFanGt_p11 x (E_SY_p4 (vecmatsV3_p4 l)) := by
  sorry

/-- TECOXBM.hl:1682 `TECOXBM2` (giant through
`NONPARALLEL_BALL_ANNULUS`; DISCHARGES).  HOL
`~(collinear ({vec 0} ∪ {u, w}))` ↔ `¬Collinear3 0 u w`. -/
theorem TECOXBM2_p11 {k : ℕ} {a b : Fin k → Fin k → ℝ}
    {J : Finset (Finset ℕ)} {d : ℕ} (hk : 2 < k) (l : FinVec k 3) (u w : V3)
    (hss : stableSystem_p4 k d (Finset.Ico 0 k) (liftAB_p11 a) (liftAB_p11 b) J
      (fun n => (n + 1) % k))
    (hsub : {u, w} ⊆ V_SY_p4 (vecmatsV3_p4 l)) (hn1 : ‖u - w‖ ≤ cstab_p4)
    (hn2 : (2:ℝ) ≤ ‖u - w‖)
    (hE : {u, w} ∉ E_SY_p4 (vecmatsV3_p4 l)) (hl : l ∈ B_SY1_p4 a b) :
    ¬Collinear3 0 u w := by
  sorry

/-- TECOXBM.hl:1726 `TECOXBM` — the conjunction of TECOXBM1/TECOXBM2
(the HOL proof pairs the two). -/
theorem TECOXBM_p11 {k : ℕ} {a b : Fin k → Fin k → ℝ}
    {J : Finset (Finset ℕ)} {d : ℕ} (hk : 2 < k) (l : FinVec k 3) (u w : V3)
    (hss : stableSystem_p4 k d (Finset.Ico 0 k) (liftAB_p11 a) (liftAB_p11 b) J
      (fun n => (n + 1) % k))
    (hsub : {u, w} ⊆ V_SY_p4 (vecmatsV3_p4 l)) (hn1 : ‖u - w‖ ≤ cstab_p4)
    (hn2 : (2:ℝ) ≤ ‖u - w‖)
    (hE : {u, w} ∉ E_SY_p4 (vecmatsV3_p4 l)) (hl : l ∈ B_SY1_p4 a b) :
    ¬Collinear3 0 u w ∧
      ∀ x ∈ F_SY_p4 (vecmatsV3_p4 l),
        affGt {0} {u, w} ⊆ wedgeInFanGt_p11 x (E_SY_p4 (vecmatsV3_p4 l)) :=
  ⟨TECOXBM2_p11 hk l u w hss hsub hn1 hn2 hE hl,
   TECOXBM1_p11 hk l u w hss hsub hn1 hn2 hE hl⟩

end Kepler.Text
