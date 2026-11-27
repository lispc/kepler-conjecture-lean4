/-
LocalAuto33 — Local Fan chapter appendix leftovers, two-file bundle
(skeleton-first pass, lane 33):

  - `scripts/local/AUEAHEH.hl` (2960 ln, 0 defs + 101 thms; H. L. Truong /
    T. Hales 2012-2013, "remaining conclusions from appendix to Local Fan
    chapter") — the diag-stabilisation arrow tree over the k = 4 systems:
    the `4I1 → 3M1` slice (`SCS_4I1_SLICE_02`/`AUEAHEH`), the four
    `BB_4X_IMP_BB_4Y` / `MM_4X_IMP_4Y` family struts
    (4I3→4T4/4M6', 4M2→4M6', 4M3'→4M6', 4M4'→4M7, 4M5'→4M8, 4M6'→4T5),
    the `stab → prop_equ/opp` re-indexing identities
    (`PROP_OPP_DIAG_*_13`), the slice arrows to the ear systems
    (`SCS_4M2_SLICE_13` .. `SCS_4M5_SLICE_13`, `SCS_4M4_SLICE_02`), the
    `SET_STAB`/`EXPAND_STAB_DIAG`/`SET_EQ_DIAG_STAB` set normalisations
    and the master arrows `VQFYMZY`/`BNAWVNH`/`RAWZDIB`/`MFKLVDK`/`RYPDIXT`.
  - `scripts/local/ARDBZYE.hl` (2907 ln, 0 defs + 81 thms) — the
    `scs_4I2` / `scs_4I1` terminal kit: the `is_scs_v39` / `scs_basic_v39`
    / `scs_k_v39` / `scs_J_v39` fact bank for the k = 4 concrete systems,
    the `scs_M`-emptyness quartet, the mod-4 diag calculus
    (`SCS_DIAG_4_CASES`, `SCS_DIAG_ADD1`, `SCS_DIAG_4_ADD*`,
    `EXPAND_DIAG_4(V)`, `EXPAND_STAB_DIAG_4`), the straightness /
    `EDGE_EQ_2` / `ear_acute` case bank consuming
    `main_nonlinear_terminal_v11`, and the master arrows `ARDBZYE`
    (`4I2 → 4T1, 4T2`) and `FYSSVEV` (`4I1 → 4I2, stab 4I1 0 2`).

FILE MAP (all names `_p33`-suffixed; source order kept inside each section)
  Section 0 (shared kit, this lane): `YXIONXL2_p33`, `OPP_IS_SCS_p33`
    (NEEDS the v39 twins of the Ocbicby lemmas — LocalAuto13's are over
    `ScsV39P13`), the mod-4 diag kit (`EXPAND_DIAG_4_p33`/`EXPAND_DIAG_4V_p33`
    — ARDBZYE items kept in Section 0 for the forward reference from
    `SET_EQ_DIAG_STAB_GEN4_p33`), the mod-4 diag case split
    `diag_pair_cases_p33`, the
    a/b table evaluations `a_diag_*_p33` / `b_diag_*_p33` / `a_edge_*` /
    `b_edge_*`, the general-k=4 set lemmas `SET_STAB_GEN4_p33`,
    `EXPAND_STAB_DIAG_GEN4_p33`, `SET_EQ_DIAG_STAB_GEN4_p33` (each
    instantiated once per concrete system), the stab field kit
    `stab_d_eq_p33`, `MMs_imp_BBs_p33`, the arrow scaffolds
    `ARROW_SPLIT_p33`, `FZIOTEF_SUBSET_p33`, `PRO_EQU_INV_p33` and the
    `pe_*_arrow_p33` prop-equation inverses.
  Section R (ARDBZYE, 81 thms): `GSXRFWM1_p33` .. `FYSSVEV_p33`.
  Section A (AUEAHEH, 101 thms): `SCS_DIAG_SCS_4I1_02_p33` ..
    `MM_4M6_IMP_STAB_4M6_p33`.

Encoding:
- HOL `real^3` <-> `V3` (Kepler.Geom); `dist(v i,v j)` <->
  `dist (v i) (v j)`; `vec 0` <-> `0`; `pi` <-> `Real.pi`.
- All toolkit defs (`is_scs_v39`, `scs_basic_v39`, `scs_M`, `MMs_v39`,
  `BBs_v39`, `scs_diag`, `scs_arrow_v39`, `scs_stab_diag_v39`,
  `scs_half_slice_v39`, `scs_slice_v39`, `scs_prop_equ_v39`,
  `scs_opp_v39`, `psort`, `funlist_v39`, `cs_adj`,
  `main_nonlinear_terminal_v11` and the concrete systems `scs_4I1` ..
  `scs_4M8`, `scs_3M1`, `scs_3T1`, `scs_3T3`, `scs_3T4`, `scs_3T6'`) are
  already ported in `Kepler.Text.LocalAuto1` (camelCase); this file adds
  no definitions.
- HOL `x MOD k` <-> `x % k`; `SUC i` <-> `i + 1`; `&n` <-> `(n : ℝ)`;
  `{}` <-> `∅`; `CARD` <-> `Set.ncard`; `{x | P}` set-builders <-> setOf.
- `sqrt8` <-> `Real.sqrt 8`; `cstab`, `h0` from `LocalAuto1`; `ups_x` <->
  `upsX` (Kepler.Geom); `dih_y` <-> `dihY` (Kepler.Text.SphereKit; DEDUP
  2026-09-19: use sites renamed from LocalAuto18's verbatim twin
  `dihY_p18`).
- Same-wave files LocalAuto28-32 are NOT imported; everything this lane
  needs from them is re-stated here as `_p33` twins with NEEDS markers
  (`YXIONXL2_p33`, `OPP_IS_SCS_p33`).
- Proved items: mod/order arithmetic (`omega`, `decide`), definitional
  fold of `funlistV39`/`csAdj`/`scsStabDiagV39` tables, and assembly of
  the imported scaffolds (`FZIOTEF_*`, `STAB_BB`, `YRTAFYH_p17`,
  `XWNHLMD_MM_p26`, `PRO_EQU_ID1`, `YXIONXL3`).  Items whose own body is
  complete but rest on a `sorry`-typed upstream twin are annotated
  "proved modulo ..." in their docstring.
- Giants are `sorry`; every `sorry` carries a NEEDS note naming the
  blocking HOL input (DISCHARGES convention).

DISCHARGES (2026-09-20, 23 of 48 sorries filled; 0 errors, 25 remaining):
  - the four funlist `is_scs` registries `SCS_4T4/4T5/4I3/3T3_IS_SCS_p33`
    (verbatim clone of LocalAuto29's private `isScs_mkFunlist_p29` skeleton
    as `_p33` + 16-cell residue sweeps);
  - the five opp-invariance twins `PROP_OPP_DIAG_*_13_p33` via the generic
    `PROP_OPP_DIAG_GEN4_p33` reflection identity `T i = 4 - ((2+i)%4+1)`
    (psort-class transfer `psort_T_p33` + per-system `funlist_T_p33` sweeps);
  - the `4I1` stab-class chain `EQ_DIAG_STAB_4I1_02_p33`,
    `SET_EQ_DIAG_STAB_4I1_02_p33`, `SET_EQ_DIAG_STAB_4I1_p33` (rotation
    identity `STAB_PE_ROT_p33`: `pe (stab 4I1 1 3) 1 = stab 4I1 0 2`);
  - the four mod-4 WLOG/min-diag struts `WLOG_4_BB_SCS_p33`,
    `WLOG_4_BB_SCS_DIAG_p33`, `DIST_DIAG_2_CASES_EQ_3_p33`,
    `ASSUME_MIN_DIAG_p33`;
  - the seven BB-table struts `BB_4I3_IMP_4T4_p33`, `BB_4M6_IMP_4T5_p33`,
    `BB_4I3_IMP_BB_4M6_p33`, `BB_4M2_IMP_BB_4M6_p33`, `BB_4M3_IMP_BB_4M6_p33`,
    `BB_4M4_IMP_BB_4M7_p33`, `BB_4M5_IMP_BB_4M8_p33` (driver `BB_mono_p33` +
    16-cell a/b-table class comparisons).
  REMAINING (25): the `main_nonlinear_terminal_v11` case banks (`ear_acute`,
  `EDGE_EQ_2_*`, `SCS_4I2_*`, `MM_4I2_*`, `ARDBZYE`, `SCS_4I1_*`, `FYSSVEV`),
  the half-slice identities (`SCS_*_SLICE_*`), `YXIONXL2/OPP_IS_SCS_p33`,
  `XWNHLMD_MM_p33`, `GSXRFWM1_p33` — real math downstream of still-`sorry`
  giants (`main_nonlinear_terminal_v11`, `YRTAFYH_p17`, Ocbicby twins).

DISCHARGES (2026-10-28, la33-ab-w1; 2 of the remaining 25): `OPP_IS_SCS_p33`
  (fan-free residue-involution sweep, standard-three axioms) and
  `XWNHLMD_MM_p33` (debt-consolidating wiring to the discharged
  `LocalAuto26.XWNHLMD_MM_p26` twin — sorryAx standing via the LA24 case
  bank, no new row).  `YXIONXL2_p33` stays: its closure needs a `ScsV39`
  `MM_SCS_OPP`, i.e. the fan/hypermap foundation deferred with
  `hypermapOfFan` (LocalAuto13 Section 6 block), not the fan-free sweep —
  see its docstring.

DISCHARGES (2026-10-28, la33yx2-w1; 1 more): `YXIONXL2_p33` closed — the
  `MM_SCS_OPP` slot is supplied by the fan-base module `Kepler.Text.FanBaseKit`
  (new `+import Kepler.Text.FanBaseKit` at the head; `MM_SCS_OPP_fb` delivers
  the `MMs`-transport of the negative-`peropp` realisation, standard three),
  and the `is_scs` slot by the la33-ab `OPP_IS_SCS_p33`.  The theorem now
  stands after `OPP_IS_SCS_p33` (its body consumes it; no forward refs) —
  see its docstring.

DISCHARGES (2026-10-28, la33-slice-w1; 6 of the remaining 23): the six
  half-slice arrows `SCS_4I1_SLICE_02_p33`, `SCS_4M2_SLICE_13_p33`,
  `SCS_4M3_SLICE_13_p33`, `SCS_4M4_SLICE_13_p33`, `SCS_4M4_SLICE_02_p33`,
  `SCS_4M5_SLICE_13_p33` — each as an `LKGRQUI_p27` instance over the
  `scs_half_slice_v39` record identities `la33slice_half_*` (the half-fold at
  `k' = 3` against the `scs_prop_equ_v39`/concrete ear twins, 3×3 mod-case
  table sweeps + J/D collars; `+import Kepler.Text.LocalAuto27` at the head
  for `LKGRQUI_p27`).  sorryAx standing via `LKGRQUI_p27`'s in-ledger roots
  (`XWITCCN_CASE_3_IS_SCS_p24`, `bodyClosed_p23`, `continuousOn_tauFun_p23`,
  LA35 `pmPlaneCrowding_p35`) — no new row.  `ARDBZYE_p33`/`FYSSVEV_p33`
  stay: their `main_nonlinear_terminal_v11` case-bank inputs are untouched
  this wave (transitive pollution `main_nonlinear_terminal_v11`, in ledger).

DISCHARGES (2026-10-28, la33-w2; 3 of the remaining 16): the master `4I2`
  arrow `ARDBZYE_p33`, the mid relay `SCS_4I1_ARROW_SCS_4I2_STAB_4I1_p33`
  and the master `4I1` arrow `FYSSVEV_p33` — each a definition-level/`FZIOTEF`
  assembly, zero new sorried declarations and zero new sorry (glue helpers
  `FZIOTEF_TRANS`/`FZIOTEF_BOTH_p33`/`SING_PAD_p33` only).  The terminal
  branches stay on the frozen leaves `SCS_4I2_IMP_SCS_4T1_p33`,
  `MM_4I2_IMP_4T2_4T1_p33`, `SCS_4I1_IMP_SCS_4I2_p33` (farm family:
  `RRCWNSJ`/`JCYFMRP_V3`/`JLXFDMJ` giants + `ear_acute`; HOL :1357/:2339/:2575
  — gap list in the lane DELIVERY).  sorryAx standing: via the `_hmn`
  hypothesis (口径 B) and the three leaves.  Master-cone direct-source net
  estimate (lane probe, M0/M1): +1 (rows out: `ARDBZYE_p33`/`FYSSVEV_p33`;
  attributed rows in: the three leaves) — 编排者裁决.

DISCHARGES (2026-11-05, la33-straight-w1; 2 more): `SCS_4I2_STRAIGHT_p33` and
  `SCS_4I2_STRAIGHT_ALL_p33` — the ear bound `ear_acute_p33` transported to
  the azimuth through `azim = dihV` (`azim_dihv_same`/`_compl`) and
  `dihV = dihY` (`DIHV_EQ_DIH_Y_4PT_B`), the `azim >= pi` branch killed by
  the convex-local-fan wedge bound `azim <= pi`; the two half-angles are
  then summed with `sum4_azim_fan` along the fan sector, and the four
  residues follow by 4-periodicity.  New private helpers:
  `upsX_pos_of_noncollinear_p33`, `azim_lt_half_pi_of_dihY_p33`,
  `azim_lt_half_pi_of_dihY_swap_p33` (zero new sorry, standard three).
  `MM_4I2_IMP_4T2_4T1_p33` stays: its `3 < dist` branch needs
  `EDGE_EQ_2_4I2_ALL_p33`, i.e. the `CJBDXXN`/`general_482_deformation`
  check-completeness leg (LocalAuto21, outside this file's import closure) —
  gap list in the lane DELIVERY.

DISCHARGES (2026-11-12, k3edge-w1; 1 of the 8 EDGE-cluster sorries): the
  mod-4 transport `EXPAND_DIAG_4_DIST_p33` — pure `EXPAND_DIAG_4_p33` /
  `SCS_DIAG_ADD1_p33` mod arithmetic riding `BB_VV_FUN_EQ_p26` (standard
  three, no `main_nonlinear_terminal_v11` content).  The remaining 5 kit
  items and the body `MM_4I2_IMP_4T2_4T1_p33` are NOT closable in this file:
  their HOL routes bottom out at `CUXVZOZ`/`CJBDXXN` (deformation engine,
  now proved clean in LocalAuto21), but LocalAuto21 transitively imports
  this file (LA21 -> LA16 -> LA33, LA16:109), so the engine is outside this
  file's import closure (import would create a cycle).  Conditional probes
  (reductions + body from the two primordial lemmas as hypotheses, all
  standard three) and the precise DEF-FIX unblock workorder are in the lane
  DELIVERY (k3edge-w1).

DISCHARGES (2026-11-12, k3edge-w1 wave 2; the remaining 6 of the 8 EDGE-cluster
  sorries): `EDGE_EQ_2_4I2_p33` / `EDGE_EQ_2_4I2_1_p33` as the
  `CUXVZOZ_p21`/`CJBDXXN_p21` (LocalAuto21, post-dagcut `04ab3cac`) instances
  at `p1 := i + 1`; `EDGE_EQ_2_4I2_2/3/ALL_p33` and the body
  `MM_4I2_IMP_4T2_4T1_p33` on top (`ASSUME_MIN_DIAG_p33` split + direct
  `BBsV39 scs4T2/scs4T1` walks + `XWNHLMD_MM_p33`).  New import
  `Kepler.Text.LocalAuto21` (cycle-free: dagcut broke LA21 -> LA16).  LA33
  sorry-decls 8 -> 2 (the two out-of-cluster stragglers `SCS_4I2_IMP_SCS_4T1`
  / `SCS_4I1_IMP_SCS_4I2` stay).  All seven = `[propext, Classical.choice,
  Quot.sound]`. -/

import Kepler.Text.FanBaseKit
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto12
import Kepler.Text.LocalAuto17
import Kepler.Text.LocalAuto18
import Kepler.Text.LocalAuto20
import Kepler.Text.LocalAuto21
import Kepler.Text.LocalAuto22
import Kepler.Text.LocalAuto26
import Kepler.Text.LocalAuto27
import Kepler.Text.LocalAuto29
import Kepler.Text.SphereKit
import Mathlib

set_option maxHeartbeats 5000000
set_option linter.unusedVariables false

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ## Section 0: shared kit (`_p33`) -/

/- HOL `OPP_IS_SCS` (Ocbicby.hl:2536 / YXIONXL2.hl:2536).
DISCHARGED 2026-10-28 (la33-ab-w1): fan-free.  The 21-conjunct `is_scs_v39`
check of the `peropp2 s.a k` records goes through the residue involution
`φ x = k - (x % k + 1)` (HOL `OPP_SUC_MOD`), the reversed adjacency
`φ i = (φ (i + 1) + 1) % k` for the `b i (i + 1)`-shaped bounds, the
orientation swap on the `J`-adjacency, and the bad-set re-indexing
`i ↦ k - 1 - ((i + 1) % k)` for the ncard bound (the HOL
`CARD_IMAGE_INJ_EQ` block); standard-three axioms, no `sorry` upstream. -/

section OppKit

/-- Residue `φ x = k - (x % k + 1)` is below `k` for `1 ≤ k`. -/
private theorem la33opp_phi_lt {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    k - (x % k + 1) < k := by
  have h : x % k < k := Nat.mod_lt x (by omega)
  omega

/-- Equal residues below `k` give equal indices. -/
private theorem la33opp_mod_eq {k p q : ℕ} (h : p % k = q % k) (hp : p < k)
    (hq : q < k) : p = q := by
  have h1 : p % k = p := Nat.mod_eq_of_lt hp
  have h2 : q % k = q := Nat.mod_eq_of_lt hq
  omega

/-- HOL `OPP_SUC_MOD` (YXIONXL2.hl:381): `φ` is an involution on residues. -/
private theorem la33opp_phi_inv {k : ℕ} (hk : k ≠ 0) (x : ℕ) :
    k - ((k - (x % k + 1)) % k + 1) = x % k := by
  have hlt : x % k < k := Nat.mod_lt x (by omega)
  have h1 : (k - (x % k + 1)) % k = k - (x % k + 1) :=
    Nat.mod_eq_of_lt (by have := hlt; omega)
  rw [h1]
  omega

/-- The `φ`-pair `(φ i, φ (i + 1))` is a reversed adjacent pair modulo `k`:
`φ i = (φ (i + 1) + 1) % k`. -/
private theorem la33opp_pair_adj {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    k - (i % k + 1) = (k - ((i + 1) % k + 1) + 1) % k := by
  have hi : i % k < k := Nat.mod_lt i (by omega)
  by_cases hlt : i % k + 1 < k
  · have hw1 : (i + 1) % k = i % k + 1 := by
      rw [← Nat.mod_add_mod i k 1]
      exact Nat.mod_eq_of_lt hlt
    rw [hw1]
    have hR : k - (i % k + 1 + 1) + 1 < k := by have := hi; omega
    rw [Nat.mod_eq_of_lt hR]
    omega
  · have heq : i % k + 1 = k := by omega
    have hw1 : (i + 1) % k = 0 := by
      rw [← Nat.mod_add_mod i k 1, heq, Nat.mod_self]
    rw [hw1, heq, Nat.sub_self]
    have hR : k - (0 + 1 : ℕ) + 1 = k := by omega
    rw [hR, Nat.mod_self]

/-- Orientation swap: if the `φ`-pair satisfies `φ y % k = (φ x + 1) % k`
then `x % k = (y + 1) % k` (transports the `s.J`-adjacency through the
opposite re-indexing, orientations swapped). -/
private theorem la33opp_adj_swap {k : ℕ} (hk : 1 ≤ k) {x y : ℕ}
    (h : (k - (y % k + 1)) % k = (k - (x % k + 1) + 1) % k) :
    x % k = (y + 1) % k := by
  have hx : x % k < k := Nat.mod_lt x (by omega)
  have hy : y % k < k := Nat.mod_lt y (by omega)
  have hmod : (k - (y % k + 1)) % k = k - (y % k + 1) :=
    Nat.mod_eq_of_lt (by have := hy; omega)
  rw [hmod] at h
  have hrhs : (k - (x % k + 1) + 1) % k = (k - x % k) % k := by
    have hsh : k - (x % k + 1) + 1 = k - x % k := by have := hx; omega
    rw [hsh]
  rw [hrhs] at h
  rw [(Nat.mod_add_mod y k 1).symm]
  by_cases hx0 : x % k = 0
  · have h2 : (k - x % k) % k = 0 := by rw [hx0, Nat.sub_zero, Nat.mod_self]
    rw [h2] at h
    have hyk : y % k + 1 = k := by have := h; have := hy; omega
    rw [hx0, hyk, Nat.mod_self]
  · have h2 : (k - x % k) % k = k - x % k :=
      Nat.mod_eq_of_lt (by have := hx; omega)
    rw [h2] at h
    have hxy : y % k + 1 = x % k := by
      have h3 := h; have := hy; have := hx; omega
    rw [hxy]
    exact (Nat.mod_modEq x k).symm

/-- Adjacent-pair value transport: `x % k = (y + 1) % k` makes the value
`b x y` an adjacent value `b m (m + 1)` with `m = y % k` (the HOL shape
used throughout `OPP_IS_SCS`; residue reduction via the LocalAuto12 public
`periodic2Mod1/2` kit). -/
private theorem la33opp_b_adj {k : ℕ} {b : ℕ → ℕ → ℝ}
    (hk : 1 ≤ k) (hper : Periodic2 b k) (hsymg : ∀ i j, b i j = b j i)
    {x y : ℕ} (h : x % k = (y + 1) % k) :
    b x y = b (y % k) (y % k + 1) := by
  have hk0 : k ≠ 0 := by omega
  have hylt : y % k < k := Nat.mod_lt y (by omega)
  have hyk : (y + 1) % k = (y % k + 1) % k := (Nat.mod_add_mod y k 1).symm
  rw [hyk] at h
  have hred : b (x % k) (y % k) = b x y :=
    (periodic2Mod1 hk0 hper x (y % k)).trans (periodic2Mod2 hk0 hper x y)
  rw [← hred]
  by_cases hlt : y % k + 1 < k
  · have hxk : x % k = y % k + 1 := by rw [h, Nat.mod_eq_of_lt hlt]
    rw [hxk, hsymg (y % k + 1) (y % k)]
  · have heq : y % k + 1 = k := by omega
    have hxk : x % k = 0 := by rw [h, heq, Nat.mod_self]
    rw [hxk, hsymg 0 (y % k)]
    exact (hper (y % k) 0).2.symm.trans
      (congrArg (b (y % k)) (show (0 : ℕ) + k = y % k + 1 from by rw [Nat.zero_add, heq]))

/-- Pointwise key: the `(i, i + 1)`-value of the opposite re-indexing is
the reversed adjacent value at the successor representative
`m = k - 1 - ((i + 1) % k)`. -/
private theorem la33opp_key {k : ℕ} {g : ℕ → ℕ → ℝ}
    (hk : 1 ≤ k) (hper : Periodic2 g k) (hsymg : ∀ i j, g i j = g j i) (i : ℕ) :
    g (k - (i % k + 1)) (k - ((i + 1) % k + 1))
      = g (k - 1 - ((i + 1) % k)) (k - 1 - ((i + 1) % k) + 1) := by
  have htr := la33opp_b_adj (b := g) hk hper hsymg
    (x := k - (i % k + 1)) (y := k - ((i + 1) % k + 1))
    (by rw [Nat.mod_eq_of_lt (la33opp_phi_lt hk i)]; exact la33opp_pair_adj hk i)
  rw [htr, Nat.mod_eq_of_lt (la33opp_phi_lt hk (i + 1))]
  rw [show k - ((i + 1) % k + 1) = k - 1 - ((i + 1) % k) from by
    have hw : (i + 1) % k < k := Nat.mod_lt (i + 1) (by omega)
    omega]

end OppKit

/-- HOL `OPP_IS_SCS` (Ocbicby.hl:2536 / YXIONXL2.hl:2536).  See the
docstring above for the discharge note. -/
theorem OPP_IS_SCS_p33 (s : ScsV39) (hs : isScsV39 s) : isScsV39 (scsOppV39 s) := by
  obtain ⟨hd, h3, hk6, hplo, hphi, hpstr, -, hpa, hpam, hpbm, hpb, hpJ, hsym,
    hch, hdiag0, hdiag, hb3, hbc, hJstruct, hJab, hcard⟩ := hs
  have hk0 : s.k ≠ 0 := by omega
  have hk1 : 1 ≤ s.k := by omega
  have hsymb : ∀ x y, s.b x y = s.b y x := fun x y => (hsym x y).2.2.2.1
  have hsymbA : ∀ x y, s.a x y = s.a y x := fun x y => (hsym x y).1
  refine ⟨hd, h3, hk6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact peropp_periodic s.lo s.k
  · exact peropp_periodic s.hi s.k
  · exact peropp_periodic s.str s.k
  · exact peropp_periodic s.str s.k
  · intro p q
    show s.a (s.k - ((p + s.k) % s.k + 1)) (s.k - (q % s.k + 1))
        = s.a (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) ∧
      s.a (s.k - (p % s.k + 1)) (s.k - ((q + s.k) % s.k + 1))
        = s.a (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
    rw [Nat.add_mod_right, Nat.add_mod_right]
    exact ⟨rfl, rfl⟩
  · intro p q
    show s.am (s.k - ((p + s.k) % s.k + 1)) (s.k - (q % s.k + 1))
        = s.am (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) ∧
      s.am (s.k - (p % s.k + 1)) (s.k - ((q + s.k) % s.k + 1))
        = s.am (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
    rw [Nat.add_mod_right, Nat.add_mod_right]
    exact ⟨rfl, rfl⟩
  · intro p q
    show s.bm (s.k - ((p + s.k) % s.k + 1)) (s.k - (q % s.k + 1))
        = s.bm (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) ∧
      s.bm (s.k - (p % s.k + 1)) (s.k - ((q + s.k) % s.k + 1))
        = s.bm (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
    rw [Nat.add_mod_right, Nat.add_mod_right]
    exact ⟨rfl, rfl⟩
  · intro p q
    show s.b (s.k - ((p + s.k) % s.k + 1)) (s.k - (q % s.k + 1))
        = s.b (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) ∧
      s.b (s.k - (p % s.k + 1)) (s.k - ((q + s.k) % s.k + 1))
        = s.b (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
    rw [Nat.add_mod_right, Nat.add_mod_right]
    exact ⟨rfl, rfl⟩
  · intro p q
    show s.J (s.k - ((p + s.k) % s.k + 1)) (s.k - (q % s.k + 1))
        = s.J (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) ∧
      s.J (s.k - (p % s.k + 1)) (s.k - ((q + s.k) % s.k + 1))
        = s.J (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
    rw [Nat.add_mod_right, Nat.add_mod_right]
    exact ⟨rfl, rfl⟩
  · intro p q
    exact ⟨(hsym (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))).1,
      (hsym (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))).2.1,
      (hsym (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))).2.2.1,
      (hsym (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))).2.2.2.1,
      (hsym (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))).2.2.2.2⟩
  · intro p q
    exact hch (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
  · intro p
    exact hdiag0 (s.k - (p % s.k + 1))
  · intro p q hpq
    have hne : s.k - (p % s.k + 1) ≠ s.k - (q % s.k + 1) := by
      intro hcon
      have e1 : s.k - ((s.k - (p % s.k + 1)) % s.k + 1) = p % s.k := la33opp_phi_inv hk0 p
      have e2 : s.k - ((s.k - (q % s.k + 1)) % s.k + 1) = q % s.k := la33opp_phi_inv hk0 q
      rw [Nat.mod_eq_of_lt (la33opp_phi_lt hk1 p)] at e1
      rw [Nat.mod_eq_of_lt (la33opp_phi_lt hk1 q)] at e2
      exact hpq.2.2 (la33opp_mod_eq (k := s.k) (by rw [← e1, ← e2, hcon]) hpq.1 hpq.2.1)
    show 2 ≤ s.a (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
    exact hdiag _ _ ⟨la33opp_phi_lt hk1 p, la33opp_phi_lt hk1 q, hne⟩
  · intro p hp3
    show s.b (s.k - (p % s.k + 1)) (s.k - ((p + 1) % s.k + 1)) < 4
    rw [la33opp_key hk1 hpb hsymb p]
    exact hb3 _ hp3
  · intro p hp6
    show s.b (s.k - (p % s.k + 1)) (s.k - ((p + 1) % s.k + 1)) ≤ cstab
    rw [la33opp_key hk1 hpb hsymb p]
    exact hbc _ hp6
  · intro p q hpq
    show q % s.k = (p + 1) % s.k ∨ p % s.k = (q + 1) % s.k
    have hJs : s.J (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) := hpq
    rcases hJstruct _ _ hJs with h | h
    · exact Or.inr (la33opp_adj_swap hk1 h)
    · exact Or.inl (la33opp_adj_swap hk1 h)
  · intro p q hpq
    show s.a (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) = Real.sqrt 8 ∧
      s.b (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) = cstab
    exact hJab _ _ hpq
  · -- the ncard bound: the bad set of the opposite reindexes to the bad
    -- set of `s` along the successor representative `i ↦ k - 1 - ((i+1)%k)`
    show {i | i < s.k ∧ (2 * h0 < s.b (s.k - (i % s.k + 1))
        (s.k - ((i + 1) % s.k + 1)) ∨
        2 < s.a (s.k - (i % s.k + 1)) (s.k - ((i + 1) % s.k + 1)))}.ncard + s.k ≤ 6
    have hcardT : {i | i < s.k ∧ (2 * h0 < s.b (s.k - (i % s.k + 1))
          (s.k - ((i + 1) % s.k + 1)) ∨
        2 < s.a (s.k - (i % s.k + 1)) (s.k - ((i + 1) % s.k + 1)))}.ncard
        = {j | j < s.k ∧ (2 * h0 < s.b j (j + 1) ∨ 2 < s.a j (j + 1))}.ncard := by
      refine Set.ncard_congr
        (f := fun i (_ : i ∈ (_ : Set ℕ)) => s.k - 1 - ((i + 1) % s.k)) ?_ ?_ ?_
      · rintro i ⟨hi, hbad | hbad⟩
        · have hlt : (i + 1) % s.k < s.k := Nat.mod_lt (i + 1) (by omega)
          refine ⟨by omega, ?_⟩
          rw [la33opp_key hk1 hpb hsymb i] at hbad
          exact Or.inl hbad
        · have hlt : (i + 1) % s.k < s.k := Nat.mod_lt (i + 1) (by omega)
          refine ⟨by omega, ?_⟩
          rw [la33opp_key hk1 hpa hsymbA i] at hbad
          exact Or.inr hbad
      · rintro i j hi hb hcon
        obtain ⟨hi, -⟩ := hi
        obtain ⟨hj, -⟩ := hb
        have hcon' : s.k - 1 - ((i + 1) % s.k) = s.k - 1 - ((j + 1) % s.k) := hcon
        by_cases hik : i + 1 < s.k
        · by_cases hjk : j + 1 < s.k
          · have e1 : (i + 1) % s.k = i + 1 := Nat.mod_eq_of_lt hik
            have e2 : (j + 1) % s.k = j + 1 := Nat.mod_eq_of_lt hjk
            rw [e1, e2] at hcon'
            omega
          · have e1 : (i + 1) % s.k = i + 1 := Nat.mod_eq_of_lt hik
            have hjk1 : j + 1 = s.k := by omega
            have e2 : (j + 1) % s.k = 0 := by rw [hjk1, Nat.mod_self]
            rw [e1, e2] at hcon'
            omega
        · by_cases hjk : j + 1 < s.k
          · have hjk1 : i + 1 = s.k := by omega
            have e1 : (i + 1) % s.k = 0 := by rw [hjk1, Nat.mod_self]
            have e2 : (j + 1) % s.k = j + 1 := Nat.mod_eq_of_lt hjk
            rw [e1, e2] at hcon'
            omega
          · have hik1 : i + 1 = s.k := by omega
            have hjk1 : j + 1 = s.k := by omega
            have e1 : (i + 1) % s.k = 0 := by rw [hik1, Nat.mod_self]
            have e2 : (j + 1) % s.k = 0 := by rw [hjk1, Nat.mod_self]
            rw [e1, e2] at hcon'
            omega
      · rintro j ⟨hj, hbad⟩
        set i := (2 * s.k - 2 - j) % s.k with hiv
        have hi : i < s.k := by rw [hiv]; exact Nat.mod_lt _ (by omega)
        have hi1 : (i + 1) % s.k = (2 * s.k - 1 - j) % s.k := by
          rw [hiv, Nat.mod_add_mod (2 * s.k - 2 - j) s.k 1,
            show 2 * s.k - 2 - j + 1 = 2 * s.k - 1 - j from by omega]
        have hfi : s.k - 1 - ((i + 1) % s.k) = j := by
          rw [hi1]
          by_cases hjk1 : j = s.k - 1
          · rw [hjk1, show 2 * s.k - 1 - (s.k - 1) = s.k from by omega, Nat.mod_self]
            omega
          · have hmod : (2 * s.k - 1 - j) % s.k = s.k - 1 - j := by
              have hj2 : j ≤ s.k - 2 := by omega
              rw [show 2 * s.k - 1 - j = s.k + (s.k - 1 - j) from by omega,
                Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_modEq _ _,
                Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            omega
        refine ⟨i, ⟨hi, ?_⟩, hfi⟩
        rw [la33opp_key hk1 hpb hsymb i, la33opp_key hk1 hpa hsymbA i, hfi]
        exact hbad
    rw [hcardT]
    exact hcard
  -- DISCHARGES: NEEDS Ocbicby.hl `OPP_IS_SCS` over `ScsV39`
  -- (2026-10-28, la33-ab-w1: fan-free sweep, no `sorry` upstream).

/-- The `MMs`-nonemptiness slot of `YXIONXL2_p33` (HOL `MM_SCS_OPP`,
YXIONXL2.hl:3370): any `MMs`-realisation `vv` of `s` transports, via the
negative `peropp` re-indexation, to a realisation of `scsOppV39 s`.
DISCHARGED 2026-10-28 (la33yx2-w1): wired to `FanBaseKit.MM_SCS_OPP_fb`
(`BBprime2` slot = `BBPRIME2_SYM_0_fb`, str slot = fan non-collinearity +
`AZIM_NEG_fb` + flip re-indexation + periodic transfer; standard three).
The `scsOppV39` involution (`FanBaseKit.SCS_OPP_REFL_fb`) is not needed at
this slot: `MM_SCS_OPP_fb` states the transport in the direct `s → scsOppV39 s`
direction. -/
private theorem mmOpp_ne_p33 (s : ScsV39) (hs : isScsV39 s) (hk : 3 < s.k)
    {v : ℕ → V3} (hmm : MMsV39 s v) : MMsV39 (scsOppV39 s) ≠ ∅ := by
  have hw' : MMsV39 (scsOppV39 s) (fun i => -(peropp v s.k i)) :=
    MM_SCS_OPP_fb s v s.k rfl hs (by omega) hmm
  intro hcon
  rw [hcon] at hw'
  exact hw'

/-- HOL `YXIONXL2` (Ocbicby.hl; the terminal arrow to the opposite system).
NEEDS: the `ScsV39` twin of `LocalAuto13.YXIONXL2_p13` (the peropp
re-indexing transports `BBprime`/`MMs` for `3 < k`).
LANE NOTE 2026-10-28 (la33-ab-w1): the closure reduces to a `ScsV39`
`MM_SCS_OPP` (YXIONXL2.hl:3370 — the `MMs`-nonemptiness witness of the
`scs_arrow_v39` disjunction); that HOL body leans on `BBPRIME2_SYM_0`
(:3355) and `LOCAL_FAN_DUAL_SYM_0` (:1558) — the fan/hypermap foundation
deferred with `hypermapOfFan` (the all-`sorry` LocalAuto13 Section 6
block, plus the pending `azim`-negation kit).  This is the fan-heavy half
of the Ocbicby pair; the fan-free half `OPP_IS_SCS_p33` is discharged in
the preceding block.
DISCHARGED 2026-10-28 (la33yx2-w1): the deferred `MM_SCS_OPP` slot is now
supplied by the FanBaseKit lemma `MM_SCS_OPP_fb` (the `BBprime2`-symmetry +
str/lo/hi/am/bm transports of the negative-`peropp` realisation
`fun i => -(peropp vv k i)`), the `is_scs` slot by `OPP_IS_SCS_p33` above,
and the `3 < k` gate is the hypothesis `hk` verbatim (HOL `~(k<=3)`).
Position note: this theorem now stands after `OPP_IS_SCS_p33`, which its
body consumes (Lean has no forward references).
Standard three. -/
theorem YXIONXL2_p33 (s : ScsV39) (hs : isScsV39 s) (hk : 3 < s.k) :
    scsArrowV39 {s} {scsOppV39 s} := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    exact OPP_IS_SCS_p33 s hs
  · by_cases hex : (MMsV39 s).Nonempty
    · obtain ⟨v, hv⟩ := hex
      exact Or.inr ⟨scsOppV39 s, rfl, mmOpp_ne_p33 s hs hk hv⟩
    · refine Or.inl fun t ht => ?_
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact Set.not_nonempty_iff_eq_empty.mp hex
  -- DISCHARGES: NEEDS Ocbicby.hl `YXIONXL2` over `ScsV39`
  -- (2026-10-28, la33yx2-w1: `MMs` slot = `FanBaseKit.MM_SCS_OPP_fb` via the
  -- private `mmOpp_ne_p33`, `is_scs` slot = `OPP_IS_SCS_p33` (la33-ab-w1),
  -- `3 < k` gate = hypothesis; standard three).

/-- HOL `PROP_EQU_IS_SCS` (YXIONXL.hl:589).  DISCHARGED 2026-09-19: verbatim
`LocalAuto12.PROP_EQU_IS_SCS` (proved there; the heavy conjunct is the
`is_scs_v39` ncard bound via the bijection `j ↦ (i + j) % k`). -/
theorem PROP_EQU_IS_SCS_p33 {s : ScsV39} {k : ℕ} (hk : s.k = k) (hs : isScsV39 s)
    (i : ℕ) : isScsV39 (scsPropEquV39 s i) := PROP_EQU_IS_SCS hk hs i

/-- HOL `YXIONXL3` (YXIONXL.hl:2573): cyclic re-indexing is an arrow.
DISCHARGED 2026-09-19: verbatim `LocalAuto12.YXIONXL3` (proved there via
`PROP_EQU_IS_SCS` + `TRANS_MMS_SUBSET`). -/
theorem YXIONXL3_p33 (s : ScsV39) (i : ℕ) (hs : isScsV39 s) :
    scsArrowV39 {s} {scsPropEquV39 s i} := YXIONXL3 s i hs

/-- HOL `PRO_EQU_ID1` (YXIONXL.hl:2212): the finite-order identity of the
prop-equation re-indexing.  DISCHARGED 2026-09-19: verbatim
`LocalAuto12.PRO_EQU_ID1` (proved there; mod-cycle arithmetic). -/
theorem PRO_EQU_ID1_p33 {s : ScsV39} {k : ℕ} (hk : s.k = k) (hs : isScsV39 s)
    (i : ℕ) : s = scsPropEquV39 (scsPropEquV39 s i) (k - i % k) := PRO_EQU_ID1 hk hs i

/-- WIRE `LocalAuto26.XWNHLMD_MM_p26` (verbatim twin; printed types equal,
probe-checked).  Debt-consolidating wiring, sorryAx standing: the twin is
discharged (2026-09-20, `TAUSTAR_LE_0_XWNHLMD_p26` + `SGTRNAF_p27`), but
the axiom arrives via `SGTRNAF_p27` -> `UXCKFPE2_p27` -> `UXCKFPE_p24`
from the LA24 case bank (`XWITCCN_CASE_3/4/5/6_IS_SCS_p24`, sorries at
LA24:1387/1128/1163/1196 — the same single root bank as the SF-71
`XWNHLMD_discharged` exit, already inside the 151-cone; no new row); the
debt has that known root bank and self-clears when the four cases close.
(Supersedes the stale NEEDS `XWITCCN`/`MMS_NONEMPTY` note: the discharged
LocalAuto26 twin is directly wirable.) -/
theorem XWNHLMD_MM_p33 (s s' : ScsV39) (v : ℕ → V3) (hs : isScsV39 s)
    (hs' : isScsV39 s') (hb : scsBasicV39 s) (hb' : scsBasicV39 s')
    (hk : s.k = s'.k) (hv : v ∈ MMsV39 s) (hv' : BBsV39 s' v)
    (hds : s.d ≤ s'.d) : MMsV39 s' ≠ ∅ :=
  XWNHLMD_MM_p26 s s' v hs hs' hb hb' hk hv hv' hds
  -- DISCHARGES: NEEDS PPBTYDQ.hl `XWNHLMD_MM`
  -- (2026-10-28, la33-ab-w1: wired to the discharged LocalAuto26 twin —
  -- SF-71 sibling, debt-consolidating, sorryAx standing at the LA24 bank).

theorem stab_d_eq_p33 (s : ScsV39) (i j : ℕ) : (scsStabDiagV39 s i j).d = s.d := rfl

theorem MMs_imp_BBs_p33 {s : ScsV39} {v : ℕ → V3} (hv : v ∈ MMsV39 s) : BBsV39 s v := by
  obtain ⟨⟨⟨hbb, -, -⟩, -⟩, -, -, -, -⟩ := hv
  exact hbb

/-- The mod-4 residue case split of a `scs_diag 4` pair. -/
theorem diag_pair_cases_p33 (i j : ℕ) (h : scsDiag 4 i j) :
    (i % 4 = 0 ∧ j % 4 = 2) ∨ (i % 4 = 1 ∧ j % 4 = 3) ∨
      (i % 4 = 2 ∧ j % 4 = 0) ∨ (i % 4 = 3 ∧ j % 4 = 1) := by
  have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
  have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
  obtain ⟨hd1, hd2, hd3⟩ := h
  have e1 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  have e2 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases e1 with hi | hi | hi | hi <;> rcases e2 with hj | hj | hj | hj <;> omega

/-- HOL `EXPAND_DIAG_4` (ARDBZYE.hl:1947; kept in Section 0 for the
forward reference from `SET_EQ_DIAG_STAB_GEN4_p33`). -/
theorem EXPAND_DIAG_4_p33 (i j : ℕ) (h : scsDiag 4 i j) : j % 4 = (i + 2) % 4 := by
  rcases diag_pair_cases_p33 i j h with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  all_goals omega

/-- HOL `EXPAND_DIAG_4V` (ARDBZYE.hl:2772; kept in Section 0 for the
forward reference from `SET_EQ_DIAG_STAB_GEN4_p33`). -/
theorem EXPAND_DIAG_4V_p33 (i j : ℕ) : scsDiag 4 i j ↔ j % 4 = (i + 2) % 4 := by
  constructor
  · exact EXPAND_DIAG_4_p33 i j
  · intro h
    rw [scsDiag]
    omega

/-! ### a/b table evaluations (csAdj systems) -/

theorem a_edge_4I1_p33 (i : ℕ) : scs4I1.a i (i + 1) = 2 := by
  simp only [scs4I1, mkUnadornedV39, csAdj, if_neg (by omega : ¬(i % 4 = (i + 1) % 4))]
  simp

theorem b_edge_4I1_p33 (i : ℕ) : scs4I1.b i (i + 1) = 2 * h0 := by
  simp only [scs4I1, mkUnadornedV39, csAdj, if_neg (by omega : ¬(i % 4 = (i + 1) % 4))]
  simp

theorem a_diag_4I1_p33 (i j : ℕ) (h : scsDiag 4 i j) : scs4I1.a i j = 2 * h0 := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [scs4I1, mkUnadornedV39, csAdj]; split_ifs <;> first | rfl | (exfalso; omega)

theorem b_diag_4I1_p33 (i j : ℕ) (h : scsDiag 4 i j) : scs4I1.b i j = 6 := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [scs4I1, mkUnadornedV39, csAdj]; split_ifs <;> first | rfl | (exfalso; omega)

theorem a_edge_4I2_p33 (i : ℕ) : scs4I2.a i (i + 1) = 2 := by
  simp only [scs4I2, mkUnadornedV39, csAdj, if_neg (by omega : ¬(i % 4 = (i + 1) % 4))]
  simp

theorem b_edge_4I2_p33 (i : ℕ) : scs4I2.b i (i + 1) = 2 * h0 := by
  simp only [scs4I2, mkUnadornedV39, csAdj, if_neg (by omega : ¬(i % 4 = (i + 1) % 4))]
  simp

theorem a_diag_4I2_p33 (i j : ℕ) (h : scsDiag 4 i j) : scs4I2.a i j = 3 := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [scs4I2, mkUnadornedV39, csAdj]; split_ifs <;> first | rfl | (exfalso; omega)

theorem b_diag_4I2_p33 (i j : ℕ) (h : scsDiag 4 i j) : scs4I2.b i j = 6 := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [scs4I2, mkUnadornedV39, csAdj]; split_ifs <;> first | rfl | (exfalso; omega)


/-- DISCHARGED 2026-09-19: verbatim `LocalAuto29.SCS_4M6_IS_SCS_p29`
(funlist isScs skeleton, 16-cell residue sweeps). -/
theorem is_scs_4M6_p33 : isScsV39 scs4M6' := SCS_4M6_IS_SCS_p29

/-- DISCHARGED 2026-09-19: verbatim `LocalAuto29.SCS_4M7_IS_SCS_p29`. -/
theorem is_scs_4M7_p33 : isScsV39 scs4M7 := SCS_4M7_IS_SCS_p29

/-- DISCHARGED 2026-09-19: verbatim `LocalAuto29.SCS_4M8_IS_SCS_p29`. -/
theorem is_scs_4M8_p33 : isScsV39 scs4M8 := SCS_4M8_IS_SCS_p29

/-- DISCHARGED 2026-09-19: verbatim `LocalAuto29.SCS_4M3_IS_SCS_p29`. -/
theorem is_scs_4M3_p33 : isScsV39 scs4M3' := SCS_4M3_IS_SCS_p29

/-- DISCHARGED 2026-09-19: verbatim `LocalAuto29.SCS_4M4_IS_SCS_p29`. -/
theorem is_scs_4M4_p33 : isScsV39 scs4M4' := SCS_4M4_IS_SCS_p29

/-- DISCHARGED 2026-09-19: verbatim `LocalAuto29.SCS_4M5_IS_SCS_p29`. -/
theorem is_scs_4M5_p33 : isScsV39 scs4M5' := SCS_4M5_IS_SCS_p29

theorem K_SCS_4M3_p33 : scs4M3'.k = 4 := rfl

theorem K_SCS_4M4_p33 : scs4M4'.k = 4 := rfl

theorem K_SCS_4M5_p33 : scs4M5'.k = 4 := rfl

theorem K_SCS_4M7_p33 : scs4M7.k = 4 := rfl

theorem K_SCS_4M8_p33 : scs4M8.k = 4 := rfl

theorem SCS_4M3_BASIC_p33 : scsBasicV39 scs4M3' := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

theorem SCS_4M4_BASIC_p33 : scsBasicV39 scs4M4' := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

theorem SCS_4M5_BASIC_p33 : scsBasicV39 scs4M5' := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

theorem SCS_4M7_BASIC_p33 : scsBasicV39 scs4M7 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

theorem SCS_4M8_BASIC_p33 : scsBasicV39 scs4M8 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- Reflexive arrow on a singleton system. -/
theorem REFL_SING_p33 (y : ScsV39) (h : isScsV39 y) : scsArrowV39 {y} {y} :=
  FZIOTEF_REFL _ (fun t ht => by rw [Set.mem_singleton_iff] at ht; subst ht; exact h)

/-- The `{s} → {y}` arrow scaffold: `y` is `is_scs`, and any `MMs`-witness
for `s` yields a witness for `y`. -/
theorem ARROW_SING_p33 (s y : ScsV39) (hisy : isScsV39 y)
    (hmm : ∀ v : ℕ → V3, v ∈ MMsV39 s → MMsV39 y ≠ ∅) : scsArrowV39 {s} {y} := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at ht; subst ht; exact hisy
  · by_cases hex : (MMsV39 s).Nonempty
    · obtain ⟨v, hv⟩ := hex
      exact Or.inr ⟨y, rfl, hmm v hv⟩
    · refine Or.inl fun t ht => ?_
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact Set.not_nonempty_iff_eq_empty.mp hex

/-! ### a-table evaluations at diag pairs (funlist systems) -/

theorem a_diag_4I3_p33 (i j : ℕ) (h : scsDiag 4 i j) : scs4I3.a i j = Real.sqrt 8 := by
  rcases diag_pair_cases_p33 i j h with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  all_goals simp [scs4I3, mkUnadornedV39, funlistV39, psort, assocdV39, r1, r2, h.1]

theorem a_diag_4M2_p33 (i j : ℕ) (h : scsDiag 4 i j) : scs4M2.a i j = 2 * h0 := by
  rcases diag_pair_cases_p33 i j h with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  all_goals simp [scs4M2, mkUnadornedV39, funlistV39, psort, assocdV39, r1, r2, h.1]

theorem a_diag_4M3_p33 (i j : ℕ) (h : scsDiag 4 i j) : scs4M3'.a i j = Real.sqrt 8 := by
  rcases diag_pair_cases_p33 i j h with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  all_goals simp [scs4M3', mkUnadornedV39, funlistV39, psort, assocdV39, r1, r2, h.1]

theorem a_diag_4M4_p33 (i j : ℕ) (h : scsDiag 4 i j) : scs4M4'.a i j = 2 * h0 := by
  rcases diag_pair_cases_p33 i j h with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  all_goals simp [scs4M4', mkUnadornedV39, funlistV39, psort, assocdV39, r1, r2, h.1]

theorem a_diag_4M5_p33 (i j : ℕ) (h : scsDiag 4 i j) : scs4M5'.a i j = 2 * h0 := by
  rcases diag_pair_cases_p33 i j h with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  all_goals simp [scs4M5', mkUnadornedV39, funlistV39, psort, assocdV39, r1, r2, h.1]

theorem a_diag_4M6_p33 (i j : ℕ) (h : scsDiag 4 i j) : scs4M6'.a i j = cstab := by
  rcases diag_pair_cases_p33 i j h with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  all_goals simp [scs4M6', mkUnadornedV39, funlistV39, psort, assocdV39, r1, r2, h.1]

theorem a_diag_4M7_p33 (i j : ℕ) (h : scsDiag 4 i j) : scs4M7.a i j = cstab := by
  rcases diag_pair_cases_p33 i j h with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  all_goals simp [scs4M7, mkUnadornedV39, funlistV39, psort, assocdV39, r1, r2, h.1]

theorem a_diag_4M8_p33 (i j : ℕ) (h : scsDiag 4 i j) : scs4M8.a i j = cstab := by
  rcases diag_pair_cases_p33 i j h with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  all_goals simp [scs4M8, mkUnadornedV39, funlistV39, psort, assocdV39, r1, r2, h.1]

/-- The `YRTAFYH` instantiation for k = 4 systems used by every
`STAB_*_SCS` below (proved modulo `LocalAuto17.YRTAFYH_p17`). -/
theorem STAB_SCS_p33 (s : ScsV39) (hs : isScsV39 s) (hb : scsBasicV39 s)
    (hk : s.k = 4) (hab : ∀ i j, scsDiag 4 i j → s.a i j ≤ cstab)
    (i j : ℕ) (h : scsDiag 4 i j) :
    isScsV39 (scsStabDiagV39 s i j) ∧ scsBasicV39 (scsStabDiagV39 s i j) :=
  YRTAFYH_p17 s i j hs hb (by omega) (by rw [hk]; exact h) (hab i j h)

/-- The `BBs` stabilisation strut (`hexagons.hl STAB_BB`), packaged for the
ARDBZYE/AUEAHEH statements. -/
theorem BB_STAN_p33 (s : ScsV39) (hs : isScsV39 s) (v : ℕ → V3) (i j : ℕ)
    (hbb : BBsV39 s v) (hd : dist (v i) (v j) ≤ cstab) :
    BBsV39 (scsStabDiagV39 s i j) v := STAB_BB s v i j hs hd hbb

/-- The `MMs` stabilisation strut (`XWNHLMD_MM`), packaged. -/
theorem MM_STAN_p33 (s : ScsV39) (hs : isScsV39 s) (hb : scsBasicV39 s)
    {v : ℕ → V3} (i j : ℕ) (h : scsDiag s.k i j)
    (hstab : isScsV39 (scsStabDiagV39 s i j) ∧ scsBasicV39 (scsStabDiagV39 s i j))
    (hv : v ∈ MMsV39 s) (hd : dist (v i) (v j) ≤ cstab) :
    MMsV39 (scsStabDiagV39 s i j) ≠ ∅ :=
  XWNHLMD_MM_p33 s _ v hs hstab.1 hb hstab.2 rfl hv
    (BB_STAN_p33 s hs v i j (MMs_imp_BBs_p33 hv) hd) (stab_d_eq_p33 s i j ▸ le_refl _)

/-! ### General k = 4 set normalisations -/

theorem STAB_MOD4_p33 (s : ScsV39) (hs : isScsV39 s) (hk : s.k = 4) (i j : ℕ) :
    scsStabDiagV39 s (i % 4) (j % 4) = scsStabDiagV39 s i j := by
  rw [← hk]; exact STAB_MOD s i j hs

/-- HOL `SET_STAB_4I1`-family, for a general k = 4 system. -/
theorem SET_STAB_GEN4_p33 (s : ScsV39) (hs : isScsV39 s) (hk : s.k = 4) :
    {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 s i j} =
      {x | ∃ i j, scsDiag 4 (i % 4) (j % 4) ∧ x = scsStabDiagV39 s (i % 4) (j % 4)} := by
  ext x
  constructor
  · rintro ⟨i, j, hd, rfl⟩
    refine ⟨i, j, (DIAG_MOD 4 i j (by omega)).mpr hd, ?_⟩
    rw [STAB_MOD4_p33 s hs hk i j]
  · rintro ⟨i, j, hd, rfl⟩
    refine ⟨i, j, (DIAG_MOD 4 i j (by omega)).mp hd, ?_⟩
    rw [STAB_MOD4_p33 s hs hk i j]

/-- HOL `EXPAND_STAB_DIAG_4`, for a general k = 4 system. -/
theorem EXPAND_STAB_DIAG_GEN4_p33 (s : ScsV39) (hs : isScsV39 s) (hk : s.k = 4) :
    {x | ∃ i j, j % 4 = (i % 4 + 2) % 4 ∧ x = scsStabDiagV39 s (i % 4) (j % 4)} =
      {x | ∃ i, i < 4 ∧ x = scsStabDiagV39 s (i + 2) i} := by
  ext x
  constructor
  · rintro ⟨i, j, hj, rfl⟩
    refine ⟨i % 4, Nat.mod_lt _ (by omega), ?_⟩
    rw [hj, ← STAB_MOD4_p33 s hs hk (i % 4 + 2) (i % 4),
      ← STAB_MOD4_p33 s hs hk (i % 4) ((i % 4 + 2) % 4)]
    simp only [Nat.mod_mod]
    rw [STAB_SYM]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, i + 2, by omega, ?_⟩
    rw [STAB_MOD4_p33 s hs hk i (i + 2), STAB_SYM]

/-- HOL `SET_EQ_DIAG_STAB_4I3`-family, for a general k = 4 system. -/
theorem SET_EQ_DIAG_STAB_GEN4_p33 (s : ScsV39) (hs : isScsV39 s) (hb : scsBasicV39 s)
    (hk : s.k = 4) (hab : ∀ i j, scsDiag 4 i j → s.a i j ≤ cstab) :
    scsArrowV39 {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 s i j}
      {scsStabDiagV39 s 0 2, scsStabDiagV39 s 1 3} := by
  have hdiag02 : scsDiag 4 0 2 := by unfold scsDiag; decide
  have hdiag13 : scsDiag 4 1 3 := by unfold scsDiag; decide
  have his : ∀ t ∈ ({scsStabDiagV39 s 0 2, scsStabDiagV39 s 1 3} : Set ScsV39),
      isScsV39 t := by
        intro t ht
        rcases ht with heq | heq
        · subst heq; exact (STAB_SCS_p33 s hs hb hk hab 0 2 hdiag02).1
        · subst heq; exact (STAB_SCS_p33 s hs hb hk hab 1 3 hdiag13).1
  have hEq : {x | ∃ i, i < 4 ∧ x = scsStabDiagV39 s (i + 2) i} =
      ({scsStabDiagV39 s 0 2, scsStabDiagV39 s 1 3} : Set ScsV39) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · exact Or.inl (STAB_SYM s 0 2).symm
      · exact Or.inr (STAB_SYM s 1 3).symm
      · exact Or.inl (by rw [← STAB_MOD4_p33 s hs hk 4 2])
      · exact Or.inr (by rw [← STAB_MOD4_p33 s hs hk 5 3])
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, (show scsStabDiagV39 s 0 2 = scsStabDiagV39 s (0 + 2) 0 from
          STAB_SYM s 0 2)⟩
      · exact ⟨1, by omega, (show scsStabDiagV39 s 1 3 = scsStabDiagV39 s (1 + 2) 1 from
          STAB_SYM s 1 3)⟩
  have hmid : {x | ∃ i j, scsDiag 4 (i % 4) (j % 4) ∧
      x = scsStabDiagV39 s (i % 4) (j % 4)} =
      {x | ∃ i j, j % 4 = (i % 4 + 2) % 4 ∧ x = scsStabDiagV39 s (i % 4) (j % 4)} := by
    ext x
    constructor
    · rintro ⟨i, j, hd, hx⟩
      have hd' : j % 4 = (i % 4 + 2) % 4 := by
        simpa using (EXPAND_DIAG_4V_p33 (i % 4) (j % 4)).mp hd
      exact ⟨i, j, hd', hx⟩
    · rintro ⟨i, j, hd, hx⟩
      exact ⟨i, j, (EXPAND_DIAG_4V_p33 (i % 4) (j % 4)).mpr (by simpa using hd), hx⟩
  refine FZIOTEF_TRANS _ _ _ ?_ (FZIOTEF_REFL _ his)
  rw [SET_STAB_GEN4_p33 s hs hk, hmid, EXPAND_STAB_DIAG_GEN4_p33 s hs hk, hEq]
  exact FZIOTEF_REFL _ his

/-- The inverse prop-equation arrow for k = 3 systems: `{pe s i} → {s}`.
(`scs_3M1 = scs_prop_equ_v39 (scs_prop_equ_v39 scs_3M1 1) 2` etc.)
Proved modulo `LocalAuto12.PRO_EQU_ID1` / `YXIONXL3`. -/
theorem PRO_EQU_INV_p33 (s : ScsV39) (hs : isScsV39 s) (hk : s.k = 3) (i : ℕ) :
    scsArrowV39 {scsPropEquV39 s i} {s} := by
  have hpe : isScsV39 (scsPropEquV39 s i) := PROP_EQU_IS_SCS_p33 hk hs i
  have h := YXIONXL3_p33 (scsPropEquV39 s i) (3 - i % 3) hpe
  rw [← PRO_EQU_ID1_p33 hk hs i] at h
  exact h

/-- DISCHARGED 2026-09-19: verbatim `LocalAuto29.SCS_3T1_IS_SCS_p29`. -/
theorem is_scs_3T1_p33 : isScsV39 scs3T1 := SCS_3T1_IS_SCS_p29

/-- DISCHARGED 2026-09-19: verbatim `LocalAuto29.SCS_3T4_IS_SCS_p29`. -/
theorem is_scs_3T4_p33 : isScsV39 scs3T4 := SCS_3T4_IS_SCS_p29

/-- DISCHARGED 2026-09-19: verbatim `LocalAuto29.SCS_3T6_IS_SCS_p29`. -/
theorem is_scs_3T6_p33 : isScsV39 scs3T6' := SCS_3T6_IS_SCS_p29

theorem pe_3M1_arrow_p33 :
    scsArrowV39 {scsPropEquV39 scs3M1 1} {scs3M1} :=
  PRO_EQU_INV_p33 scs3M1 SCS_3M1_IS_SCS K_SCS_3M1 1

theorem pe_3T1_arrow_p33 :
    scsArrowV39 {scsPropEquV39 scs3T1 1} {scs3T1} :=
  PRO_EQU_INV_p33 scs3T1 is_scs_3T1_p33 K_SCS_3T1 1

theorem pe_3T4_arrow_p33 :
    scsArrowV39 {scsPropEquV39 scs3T4 2} {scs3T4} :=
  PRO_EQU_INV_p33 scs3T4 is_scs_3T4_p33 K_SCS_3T4 2

theorem pe_3T6_arrow_p33 :
    scsArrowV39 {scsPropEquV39 scs3T6' 2} {scs3T6'} :=
  PRO_EQU_INV_p33 scs3T6' is_scs_3T6_p33 rfl 2

/-- Arrow padding: `S ⊆ T` with `T` all-`is_scs` gives `S → T`. -/
theorem FZIOTEF_SUBSET_p33 (S T : Set ScsV39) (hsub : S ⊆ T)
    (hisT : ∀ t ∈ T, isScsV39 t) : scsArrowV39 S T := by
  refine ⟨fun t ht => hisT t ht, ?_⟩
  by_cases hx : ∃ s, s ∈ S ∧ MMsV39 s ≠ ∅
  · obtain ⟨s, hs, hne⟩ := hx
    exact Or.inr ⟨s, hsub hs, hne⟩
  · refine Or.inl fun t ht => ?_
    by_contra hne
    exact hx ⟨t, ht, hne⟩

/-- Combine two arrows landing in the same target set. -/
theorem FZIOTEF_BOTH_p33 (S1 S3 T : Set ScsV39) (h1 : scsArrowV39 S1 T)
    (h3 : scsArrowV39 S3 T) (hisT : ∀ t ∈ T, isScsV39 t) : scsArrowV39 (S1 ∪ S3) T :=
  FZIOTEF_TRANS _ _ _ (FZIOTEF_UNION _ _ _ _ h1 h3)
    (FZIOTEF_SUBSET_p33 (T ∪ T) T (fun a h => Or.elim (Set.mem_union _ _ _ |>.1 h) id id) hisT)

/-- Arrow padding of a singleton into a target set. -/
theorem SING_PAD_p33 (a : ScsV39) (T : Set ScsV39) (ha : a ∈ T)
    (hisT : ∀ t ∈ T, isScsV39 t) : scsArrowV39 {a} T :=
  FZIOTEF_SUBSET_p33 {a} T (fun t h => by rw [Set.mem_singleton_iff] at h; subst h; exact ha) hisT

/-- `pe scs_3M1 1 → T` for any `is_scs` target `T` containing `scs_3M1`. -/
theorem pe_3M1_pad_p33 {T : Set ScsV39} (ha : scs3M1 ∈ T)
    (hisT : ∀ t ∈ T, isScsV39 t) : scsArrowV39 {scsPropEquV39 scs3M1 1} T :=
  FZIOTEF_TRANS _ _ _ (pe_3M1_arrow_p33) (SING_PAD_p33 scs3M1 T ha hisT)

/-- `pe scs_3T1 1 → T` for any `is_scs` target `T` containing `scs_3T1`. -/
theorem pe_3T1_pad_p33 {T : Set ScsV39} (ha : scs3T1 ∈ T)
    (hisT : ∀ t ∈ T, isScsV39 t) : scsArrowV39 {scsPropEquV39 scs3T1 1} T :=
  FZIOTEF_TRANS _ _ _ (pe_3T1_arrow_p33) (SING_PAD_p33 scs3T1 T ha hisT)

/-- `pe scs_3T4 2 → T` for any `is_scs` target `T` containing `scs_3T4`. -/
theorem pe_3T4_pad_p33 {T : Set ScsV39} (ha : scs3T4 ∈ T)
    (hisT : ∀ t ∈ T, isScsV39 t) : scsArrowV39 {scsPropEquV39 scs3T4 2} T :=
  FZIOTEF_TRANS _ _ _ (pe_3T4_arrow_p33) (SING_PAD_p33 scs3T4 T ha hisT)

/-- `pe scs_3T6' 2 → T` for any `is_scs` target `T` containing `scs_3T6'`. -/
theorem pe_3T6_pad_p33 {T : Set ScsV39} (ha : scs3T6' ∈ T)
    (hisT : ∀ t ∈ T, isScsV39 t) : scsArrowV39 {scsPropEquV39 scs3T6' 2} T :=
  FZIOTEF_TRANS _ _ _ (pe_3T6_arrow_p33) (SING_PAD_p33 scs3T6' T ha hisT)

/-- The `{s} → {y} ∪ stab-set` arrow scaffold: a realisation either has all
diag distances `> cstab` (arrow to `y`) or stabilises some diagonal
(arrow into the stab set). -/
theorem ARROW_SPLIT_p33 (s y : ScsV39) (S : Set ScsV39) (hisy : isScsV39 y)
    (hS : ∀ t ∈ S, isScsV39 t)
    (hy : ∀ v : ℕ → V3, v ∈ MMsV39 s →
      (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) → MMsV39 y ≠ ∅)
    (hst : ∀ v : ℕ → V3, v ∈ MMsV39 s →
      (∃ i j, scsDiag 4 i j ∧ dist (v i) (v j) ≤ cstab) → ∃ t ∈ S, MMsV39 t ≠ ∅) :
    scsArrowV39 {s} ({y} ∪ S) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases Set.mem_union _ _ _ |>.1 ht with h | h
    · rw [Set.mem_singleton_iff] at h; subst h; exact hisy
    · exact hS t h
  · by_cases hx : (MMsV39 s).Nonempty
    · obtain ⟨v, hv⟩ := hx
      by_cases hd : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)
      · exact Or.inr ⟨y, Set.mem_union_left _ (Set.mem_singleton y), hy v hv hd⟩
      · push_neg at hd
        obtain ⟨i, j, hdiag, hle⟩ := hd
        obtain ⟨t, htS, htne⟩ := hst v hv ⟨i, j, hdiag, hle⟩
        exact Or.inr ⟨t, Set.mem_union_right _ htS, htne⟩
    · refine Or.inl fun t ht => ?_
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact Set.not_nonempty_iff_eq_empty.mp hx

/-! ## Section R: ARDBZYE (ARDBZYE.hl, 81 theorems, source order) -/

private theorem w3sg_ofLp_sub (a b : V3) : (a - b).ofLp = a.ofLp - b.ofLp := rfl

private theorem w3sg_ofLp_smul (t : ℝ) (a : V3) : (t • a).ofLp = t • a.ofLp := rfl

private theorem w3sg_dot_self (a : V3) :
    a.ofLp ⬝ᵥ a.ofLp = ‖a‖ * ‖a‖ := by
  have hd : a.ofLp ⬝ᵥ a.ofLp = ∑ i : Fin 3, a.ofLp i * a.ofLp i := rfl
  have hnp : 0 ≤ ∑ i : Fin 3, ‖a.ofLp i‖ ^ 2 := by positivity
  rw [hd, ← pow_two ‖a‖, EuclideanSpace.norm_eq, Real.sq_sqrt hnp]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Real.norm_eq_abs, sq_abs]; ring

private theorem w3sg_arcV_val (a b : V3) :
    arcV 0 a b = Real.arccos (a.ofLp ⬝ᵥ b.ofLp / (‖a‖ * ‖b‖)) := by
  have e1 : arcV 0 a b
      = Real.arccos ((a - 0).ofLp ⬝ᵥ (b - 0).ofLp / (dist a 0 * dist b 0)) := rfl
  rw [e1]
  simp only [sub_zero, dist_eq_norm, sub_zero]

private theorem w3sg_arcV_sym (a b : V3) : arcV 0 a b = arcV 0 b a := by
  rw [w3sg_arcV_val a b, w3sg_arcV_val b a]
  refine congrArg Real.arccos ?_
  rw [dotProduct_comm, mul_comm]

private theorem w3sg_arcV_smul_neg (w p : V3) (t : ℝ) (ht : t < 0) :
    arcV 0 (t • w) p = Real.pi - arcV 0 w p := by
  rw [w3sg_arcV_val, w3sg_arcV_val, w3sg_ofLp_smul]
  have h1 : t • w.ofLp ⬝ᵥ p.ofLp / (‖t • w‖ * ‖p‖)
      = -(w.ofLp ⬝ᵥ p.ofLp / (‖w‖ * ‖p‖)) := by
    rw [smul_dotProduct, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_neg ht]
    have htne : t ≠ 0 := ne_of_lt ht
    field_simp
  rw [h1, Real.arccos_neg]

private theorem w3sg_arc_sum_eq_pi {w u p : V3} (t : ℝ) (ht : t < 0) (hu : u = t • w) :
    arcV 0 u p + arcV 0 p w = Real.pi := by
  rw [hu, w3sg_arcV_smul_neg w p t ht, w3sg_arcV_sym p w]
  ring

private theorem w3sg_cos_law (u v : V3) :
    u.ofLp ⬝ᵥ v.ofLp = (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖ - ‖u - v‖ * ‖u - v‖) / 2 := by
  have h1 : (u - v).ofLp ⬝ᵥ (u - v).ofLp = ‖u - v‖ * ‖u - v‖ := w3sg_dot_self _
  rw [w3sg_ofLp_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub] at h1
  rw [dotProduct_comm v.ofLp u.ofLp] at h1
  linarith [h1, w3sg_dot_self u, w3sg_dot_self v]

private theorem w3sg_arc_len_bound {u v : V3} (c : ℝ) (hu : 2 ≤ ‖u‖) (hv : 2 ≤ ‖v‖)
    (hdc : dist u v ≤ c) (hc2 : 2 ≤ c) (hcl : c < 10 / 3) :
    arcV 0 u v ≤ arcLength 2 2 c := by
  have hrp : (0:ℝ) < ‖u‖ * ‖v‖ := by nlinarith
  have hrr : (4:ℝ) ≤ ‖u‖ * ‖v‖ := by nlinarith
  have hd0 : (0:ℝ) ≤ dist u v := dist_nonneg
  have hcd0 : dist u v * dist u v ≤ c * c := by nlinarith [hd0, hc2]
  have hkey2 : (8 - c * c) * (‖u‖ * ‖v‖)
      ≤ (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖ - dist u v * dist u v) * 4 := by
    have ht1 : (0:ℝ) ≤ (‖u‖ - ‖v‖) * (‖u‖ - ‖v‖) := mul_self_nonneg (‖u‖ - ‖v‖)
    have hcc2 : (0:ℝ) ≤ 2 * (c * c) := by nlinarith
    have ht2 : (2:ℝ) * (c * c) * 4 ≤ 2 * (c * c) * (‖u‖ * ‖v‖) := by nlinarith [hrr, hcc2]
    have ht3 : (0:ℝ) ≤ (c * c - dist u v * dist u v) * 8 := by nlinarith [hcd0]
    have hex : (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖ - dist u v * dist u v) * 8
        = (‖u‖ - ‖v‖) * (‖u‖ - ‖v‖) * 8 + (8 - c * c) * (2 * (‖u‖ * ‖v‖))
          + 2 * (c * c) * (‖u‖ * ‖v‖ - 4) + (c * c - dist u v * dist u v) * 8 := by
      ring
    linarith
  have hX : arcV 0 u v ≤ Real.arccos ((8 - c * c) / 8) := by
    rw [w3sg_arcV_val, w3sg_cos_law]
    refine Real.arccos_le_arccos ?_
    rw [show ‖u - v‖ = dist u v from (dist_eq_norm u v).symm,
      div_le_div_iff₀ (by norm_num : (0:ℝ) < 8) hrp,
      show ((‖u‖ * ‖u‖ + ‖v‖ * ‖v‖ - dist u v * dist u v) / 2) * 8
          = (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖ - dist u v * dist u v) * 4 by ring]
    linarith
  have hc9 : c < 10 / 3 := hcl
  have h3 : (10:ℝ) / 3 - c > 0 := by linarith
  have h5 : (c + (10:ℝ) / 3) * ((10:ℝ) / 3 - c) > 0 := mul_pos (by linarith) h3
  have h6 : (c + (10:ℝ) / 3) * ((10:ℝ) / 3 - c)
      = ((10:ℝ) / 3) * ((10:ℝ) / 3) - c * c := by ring
  have hcc : c * c < ((10:ℝ) / 3) * ((10:ℝ) / 3) := by linarith
  have hlo4 : (c * c - 8:ℝ) ≤ 4 := by linarith
  have hcc4 : (4:ℝ) ≤ c * c := by nlinarith
  have hhi4 : -(4:ℝ) ≤ (c * c - 8:ℝ) := by linarith
  have hsq16 : (c * c - 8:ℝ) ^ 2 ≤ 16 := by
    have h1' : (0:ℝ) ≤ 4 - (c * c - 8) := by linarith
    have h2' : (0:ℝ) ≤ 4 + (c * c - 8) := by linarith
    have h3' : (0:ℝ) ≤ (4 - (c * c - 8)) * (4 + (c * c - 8)) := mul_nonneg h1' h2'
    have h4' : (4 - (c * c - 8)) * (4 + (c * c - 8)) = 16 - (c * c - 8) ^ 2 := by ring
    linarith
  have hups : upsX (2 * 2) (2 * 2) (c * c) = 64 - (c * c - 8) ^ 2 := by
    simp only [upsX]; ring
  have hupsp : 0 < upsX (2 * 2) (2 * 2) (c * c) := by rw [hups]; linarith
  have hSne : upsX (2 * 2) (2 * 2) (c * c) ≠ 0 := ne_of_gt hupsp
  have hab : |(c * c - 8:ℝ)| < Real.sqrt (upsX (2 * 2) (2 * 2) (c * c)) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [hups, sq_abs]
    linarith
  have hSL : arcLength 2 2 c
      = Real.pi / 2 + Real.arctan ((c * c - 8) / Real.sqrt (upsX (2 * 2) (2 * 2) (c * c))) := by
    unfold arcLength atn2
    have h2x : (c * c - 2 * 2 - 2 * 2 : ℝ) = c * c - 8 := by ring
    rw [h2x, if_pos hab]
  have hang0 : 0 ≤ Real.pi / 2
      + Real.arctan ((c * c - 8) / Real.sqrt (upsX (2 * 2) (2 * 2) (c * c))) := by
    have h1 := Real.arctan_lt_pi_div_two
      (-((c * c - 8) / Real.sqrt (upsX (2 * 2) (2 * 2) (c * c))))
    rw [Real.arctan_neg] at h1
    linarith
  have hangpi : Real.pi / 2
      + Real.arctan ((c * c - 8) / Real.sqrt (upsX (2 * 2) (2 * 2) (c * c))) ≤ Real.pi := by
    have h1 := Real.arctan_lt_pi_div_two
      ((c * c - 8) / Real.sqrt (upsX (2 * 2) (2 * 2) (c * c)))
    linarith
  have hS2 : Real.sqrt (upsX (2 * 2) (2 * 2) (c * c)) ^ 2
      = upsX (2 * 2) (2 * 2) (c * c) := Real.sq_sqrt (le_of_lt hupsp)
  have hS : 0 < Real.sqrt (upsX (2 * 2) (2 * 2) (c * c)) :=
    Real.sqrt_pos.mpr hupsp
  have hcosang : Real.cos (Real.pi / 2
      + Real.arctan ((c * c - 8) / Real.sqrt (upsX (2 * 2) (2 * 2) (c * c))))
      = (8 - c * c) / 8 := by
    set S : ℝ := Real.sqrt (upsX (2 * 2) (2 * 2) (c * c)) with hSdef
    have hSne' : S ≠ 0 := ne_of_gt hS
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_sub, one_mul,
      Real.sin_arctan]
    have hmul : ((1:ℝ) + ((c * c - 8) / S) ^ 2) * S ^ 2 = 64 := by
      rw [add_mul, one_mul, div_pow, hS2, div_mul_cancel₀ ((c * c - 8) ^ 2) hSne, hups]
      ring
    have hform : (1:ℝ) + ((c * c - 8) / S) ^ 2 = 64 / S ^ 2 :=
      eq_div_of_mul_eq (show S ^ 2 ≠ 0 by rw [hS2]; exact hSne) hmul
    have hsqrt : Real.sqrt ((1:ℝ) + ((c * c - 8) / S) ^ 2) = 8 / S := by
      rw [hform, Real.sqrt_div (by norm_num : (0:ℝ) ≤ (64:ℝ)),
        show Real.sqrt (64:ℝ) = 8 from by norm_num,
        Real.sqrt_sq (show (0:ℝ) ≤ S by linarith)]
    rw [hsqrt]
    field_simp
    ring
  rw [hSL, ← Real.arccos_cos hang0 hangpi, hcosang]
  exact hX

/-! ### affine extraction helpers -/

private theorem w3sg_affGe_pair {a b z : V3} (ha0 : a ≠ 0) (hab : a ≠ b) (hb0 : b ≠ 0)
    (h : z ∈ affGe ({0} : Set V3) ({a, b} : Set V3)) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ z = α • a + β • b := by
  simp only [affGe, Set.mem_setOf_eq] at h
  obtain ⟨f, hfin, hsumv, hpos, hone⟩ := h
  rw [Kepler.Geom.sum_insert_pair_v hfin ha0.symm hb0.symm hab] at hsumv
  refine ⟨f a, f b, hpos a (by simp), hpos b (by simp), ?_⟩
  rw [hsumv, smul_zero, zero_add]

private theorem w3sg_affLt_single {u z : V3} (hu0 : u ≠ 0)
    (h : z ∈ affLt ({0} : Set V3) ({u} : Set V3)) :
    ∃ γ : ℝ, γ < 0 ∧ z = γ • u := by
  simp only [affLt, Set.mem_setOf_eq] at h
  obtain ⟨g, gfin, gsumv, gneg, gone⟩ := h
  rw [Kepler.Geom.sum_insert_single_v gfin hu0.symm] at gsumv
  exact ⟨g u, gneg u (by simp), by rw [gsumv, smul_zero, zero_add]⟩

private theorem w3sg_v_period4 {v : ℕ → V3} (hper : Periodic v 4) {a b : ℕ}
    (h : a % 4 = b % 4) : v a = v b := by
  have key : ∀ m x : ℕ, v (x + 4 * m) = v x := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        intro x
        rw [show x + 4 * (k + 1) = x + 4 * k + 4 from by ring, hper, ih x]
  rcases Nat.lt_or_ge a b with hlt | hge
  · obtain ⟨m, hm⟩ : ∃ m, b = a + 4 * m := ⟨(b - a) / 4, by omega⟩
    rw [hm]
    exact (key m a).symm
  · obtain ⟨m, hm⟩ : ∃ m, a = b + 4 * m := ⟨(a - b) / 4, by omega⟩
    rw [hm, key]

private theorem w3sg_smul_of_eq {x u : V3} {p q : ℝ} (hp : 0 < p) (hq : q < 0)
    (h : p • x = q • u) : ∃ t : ℝ, t < 0 ∧ u = t • x := by
  have hq0 : q ≠ 0 := ne_of_lt hq
  refine ⟨p / q, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_neg_of_pos_of_neg hp (inv_lt_zero.mpr hq)
  · have h2 := congrArg (fun w => q⁻¹ • w) h
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hq0, one_smul, ← div_eq_inv_mul] at h2
    exact h2.symm

private theorem w3sg_edge_dist_contra {x u : V3} {t : ℝ} (ht : t < 0) (hu : u = t • x)
    (hxn : 2 ≤ ‖x‖) (hun : 2 ≤ ‖u‖) (hle : dist u x ≤ cstab) (hcst4 : cstab < 4) : False := by
  have hx : t • x - x = (t - 1) • x := by module
  have hd : dist u x = -(t - 1) * ‖x‖ := by
    rw [hu, dist_eq_norm, hx, norm_smul, Real.norm_eq_abs,
      abs_of_neg (by linarith : t - 1 < 0)]
  have huN : ‖u‖ = -t * ‖x‖ := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_of_neg ht]
  have h4 : (4:ℝ) ≤ dist u x := by linarith
  linarith


private theorem w3sg_path_kill {s : ScsV39} {v : ℕ → V3}
    (hBB : BBsV39 s v) (hb : ∀ i, s.b i (i + 1) ≤ cstab) (hper : Periodic v 4)
    {j m : ℕ} (hpar : ∃ t : ℝ, t < 0 ∧ v (j + 2) = t • v j)
    (hsm : ‖v (j + m) - v (j + m + 1)‖ ≤ 2 * h0)
    (hm0 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) : False := by
  have hn : ∀ k, 2 ≤ ‖v k‖ := fun k => NORM_LE_2_IN_BBS_p28 s v k hBB
  have hc : ∀ k, ‖v k - v (k + 1)‖ ≤ cstab := fun k => NORM_V_IN_BB_LE_CSTAB_p26 s v hb hBB k
  have h02 : (2:ℝ) ≤ 2 * h0 := by norm_num [h0]
  have h03 : 2 * h0 < (10:ℝ) / 3 := by norm_num [h0]
  have hcs3 : cstab < (10:ℝ) / 3 := by norm_num [cstab]
  obtain ⟨t, ht, htpar⟩ := hpar
  rcases hm0 with rfl | rfl | rfl | rfl
  · rw [Nat.add_zero] at hsm
    have hpi : arcV 0 (v (j + 2)) (v (j + 1)) + arcV 0 (v (j + 1)) (v j) = Real.pi :=
      w3sg_arc_sum_eq_pi t ht htpar
    have hb1 : arcV 0 (v (j + 1)) (v j) ≤ arcLength 2 2 (2 * h0) :=
      w3sg_arc_len_bound _ (hn (j + 1)) (hn j)
        (by rw [dist_eq_norm, norm_sub_rev]; exact hsm) h02 h03
    have hb2 : arcV 0 (v (j + 2)) (v (j + 1)) ≤ arcLength 2 2 cstab :=
      w3sg_arc_len_bound _ (hn (j + 2)) (hn (j + 1))
        (by rw [dist_eq_norm, norm_sub_rev]; exact hc (j + 1)) (by norm_num [cstab]) hcs3
    linarith [hpi, hb1, hb2, arclength_2h0_cstab_p26]
  · rw [show (j:ℕ) + 1 + 1 = j + 2 from rfl] at hsm
    have hpi : arcV 0 (v (j + 2)) (v (j + 1)) + arcV 0 (v (j + 1)) (v j) = Real.pi :=
      w3sg_arc_sum_eq_pi t ht htpar
    have hb1 : arcV 0 (v (j + 1)) (v j) ≤ arcLength 2 2 cstab :=
      w3sg_arc_len_bound _ (hn (j + 1)) (hn j)
        (by rw [dist_eq_norm, norm_sub_rev]; exact hc j) (by norm_num [cstab]) hcs3
    have hb2 : arcV 0 (v (j + 2)) (v (j + 1)) ≤ arcLength 2 2 (2 * h0) :=
      w3sg_arc_len_bound _ (hn (j + 2)) (hn (j + 1))
        (by rw [dist_eq_norm, norm_sub_rev]; exact hsm) h02 h03
    linarith [hpi, hb1, hb2, arclength_2h0_cstab_p26]
  · have hpi : arcV 0 (v (j + 2)) (v (j + 3)) + arcV 0 (v (j + 3)) (v j) = Real.pi :=
      w3sg_arc_sum_eq_pi t ht htpar
    rw [show (j:ℕ) + 2 + 1 = j + 3 from rfl] at hsm
    have hb1 : arcV 0 (v (j + 2)) (v (j + 3)) ≤ arcLength 2 2 (2 * h0) :=
      w3sg_arc_len_bound _ (hn (j + 2)) (hn (j + 3))
        (by rw [dist_eq_norm]; exact hsm) h02 h03
    have hb2 : arcV 0 (v (j + 3)) (v j) ≤ arcLength 2 2 cstab :=
      w3sg_arc_len_bound _ (hn (j + 3)) (hn j)
        (by rw [dist_eq_norm, ← hper j]; exact hc (j + 3)) (by norm_num [cstab]) hcs3
    linarith [hpi, hb1, hb2, arclength_2h0_cstab_p26]
  · have hpi : arcV 0 (v (j + 2)) (v (j + 3)) + arcV 0 (v (j + 3)) (v j) = Real.pi :=
      w3sg_arc_sum_eq_pi t ht htpar
    rw [show (j:ℕ) + 3 + 1 = j + 4 from rfl] at hsm
    have hb1 : arcV 0 (v (j + 3)) (v j) ≤ arcLength 2 2 (2 * h0) :=
      w3sg_arc_len_bound _ (hn (j + 3)) (hn j)
        (by rw [dist_eq_norm, ← hper j]; exact hsm) h02 h03
    have hb2 : arcV 0 (v (j + 2)) (v (j + 3)) ≤ arcLength 2 2 cstab :=
      w3sg_arc_len_bound _ (hn (j + 2)) (hn (j + 3))
        (by rw [dist_eq_norm]; exact hc (j + 2)) (by norm_num [cstab]) hcs3
    linarith [hpi, hb1, hb2, arclength_2h0_cstab_p26]

private theorem w3sg_antiparallel_kill {s : ScsV39} {v : ℕ → V3} {x u : V3}
    (hBB : BBsV39 s v) (hs : isScsV39 s) (hb : ∀ i, s.b i (i + 1) ≤ cstab) (hk : s.k = 4)
    (hper : Periodic v 4)
    (hpar : ∃ t : ℝ, t < 0 ∧ u = t • x)
    (hxe : ∃ j : ℕ, x = v j ∧ u = v (j + 2)) : False := by
  obtain ⟨j, hxj, huj⟩ := hxe
  obtain ⟨t, ht, hut⟩ := hpar
  rw [hxj, huj] at hut
  obtain ⟨e, hesm⟩ := DIST_LE2_BB_CASSE_4_p26 s v hk hBB hs
  obtain ⟨m, hmeq, hm4⟩ : ∃ m, e % 4 = (j + m) % 4 ∧ m < 4 :=
    ⟨(e % 4 + 4 - j % 4) % 4, by omega, by omega⟩
  have heT : v e = v (j + m) := w3sg_v_period4 hper hmeq
  have he1T : v (e + 1) = v (j + m + 1) := w3sg_v_period4 hper (by omega)
  have hsm : ‖v (j + m) - v (j + m + 1)‖ ≤ 2 * h0 := by
    rw [← heT, ← he1T]; exact hesm
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
  · exact w3sg_path_kill hBB hb hper ⟨t, ht, hut⟩ hsm (Or.inl rfl)
  · exact w3sg_path_kill hBB hb hper ⟨t, ht, hut⟩ hsm (Or.inr (Or.inl rfl))
  · exact w3sg_path_kill hBB hb hper ⟨t, ht, hut⟩ hsm (Or.inr (Or.inr (Or.inl rfl)))
  · exact w3sg_path_kill hBB hb hper ⟨t, ht, hut⟩ hsm (Or.inr (Or.inr (Or.inr rfl)))

private theorem w3sg_antiparallel_branch (x u : V3) {s : ScsV39} {v : ℕ → V3}
    (hBB : BBsV39 s v) (hs : isScsV39 s) (hb : ∀ i, s.b i (i + 1) ≤ cstab) (hk : s.k = 4)
    (hper : Periodic v 4) (h2n : ∀ k, 2 ≤ ‖v k‖) (hcst4 : cstab < 4)
    (hpar : ∃ t : ℝ, t < 0 ∧ u = t • x) (j m : ℕ) (hm4 : m < 4)
    (hxj : x = v j) (huEq : u = v (j + m)) : False := by
  rw [hxj, huEq] at hpar
  obtain ⟨t, ht, hut⟩ := hpar
  have hc : ∀ k, ‖v k - v (k + 1)‖ ≤ cstab := fun k => NORM_V_IN_BB_LE_CSTAB_p26 s v hb hBB k
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
  · rw [Nat.add_zero] at hut
    exact w3sg_edge_dist_contra ht hut (h2n j) (h2n j)
      (by rw [dist_self]; norm_num [cstab]) hcst4
  · exact w3sg_edge_dist_contra ht hut (h2n j) (h2n (j + 1))
      (by rw [dist_eq_norm, norm_sub_rev]; exact hc j) hcst4
  · exact w3sg_antiparallel_kill hBB hs hb hk hper ⟨t, ht, hut⟩ ⟨j, rfl, rfl⟩
  · refine w3sg_edge_dist_contra ht hut (h2n j) (h2n (j + 3)) ?_ hcst4
    rw [dist_eq_norm, ← hper j]
    exact hc (j + 3)

private theorem w3sg_edge_case {s : ScsV39} {v : ℕ → V3} {a b u z : V3}
    (hBB : BBsV39 s v) (hs : isScsV39 s) (hb : ∀ i, s.b i (i + 1) ≤ cstab) (hk : s.k = 4)
    (hper : Periodic v 4)
    (hnc : ¬ Circular (Set.range v) (Set.range fun i : ℕ => {v i, v (i + 1)}))
    (huV : u ∈ Set.range v)
    (hge : z ∈ affGe ({0} : Set V3) ({a, b} : Set V3))
    (hlt : z ∈ affLt ({0} : Set V3) ({u} : Set V3))
    {i₀ : ℕ} (hi04 : i₀ < 4) (hA : a = v i₀) (hB : b = v (i₀ + 1)) : False := by
  subst hA; subst hB
  have h2d : ∀ k, 2 ≤ ‖v k - v (k + 1)‖ := fun k => DIST_EDGE_IN_BB_LE_2_p26 s v hBB hs k
  have hcd : ∀ k, ‖v k - v (k + 1)‖ ≤ cstab := fun k => NORM_V_IN_BB_LE_CSTAB_p26 s v hb hBB k
  have h2n : ∀ k, 2 ≤ ‖v k‖ := fun k => NORM_LE_2_IN_BBS_p28 s v k hBB
  have hcst4 : cstab < (4:ℝ) := by norm_num [cstab]
  have hne0a : v i₀ ≠ 0 := by
    intro hc; have hb2n := h2n i₀; rw [hc] at hb2n; norm_num at hb2n
  have hne0b : v (i₀ + 1) ≠ 0 := by
    intro hc; have hb2n := h2n (i₀ + 1); rw [hc] at hb2n; norm_num at hb2n
  have habne : v i₀ ≠ v (i₀ + 1) := by
    intro hc; have hb2d := h2d i₀; rw [hc, sub_self, norm_zero] at hb2d; linarith
  have huV' : u ∈ Set.range v := huV
  obtain ⟨l, hl⟩ := huV
  have hu0 : u ≠ 0 := by
    intro hc; have hb2n := h2n l; rw [hl, hc] at hb2n; norm_num at hb2n
  obtain ⟨γ, hγneg, hγz⟩ := w3sg_affLt_single hu0 hlt
  obtain ⟨α, β, hα, hβ, hzab⟩ := w3sg_affGe_pair hne0a habne hne0b hge
  obtain ⟨d, hd4, hdEq⟩ : ∃ d, d < 4 ∧ l % 4 = (i₀ + d) % 4 :=
    ⟨(l % 4 + 4 - i₀ % 4) % 4, by omega, by omega⟩
  have huEq : u = v (i₀ + d) := by
    rw [← hl]
    exact w3sg_v_period4 hper hdEq
  by_cases hαp : (0:ℝ) < α
  · by_cases hβp : (0:ℝ) < β
    · exfalso
      have hy : z = (1 - α - β) • (0:V3) + α • v i₀ + β • v (i₀ + 1) := by
        rw [hzab, smul_zero, zero_add]
      have hzgt : Affsign (fun x : ℝ => 0 < x) ({0} : Set V3) ({v i₀, v (i₀ + 1)} : Set V3) z :=
        Kepler.Geom.Affsign.of_triple α β hαp hβp hy hne0a.symm hne0b.symm habne
      have hgt : z ∈ affGt ({0} : Set V3) ({v i₀, v (i₀ + 1)} : Set V3) := by
        simp only [affGt, Set.mem_setOf_eq]; exact hzgt
      refine hnc ⟨v i₀, v (i₀ + 1), u, ⟨i₀, rfl⟩, huV', ?_⟩
      exact Set.nonempty_iff_ne_empty.mp ⟨z, Set.mem_inter hgt hlt⟩
    · have hβ0 : β = 0 := le_antisymm (by linarith) hβ
      rw [hβ0, zero_smul, add_zero] at hzab
      exact w3sg_antiparallel_branch (v i₀) u hBB hs hb hk hper h2n hcst4
        (w3sg_smul_of_eq hαp hγneg (hzab.symm.trans hγz)) i₀ d hd4 rfl huEq
  · have hα0 : α = 0 := le_antisymm (by linarith) hα
    by_cases hβp : (0:ℝ) < β
    · rw [hα0, zero_smul, zero_add] at hzab
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
      · exact w3sg_antiparallel_branch (v (i₀ + 1)) u hBB hs hb hk hper h2n hcst4
          (w3sg_smul_of_eq hβp hγneg (hzab.symm.trans hγz)) (i₀ + 1) 3 (by omega) rfl
          (by rw [huEq, Nat.add_zero, show (i₀:ℕ) + 1 + 3 = i₀ + 4 from rfl, ← hper i₀])
      · exact w3sg_antiparallel_branch (v (i₀ + 1)) u hBB hs hb hk hper h2n hcst4
          (w3sg_smul_of_eq hβp hγneg (hzab.symm.trans hγz)) (i₀ + 1) 0 (by omega) rfl
          (by rw [huEq, Nat.add_zero])
      · exact w3sg_antiparallel_branch (v (i₀ + 1)) u hBB hs hb hk hper h2n hcst4
          (w3sg_smul_of_eq hβp hγneg (hzab.symm.trans hγz)) (i₀ + 1) 1 (by omega) rfl
          (by rw [huEq, show (i₀:ℕ) + 2 = i₀ + 1 + 1 from rfl])
      · exact w3sg_antiparallel_branch (v (i₀ + 1)) u hBB hs hb hk hper h2n hcst4
          (w3sg_smul_of_eq hβp hγneg (hzab.symm.trans hγz)) (i₀ + 1) 2 (by omega) rfl
          (by rw [huEq, show (i₀:ℕ) + 3 = i₀ + 1 + 2 from rfl])
    · have hβ0 : β = 0 := le_antisymm (by linarith) hβ
      rw [hα0, hβ0, zero_smul, zero_smul, zero_add] at hzab
      rw [hzab] at hγz
      rcases smul_eq_zero.mp hγz.symm with hc | hc
      · exact absurd hc (ne_of_lt hγneg)
      · exact hu0 hc

/-- HOL `GSXRFWM1` (ARDBZYE.hl:98).  NEEDS: the k = 4 genericity of an
`MMs` realisation (the `RRCWNSJ`-style case bank over the b-table). -/
theorem GSXRFWM1_p33 (s : ScsV39) (v : ℕ → V3) (hs : isScsV39 s) (hk : s.k = 4)
    (hv : v ∈ MMsV39 s) (hb : ∀ i, s.b i (i + 1) ≤ cstab) : scsGeneric v := by
  have hBB : BBsV39 s v := MMS_IMP_BBS_p28 s v hv
  have hta : taustarV39 s v < 0 := (MMS_IMP_BBPRIME_p28 s v hv).2.2
  have hper : Periodic v 4 := by
    have hbper := hBB.2.1
    rw [hk] at hbper
    exact hbper
  have h2n : ∀ l, 2 ≤ ‖v l‖ := fun l => NORM_LE_2_IN_BBS_p28 s v l hBB
  have h2d : ∀ k, 2 ≤ ‖v k - v (k + 1)‖ := fun k => DIST_EDGE_IN_BB_LE_2_p26 s v hBB hs k
  have hnc : ¬ Circular (Set.range v) (Set.range fun i : ℕ => {v i, v (i + 1)}) := by
    rw [← Set.image_univ (f := fun i : ℕ => {v i, v (i + 1)})]
    exact JKQEWGV2_p23 s v hs (by rw [hk]; omega) hBB hta
  simp only [scsGeneric, Generic]
  intro a b u he huV
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  have hge : z ∈ affGe ({0} : Set V3) ({a, b} : Set V3) := hz.1
  have hlt : z ∈ affLt ({0} : Set V3) ({u} : Set V3) := hz.2
  obtain ⟨i, hi⟩ := he
  have hii : {v i, v (i + 1)} = {a, b} := hi
  have ha' : a = v i ∨ a = v (i + 1) := by
    have hmem : a ∈ ({v i, v (i + 1)} : Set V3) := by
      rw [hii]; exact Set.mem_insert a {b}
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact hmem
  have hb' : b = v i ∨ b = v (i + 1) := by
    have hmem : b ∈ ({v i, v (i + 1)} : Set V3) := by rw [hii]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact hmem
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exfalso
    have hii1 : {v i, v (i + 1)} = {v i, v i} := hi
    have hv' : v (i + 1) = v i := by
      have hm : v (i + 1) ∈ ({v i, v (i + 1)} : Set V3) :=
        Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
      rw [hii1] at hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with hm | hm <;> exact hm
    have hb2d := h2d i; rw [hv', sub_self, norm_zero] at hb2d; linarith
  · exact w3sg_edge_case hBB hs hb hk hper hnc huV hge hlt
      (by omega : (i % 4:ℕ) < 4)
      (w3sg_v_period4 hper (by omega)) (w3sg_v_period4 hper (by omega))
  · exact w3sg_edge_case hBB hs hb hk hper hnc huV
      (by rw [Set.pair_comm]; exact hge) hlt
      (by omega : (i % 4:ℕ) < 4)
      (w3sg_v_period4 hper (by omega)) (w3sg_v_period4 hper (by omega))
  · exfalso
    have hii4 : {v (i + 1), v (i + 1)} = {v i, v (i + 1)} := hi.symm
    have hv' : v i = v (i + 1) := by
      have hm : v i ∈ ({v i, v (i + 1)} : Set V3) := Set.mem_insert _ _
      rw [← hii4] at hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with hm | hm <;> exact hm
    have hb2d := h2d i; rw [← hv', sub_self, norm_zero] at hb2d; linarith
  -- DISCHARGES: NEEDS ARDBZYE.hl GSXRFWM1 (b-edge ≤ cstab ⇒ generic).

/-- HOL `SCS_B_LE_CSTAB` (ARDBZYE.hl:356): the `is_scs_v39` b-edge bound. -/
theorem SCS_B_LE_CSTAB_p33 (s : ScsV39) (hs : isScsV39 s) (hk : s.k = 4) (i : ℕ) :
    s.b i (i + 1) ≤ cstab := by
  have h18 := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact h18 i (by omega)

/-- HOL `GSXRFWM` (ARDBZYE.hl:366). Proved modulo `GSXRFWM1_p33`. -/
theorem GSXRFWM_p33 (s : ScsV39) (v : ℕ → V3) (hs : isScsV39 s) (hk : s.k = 4)
    (hv : v ∈ MMsV39 s) : scsGeneric v :=
  GSXRFWM1_p33 s v hs hk hv fun i => SCS_B_LE_CSTAB_p33 s hs hk i

/-- HOL `PSORT_5_EXPLICIT` (ARDBZYE.hl:376); the full 57-clause table. -/
theorem PSORT_5_EXPLICIT_p33 :
    psort 5 (0, 0) = (0, 0) ∧ psort 5 (1, 1) = (1, 1) ∧ psort 5 (2, 2) = (2, 2) ∧
    psort 5 (3, 3) = (3, 3) ∧ psort 5 (4, 4) = (4, 4) ∧ psort 5 (0, 1) = (0, 1) ∧
    psort 5 (0, 2) = (0, 2) ∧ psort 5 (0, 3) = (0, 3) ∧ psort 5 (0, 4) = (0, 4) ∧
    psort 5 (1, 0) = (0, 1) ∧ psort 5 (1, 2) = (1, 2) ∧ psort 5 (1, 3) = (1, 3) ∧
    psort 5 (1, 4) = (1, 4) ∧ psort 5 (2, 0) = (0, 2) ∧ psort 5 (2, 1) = (1, 2) ∧
    psort 5 (2, 3) = (2, 3) ∧ psort 5 (2, 4) = (2, 4) ∧ psort 5 (3, 0) = (0, 3) ∧
    psort 5 (3, 1) = (1, 3) ∧ psort 5 (3, 2) = (2, 3) ∧ psort 5 (3, 4) = (3, 4) ∧
    psort 5 (4, 0) = (0, 4) ∧ psort 5 (4, 1) = (1, 4) ∧ psort 5 (4, 2) = (2, 4) ∧
    psort 5 (4, 3) = (3, 4) ∧ psort 5 (4, 5) = (0, 4) ∧ psort 5 (3, 5) = (0, 3) ∧
    psort 5 (2, 5) = (0, 2) ∧ psort 5 (1, 5) = (0, 1) ∧ psort 5 (5, 1) = (0, 1) ∧
    psort 5 (5, 2) = (0, 2) ∧ psort 5 (5, 3) = (0, 3) ∧ psort 5 (5, 4) = (0, 4) ∧
    psort 5 (5, 5) = (0, 0) ∧ psort 5 (5, 6) = (0, 1) ∧ psort 5 (5, 7) = (0, 2) ∧
    psort 5 (4, 6) = (1, 4) ∧ psort 5 (6, 4) = (1, 4) ∧ psort 5 (6, 5) = (0, 1) ∧
    psort 5 (6, 7) = (1, 2) ∧ psort 5 (7, 5) = (0, 2) ∧ psort 5 (7, 6) = (1, 2) ∧
    psort 5 (7, 7) = (2, 2) ∧ psort 5 (6, 6) = (1, 1) ∧ psort 4 (3, 4) = (0, 3) ∧
    psort 3 (2, 0) = (0, 2) ∧ psort 3 (2, 1) = (1, 2) ∧ psort 3 (1, 0) = (0, 1) ∧
    psort 4 (0, 0) = (0, 0) ∧ psort 4 (1, 1) = (1, 1) ∧ psort 4 (2, 2) = (2, 2) ∧
    psort 4 (3, 3) = (3, 3) ∧ psort 4 (4, 3) = (0, 3) ∧ psort 4 (4, 4) = (0, 0) ∧
    psort 4 (0, 2) = (0, 2) ∧ psort 4 (4, 5) = (0, 1) ∧ psort 4 (5, 4) = (0, 1) ∧
    psort 4 (5, 5) = (1, 1) := by
  repeat' first
    | constructor
    | decide

/-- HOL `SCS_4I2_IS_SCS` (ARDBZYE.hl:454).  DISCHARGED 2026-09-19: verbatim
`LocalAuto22.is_scs_4I2_p22` (proved there; cs_adj card kit). -/
theorem SCS_4I2_IS_SCS_p33 : isScsV39 scs4I2 := is_scs_4I2_p22

/-- HOL `SCS_4I1_IS_SCS` (ARDBZYE.hl:547).  DISCHARGED 2026-09-19: verbatim
`LocalAuto22.is_scs_4I1_p22` (proved there; cs_adj card kit). -/
theorem SCS_4I1_IS_SCS_p33 : isScsV39 scs4I1 := is_scs_4I1_p22

/-- HOL `SCS_4T1_IS_SCS` (ARDBZYE.hl:592).  DISCHARGED 2026-09-19: verbatim
`LocalAuto22.is_scs_4T1_p22` (proved there; cs_adj card kit). -/
theorem SCS_4T1_IS_SCS_p33 : isScsV39 scs4T1 := is_scs_4T1_p22

/-- HOL `SCS_4T2_IS_SCS` (ARDBZYE.hl:684).  DISCHARGED 2026-09-19: verbatim
`LocalAuto22.is_scs_4T2_p22` (proved there; cs_adj card kit). -/
theorem SCS_4T2_IS_SCS_p33 : isScsV39 scs4T2 := is_scs_4T2_p22

/-! ### Funlist `is_scs` skeleton (verbatim clone of LocalAuto29's private
`isScs_mkFunlist_p29`/`funlist_symm_p29`/`funlist{3,4}_symm_p29` — those are
`private` in LocalAuto29, so this lane re-carries them under `_p33`; SHIM:
merge against the LA29 originals at the LocalAuto29 merge point). -/

/-- Symmetry of the `funlist_v39` tables (`psort` is symmetric). -/
private theorem funlist_symm_p33 (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (k i j : ℕ) :
    funlistV39 data d k i j = funlistV39 data d k j i := by
  unfold funlistV39
  rw [psort_swap_p20 k i j]
  by_cases h : i % k = j % k
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- Paired table symmetry for a 3-row registry. -/
private theorem funlist3_symm_p33 (la lb : List ((ℕ × ℕ) × ℝ)) (da db : ℝ) :
    ∀ i j, funlistV39 la da 3 i j = funlistV39 la da 3 j i ∧
      funlistV39 lb db 3 i j = funlistV39 lb db 3 j i :=
  fun i j => ⟨funlist_symm_p33 _ _ _ _ _, funlist_symm_p33 _ _ _ _ _⟩

/-- Paired table symmetry for a 4-row registry. -/
private theorem funlist4_symm_p33 (la lb : List ((ℕ × ℕ) × ℝ)) (da db : ℝ) :
    ∀ i j, funlistV39 la da 4 i j = funlistV39 la da 4 j i ∧
      funlistV39 lb db 4 i j = funlistV39 lb db 4 j i :=
  fun i j => ⟨funlist_symm_p33 _ _ _ _ _, funlist_symm_p33 _ _ _ _ _⟩

/-- Shared 21-conjunct skeleton for the funlist-table `is_scs_v39`
registries (verbatim `isScs_mkFunlist_p29`). -/
private theorem isScs_mkFunlist_p33 {k : ℕ} {d : ℝ} {a b : ℕ → ℕ → ℝ}
    (hk3 : 3 ≤ k) (hk6 : k ≤ 6) (hd : d < 0.9)
    (hpa : Periodic2 a k) (hpb : Periodic2 b k)
    (hsymm : ∀ i j, a i j = a j i ∧ b i j = b j i)
    (hdom : ∀ i j, a i j ≤ b i j)
    (hdiag0 : ∀ i, a i i = 0)
    (h2a : ∀ i j, i < k ∧ j < k ∧ i ≠ j → 2 ≤ a i j)
    (hb3 : ∀ i, k = 3 → b i (i + 1) < 4)
    (hble : ∀ i, 3 < k → b i (i + 1) ≤ cstab)
    (hcard : {i | i < k ∧ (2 * h0 < b i (i + 1) ∨ 2 < a i (i + 1))}.ncard + k ≤ 6) :
    isScsV39 (mkUnadornedV39 k d a b) := by
  unfold isScsV39
  simp only [mkUnadornedV39]
  refine ⟨hd, hk3, hk6, periodic_empty k, periodic_empty k, periodic_empty k,
    periodic_empty k, hpa, hpa, hpb, hpb, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, hdiag0,
    h2a, hb3, hble, fun _ _ hj => False.elim hj, fun _ _ hj => False.elim hj, hcard⟩
  · intro i j
    obtain ⟨h1, h2⟩ := hsymm i j
    exact ⟨h1, h1, h2, h2, trivial⟩
  · intro i j
    exact ⟨le_refl _, hdom i j, le_refl _⟩

/-- The mod-reduced edge of a funlist table (residue reader for the card
sweep: entry at `(i, i+1)` = entry at `(i % k, (i % k + 1) % k)`). -/
private theorem funlist_edge_mod_p33 (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (k : ℕ)
    (i : ℕ) (hk : k ≠ 0) :
    funlistV39 data d k i (i + 1) =
      funlistV39 data d k (i % k) ((i % k + 1) % k) := by
  rw [← funlist_mod_p20 data d k i (i + 1) hk, Nat.mod_add_mod i k 1]

/-- HOL `SCS_4T4_IS_SCS` (ARDBZYE.hl:778).  DISCHARGED 2026-09-20: direct
21-conjunct verification via the `isScs_mkFunlist_p33` skeleton + 16-cell
residue sweeps (the LA22 twin `is_scs_4T4_p22` is still `sorry`). -/
theorem SCS_4T4_IS_SCS_p33 : isScsV39 scs4T4 :=
  isScs_mkFunlist_p33 (k := 4) (d := 0.477)
    (a := funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4)
    (b := funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((1, 3), cstab)] (2 * h0) 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist4_symm_p33 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;>
        simp [assocdV39] <;>
          first | exact LE_sqrt8_2h0 | exact LE_sqrt8_2 | exact sqrt8_LE_6 |
            exact sqrt8_LE_CSTAB | exact LT_sqrt8_2h0 | exact two_h0_lt_cstab_p20 |
            norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      intro i j ⟨hik, hjk, hne⟩
      have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hi4 with rfl | rfl | rfl | rfl <;>
        rcases hj4 with rfl | rfl | rfl | rfl <;>
          simp_all [funlistV39, psort, assocdV39] <;>
            first | exact LE_sqrt8_2h0 | exact LE_sqrt8_2 | exact sqrt8_LE_6 |
              exact sqrt8_LE_CSTAB | exact LT_sqrt8_2h0 | exact two_h0_lt_cstab_p20 |
              norm_num [h0, cstab])
    (by intro i hk; omega)
    (by
      intro i hk3
      rw [funlist_edge_mod_p33 _ _ _ i (by omega)]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        first | exact sqrt8_LE_CSTAB | exact two_h0_le_cstab_p20 |
          norm_num [h0, cstab])
    (by
      have key : ∀ r : ℕ, r < 4 →
          ((2 * h0 < funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6),
                ((1, 3), cstab)] (2 * h0) 4 r ((r + 1) % 4) ∨
              2 < funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8),
                ((1, 3), Real.sqrt 8)] 2 4 r ((r + 1) % 4)) ↔ r = 0) := by
        intro r hr
        interval_cases r <;>
          simp [funlistV39, psort, assocdV39, LT_sqrt8_2h0, two_lt_two_h0_p20,
            two_h0_lt_cstab_p20] <;> norm_num [h0, cstab]
      have hS : {i | i < 4 ∧ (2 * h0 < funlistV39 [((0, 1), Real.sqrt 8),
                ((0, 2), 6), ((1, 3), cstab)] (2 * h0) 4 i (i + 1) ∨
              2 < funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8),
                ((1, 3), Real.sqrt 8)] 2 4 i (i + 1))} = {0} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        rw [funlist_edge_mod_p33 _ _ _ i (by omega),
          funlist_edge_mod_p33 _ _ _ i (by omega)]
        rw [key (i % 4) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      norm_num [h0, cstab])

/-- HOL `SCS_4T5_IS_SCS` (ARDBZYE.hl:886).  DISCHARGED 2026-09-20:
`isScs_mkFunlist_p33` skeleton + 16-cell residue sweeps (the LA22 twin
`is_scs_4T5_p22` is still `sorry`). -/
theorem SCS_4T5_IS_SCS_p33 : isScsV39 scs4T5 :=
  isScs_mkFunlist_p33 (k := 4) (d := 0.513)
    (a := funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
    (b := funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), cstab)] (2 * h0) 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist4_symm_p33 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;>
        simp [assocdV39] <;>
          first | exact LE_sqrt8_2h0 | exact LE_sqrt8_2 | exact sqrt8_LE_6 |
            exact sqrt8_LE_CSTAB | exact LT_sqrt8_2h0 | exact two_h0_lt_cstab_p20 |
            norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      intro i j ⟨hik, hjk, hne⟩
      have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hi4 with rfl | rfl | rfl | rfl <;>
        rcases hj4 with rfl | rfl | rfl | rfl <;>
          simp_all [funlistV39, psort, assocdV39] <;>
            first | exact LE_sqrt8_2h0 | exact LE_sqrt8_2 | exact sqrt8_LE_6 |
              exact sqrt8_LE_CSTAB | exact LT_sqrt8_2h0 | exact two_h0_lt_cstab_p20 |
              norm_num [h0, cstab])
    (by intro i hk; omega)
    (by
      intro i hk3
      rw [funlist_edge_mod_p33 _ _ _ i (by omega)]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        first | exact sqrt8_LE_CSTAB | exact two_h0_le_cstab_p20 |
          norm_num [h0, cstab])
    (by
      have key : ∀ r : ℕ, r < 4 →
          ((2 * h0 < funlistV39 [((0, 1), cstab), ((0, 2), 6),
                ((1, 3), cstab)] (2 * h0) 4 r ((r + 1) % 4) ∨
              2 < funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab),
                ((1, 3), cstab)] 2 4 r ((r + 1) % 4)) ↔ r = 0) := by
        intro r hr
        interval_cases r <;>
          simp [funlistV39, psort, assocdV39, LT_sqrt8_2h0, two_lt_two_h0_p20,
            two_h0_lt_cstab_p20] <;> norm_num [h0, cstab]
      have hS : {i | i < 4 ∧ (2 * h0 < funlistV39 [((0, 1), cstab), ((0, 2), 6),
                ((1, 3), cstab)] (2 * h0) 4 i (i + 1) ∨
              2 < funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab),
                ((1, 3), cstab)] 2 4 i (i + 1))} = {0} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        rw [funlist_edge_mod_p33 _ _ _ i (by omega),
          funlist_edge_mod_p33 _ _ _ i (by omega)]
        rw [key (i % 4) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      norm_num [h0, cstab])

/-- HOL `SCS_4I3_IS_SCS` (ARDBZYE.hl:995).  DISCHARGED 2026-09-20:
`isScs_mkFunlist_p33` skeleton + 16-cell residue sweeps (the LA22 twin
`is_scs_4I3_p22` is still `sorry`). -/
theorem SCS_4I3_IS_SCS_p33 : isScsV39 scs4I3 :=
  isScs_mkFunlist_p33 (k := 4) (d := 0.477)
    (a := funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4)
    (b := funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist4_symm_p33 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;>
        simp [assocdV39] <;>
          first | exact LE_sqrt8_2h0 | exact LE_sqrt8_2 | exact sqrt8_LE_6 |
            exact sqrt8_LE_CSTAB | exact LT_sqrt8_2h0 | exact two_h0_lt_cstab_p20 |
            norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      intro i j ⟨hik, hjk, hne⟩
      have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hi4 with rfl | rfl | rfl | rfl <;>
        rcases hj4 with rfl | rfl | rfl | rfl <;>
          simp_all [funlistV39, psort, assocdV39] <;>
            first | exact LE_sqrt8_2h0 | exact LE_sqrt8_2 | exact sqrt8_LE_6 |
              exact sqrt8_LE_CSTAB | exact LT_sqrt8_2h0 | exact two_h0_lt_cstab_p20 |
              norm_num [h0, cstab])
    (by intro i hk; omega)
    (by
      intro i hk3
      rw [funlist_edge_mod_p33 _ _ _ i (by omega)]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        first | exact sqrt8_LE_CSTAB | exact two_h0_le_cstab_p20 |
          norm_num [h0, cstab])
    (by
      have key : ∀ r : ℕ, r < 4 →
          ((2 * h0 < funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6),
                ((1, 3), 6)] (2 * h0) 4 r ((r + 1) % 4) ∨
              2 < funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8),
                ((1, 3), Real.sqrt 8)] 2 4 r ((r + 1) % 4)) ↔ r = 0) := by
        intro r hr
        interval_cases r <;>
          simp [funlistV39, psort, assocdV39, LT_sqrt8_2h0, two_lt_two_h0_p20,
            two_h0_lt_cstab_p20] <;> norm_num [h0, cstab]
      have hS : {i | i < 4 ∧ (2 * h0 < funlistV39 [((0, 1), Real.sqrt 8),
                ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) ∨
              2 < funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8),
                ((1, 3), Real.sqrt 8)] 2 4 i (i + 1))} = {0} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        rw [funlist_edge_mod_p33 _ _ _ i (by omega),
          funlist_edge_mod_p33 _ _ _ i (by omega)]
        rw [key (i % 4) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      norm_num [h0, cstab])

/-- HOL `SCS_3T3_IS_SCS` (ARDBZYE.hl:1104).  DISCHARGED 2026-09-20:
`isScs_mkFunlist_p33` skeleton + 9-cell residue sweeps; the card set is all
three residues (`cstab > 2 * h0` edges), `3 + 3 = 6 ≤ 6` (the LA22 twin
`is_scs_3T3_p22` is still `sorry`). -/
theorem SCS_3T3_IS_SCS_p33 : isScsV39 scs3T3 :=
  isScs_mkFunlist_p33 (k := 3) (d := 0.476)
    (a := funlistV39 [] (2 * h0) 3)
    (b := funlistV39 [] cstab 3)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist3_symm_p33 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 3 < 3 := Nat.mod_lt i (by omega)
      have h2 : j % 3 < 3 := Nat.mod_lt j (by omega)
      interval_cases i % 3 <;> interval_cases j % 3 <;>
        simp [assocdV39] <;>
          first | norm_num [h0, cstab] | exact sqrt8_LE_6 | exact sqrt8_LE_CSTAB |
            exact LE_sqrt8_2 | exact LE_sqrt8_2h0 | exact LT_sqrt8_2h0 |
            exact two_h0_lt_cstab_p20)
    (by intro i; simp [funlistV39])
    (by
      intro i j ⟨hik, hjk, hne⟩
      have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hi4 with rfl | rfl | rfl | rfl <;>
        rcases hj4 with rfl | rfl | rfl | rfl <;>
          simp_all [funlistV39, psort, assocdV39] <;>
            first | exact LE_sqrt8_2h0 | exact LE_sqrt8_2 | exact sqrt8_LE_6 |
              exact sqrt8_LE_CSTAB | exact LT_sqrt8_2h0 | exact two_h0_lt_cstab_p20 |
              norm_num [h0, cstab])
    (by
      intro i _
      rw [funlist_edge_mod_p33 _ _ _ i (by omega)]
      have hz : i % 3 < 3 := Nat.mod_lt i (by omega)
      interval_cases i % 3 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i hk3; omega)
    (by
      have hS : {i | i < 3 ∧ (2 * h0 < funlistV39 [] cstab 3 i (i + 1) ∨
            2 < funlistV39 [] (2 * h0) 3 i (i + 1))} = {0, 1, 2} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
        rw [funlist_edge_mod_p33 _ _ _ i (by omega),
          funlist_edge_mod_p33 _ _ _ i (by omega)]
        constructor
        · rintro ⟨hb3, hnum⟩
          interval_cases i
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl) <;>
            simp [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab]
      rw [hS]
      simp
      all_goals norm_num [h0, cstab])

/-- HOL `SCS_4I2_BASIC` (ARDBZYE.hl:1200). -/
theorem SCS_4I2_BASIC_p33 : scsBasicV39 scs4I2 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_4I2` (ARDBZYE.hl:1203). -/
theorem K_SCS_4I2_p33 : scs4I2.k = 4 := rfl

/-- HOL `SCS_4I1_BASIC` (ARDBZYE.hl:1206). -/
theorem SCS_4I1_BASIC_p33 : scsBasicV39 scs4I1 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_4I1` (ARDBZYE.hl:1209). -/
theorem K_SCS_4I1_p33 : scs4I1.k = 4 := rfl

/-- HOL `J_SCS_4I1` (ARDBZYE.hl:1212). -/
theorem J_SCS_4I1_p33 (i i1 j : ℕ) : (scsPropEquV39 scs4I1 i).J i1 j = False := rfl

/-- HOL `SCS_4T1_BASIC` (ARDBZYE.hl:1216). -/
theorem SCS_4T1_BASIC_p33 : scsBasicV39 scs4T1 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_4T1` (ARDBZYE.hl:1219). -/
theorem K_SCS_4T1_p33 : scs4T1.k = 4 := rfl

/-- HOL `SCS_4T2_BASIC` (ARDBZYE.hl:1222). -/
theorem SCS_4T2_BASIC_p33 : scsBasicV39 scs4T2 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_4T2` (ARDBZYE.hl:1225). -/
theorem K_SCS_4T2_p33 : scs4T2.k = 4 := rfl

/-- HOL `SCS_4T4_BASIC` (ARDBZYE.hl:1228). -/
theorem SCS_4T4_BASIC_p33 : scsBasicV39 scs4T4 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_4T4` (ARDBZYE.hl:1231). -/
theorem K_SCS_4T4_p33 : scs4T4.k = 4 := rfl

/-- HOL `J_SCS_3T4_1` (ARDBZYE.hl:1234). -/
theorem J_SCS_3T4_1_p33 (i1 j : ℕ) : scs3T4.J i1 j = False := rfl

/-- HOL `SCS_4I3_BASIC` (ARDBZYE.hl:1238). -/
theorem SCS_4I3_BASIC_p33 : scsBasicV39 scs4I3 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_4I3` (ARDBZYE.hl:1241). -/
theorem K_SCS_4I3_p33 : scs4I3.k = 4 := rfl

/-- HOL `SCS_3T3_BASIC` (ARDBZYE.hl:1244). -/
theorem SCS_3T3_BASIC_p33 : scsBasicV39 scs3T3 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_3T3` (ARDBZYE.hl:1247). -/
theorem K_SCS_3T3_p33 : scs3T3.k = 3 := rfl

/-- HOL `J_SCS_3T3` (ARDBZYE.hl:1250). -/
theorem J_SCS_3T3_p33 (i i1 j : ℕ) : (scsPropEquV39 scs3T3 i).J i1 j = False := rfl

/-- HOL `J_SCS_3T3_1` (ARDBZYE.hl:1253). -/
theorem J_SCS_3T3_1_p33 (i1 j : ℕ) : scs3T3.J i1 j = False := rfl

/-- HOL `SCS_4T5_BASIC` (ARDBZYE.hl:1258). -/
theorem SCS_4T5_BASIC_p33 : scsBasicV39 scs4T5 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_4T5` (ARDBZYE.hl:1261). -/
theorem K_SCS_4T5_p33 : scs4T5.k = 4 := rfl

/-- HOL `B_LE_CSTAB_SCS_4I2` (ARDBZYE.hl:1264). -/
theorem B_LE_CSTAB_SCS_4I2_p33 :
    (∀ i, scs4I2.b i (i + 1) ≤ cstab) ∧
      (∀ i, scs4I2.a i (i + 1) = 2 ∧ scs4I2.b i (i + 1) ≤ 2 * h0) := by
  refine ⟨fun i => ?_, fun i => ⟨a_edge_4I2_p33 i, ?_⟩⟩
  · rw [b_edge_4I2_p33]; exact two_h0_le_cstab_p20
  · rw [b_edge_4I2_p33]

/-- HOL `B_LE_CSTAB_SCS_4I1` (ARDBZYE.hl:1273). -/
theorem B_LE_CSTAB_SCS_4I1_p33 (i : ℕ) : scs4I1.b i (i + 1) ≤ cstab := by
  rw [b_edge_4I1_p33]; exact two_h0_le_cstab_p20

/-- HOL `h0_LT_B_SCS_4I2` (ARDBZYE.hl:1282). -/
theorem h0_LT_B_SCS_4I2_p33 :
    (∀ i j, scsDiag 4 i j → 4 * h0 < scs4I2.b i j) ∧
      (∀ i j, scsDiag 4 i j → scs4I2.a i j ≤ cstab) := by
  constructor <;> intro i j hd
  · rw [b_diag_4I2_p33 i j hd]; exact four_h0_lt_six_p20
  · rw [a_diag_4I2_p33 i j hd]; norm_num [cstab]

/-- HOL `h0_LT_B_SCS_4I1` (ARDBZYE.hl:1291). -/
theorem h0_LT_B_SCS_4I1_p33 :
    (∀ i j, scsDiag 4 i j → 4 * h0 < scs4I1.b i j) ∧
      (∀ i j, scsDiag 4 i j → scs4I1.a i j ≤ cstab) := by
  constructor <;> intro i j hd
  · rw [b_diag_4I1_p33 i j hd]; exact four_h0_lt_six_p20
  · rw [a_diag_4I1_p33 i j hd]; exact two_h0_le_cstab_p20

/-- HOL `SCS_4I2_GENERIC` (ARDBZYE.hl:1305). Proved modulo `GSXRFWM_p33`. -/
theorem SCS_4I2_GENERIC_p33 (v : ℕ → V3) (hv : v ∈ MMsV39 scs4I2) : scsGeneric v :=
  GSXRFWM_p33 scs4I2 v SCS_4I2_IS_SCS_p33 K_SCS_4I2_p33 hv

/-- HOL `A_LT_B_4I2` (ARDBZYE.hl:1313). -/
theorem A_LT_B_4I2_p33 :
    (∀ i, 2 < scs4I2.b i (i + 1)) ∧ (∀ i, scs4I2.a i (i + 1) = 2) := by
  refine ⟨fun i => ?_, fun i => a_edge_4I2_p33 i⟩
  rw [b_edge_4I2_p33]; exact two_lt_two_h0_p20

/-- HOL `A_LT_B_4I1` (ARDBZYE.hl:1321). -/
theorem A_LT_B_4I1_p33 :
    (∀ i, 2 < scs4I1.b i (i + 1)) ∧ (∀ i, scs4I1.a i (i + 1) = 2) := by
  refine ⟨fun i => ?_, fun i => a_edge_4I1_p33 i⟩
  rw [b_edge_4I1_p33]; exact two_lt_two_h0_p20

/-- HOL `SCS_M_4I2` (ARDBZYE.hl:1337). -/
theorem SCS_M_4I2_p33 : scsM scs4I2 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 (fun i hi => ?_)
  simp only [scsM, Set.mem_setOf_eq] at hi
  rw [b_edge_4I2_p33, a_edge_4I2_p33] at hi
  rcases hi.2 with h | h
  · exact absurd h (lt_irrefl _)
  · exact absurd h (by norm_num)

/-- HOL `CARD_SCS_M_4I2` (ARDBZYE.hl:1330). -/
theorem CARD_SCS_M_4I2_p33 : Set.ncard (scsM scs4I2) ≤ 1 := by
  rw [SCS_M_4I2_p33]; simp

/-- HOL `SCS_M_4I1` (ARDBZYE.hl:1349). -/
theorem SCS_M_4I1_p33 : scsM scs4I1 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 (fun i hi => ?_)
  simp only [scsM, Set.mem_setOf_eq] at hi
  rw [b_edge_4I1_p33, a_edge_4I1_p33] at hi
  rcases hi.2 with h | h
  · exact absurd h (lt_irrefl _)
  · exact absurd h (by norm_num)

/-- HOL `CARD_SCS_M_4I1` (ARDBZYE.hl:1343). -/
theorem CARD_SCS_M_4I1_p33 : Set.ncard (scsM scs4I1) ≤ 1 := by
  rw [SCS_M_4I1_p33]; simp

/-- HOL `SCS_4I2_IMP_SCS_4T1` (ARDBZYE.hl:1357).  DISCHARGED 2026-11-13
(la33keys-w1): the all-diags-open branch closes through
`JCYFMRP_V3_p29` (pinned edge) -> `JLXFDMJ_ge4_p27` (all edges = 2) ->
`BBsV39 scs4T1 v` reconstruction -> `XWNHLMD_MM_p33`. -/
theorem SCS_4I2_IMP_SCS_4T1_p33 (_hmn : main_nonlinear_terminal_v11) (v : ℕ → V3)
    (hv : v ∈ MMsV39 scs4I2)
    (hdiag : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) :
    MMsV39 scs4T1 ≠ ∅ := by
  have hBB : BBsV39 scs4I2 v := MMs_imp_BBs_p33 hv
  have hgen : scsGeneric v := SCS_4I2_GENERIC_p33 v hv
  have hdiagP : ∀ i j, scsDiag scs4I2.k i j →
      scs4I2.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧ 4 * h0 < scs4I2.b i j :=
    fun i j hd => ⟨h0_LT_B_SCS_4I2_p33.2 i j hd, hdiag i j hd, h0_LT_B_SCS_4I2_p33.1 i j hd⟩
  have hab : ∀ i, scs4I2.a i (i + 1) < scs4I2.b i (i + 1) := by
    intro i
    rw [A_LT_B_4I2_p33.2 i]
    exact A_LT_B_4I2_p33.1 i
  have ha2 : ∀ i, scs4I2.a i (i + 1) = 2 := fun i => A_LT_B_4I2_p33.2 i
  obtain ⟨i0, hbi0, hai0, hdist0⟩ :=
    JCYFMRP_V3_p29 _hmn scs4I2 v (by rw [K_SCS_4I2_p33]; norm_num)
      SCS_4I2_IS_SCS_p33 hv hgen SCS_4I2_BASIC_p33 CARD_SCS_M_4I2_p33 hdiagP hab ha2
  have hall : ∀ j, dist (v j) (v (j + 1)) = 2 := by
    intro j
    exact JLXFDMJ_ge4_p27 _hmn scs4I2 v i0 (by rw [K_SCS_4I2_p33]; norm_num)
      SCS_4I2_IS_SCS_p33 hv hgen SCS_4I2_BASIC_p33 hdist0
      (fun i j hd => h0_LT_B_SCS_4I2_p33.1 i j hd) CARD_SCS_M_4I2_p33
      (fun i j hd => ⟨h0_LT_B_SCS_4I2_p33.2 i j hd, hdiag i j hd⟩) hab hai0 hbi0 j
      (by rw [SCS_M_4I2_p33]; simp)
  have hfan : ConvexLocalFan (Set.range v) (Set.range fun i => ({v i, v (i + 1)} : Set V3))
      (Set.range fun i => (v i, v (i + 1))) :=
    (hBB.2.2.2).resolve_left (by rw [K_SCS_4I2_p33]; norm_num)
  have hBB' : BBsV39 scs4T1 v := by
    refine ⟨hBB.1, ?_, ?_, Or.inr hfan⟩
    · simpa [K_SCS_4I2_p33, K_SCS_4T1_p33] using hBB.2.1
    · intro i j
      constructor
      · simpa only [scs4I2, scs4T1, mkUnadornedV39] using (hBB.2.2.1 i j).1
      · have hb2 := (hBB.2.2.1 i j).2
        by_cases hsame : i % 4 = j % 4
        · have hvij : v i = v j :=
            CHANGE_W_IN_BBS_MOD_IS_SCS_p28 scs4I2 v i j SCS_4I2_IS_SCS_p33 hBB
              (by rw [K_SCS_4I2_p33]; exact hsame)
          have hbval : scs4T1.b i j = 0 := by
            simp only [scs4T1, mkUnadornedV39, csAdj, if_pos hsame]
          rw [hbval]
          exact le_of_eq (by rw [hvij]; exact dist_self (v j))
        · by_cases hadj : j % 4 = (i + 1) % 4 ∨ (j + 1) % 4 = i % 4
          · rcases hadj with hadj | hadj
            · have hvj : v j = v (i + 1) :=
                CHANGE_W_IN_BBS_MOD_IS_SCS_p28 scs4I2 v j (i + 1) SCS_4I2_IS_SCS_p33 hBB
                  (by rw [K_SCS_4I2_p33]; exact hadj)
              have hbval : scs4T1.b i j = 2 := by
                simp only [scs4T1, mkUnadornedV39, csAdj, if_neg hsame, if_pos (Or.inl hadj)]
              rw [hbval]
              exact le_of_eq (by rw [hvj]; exact hall i)
            · have hvi : v i = v (j + 1) :=
                CHANGE_W_IN_BBS_MOD_IS_SCS_p28 scs4I2 v i (j + 1) SCS_4I2_IS_SCS_p33 hBB
                  (by rw [K_SCS_4I2_p33]; exact hadj.symm)
              have hbval : scs4T1.b i j = 2 := by
                simp only [scs4T1, mkUnadornedV39, csAdj, if_neg hsame, if_pos (Or.inr hadj)]
              rw [hbval]
              exact le_of_eq (by rw [hvi, dist_comm]; exact hall j)
          · have hbval : scs4T1.b i j = 6 := by
              simp only [scs4T1, mkUnadornedV39, csAdj, if_neg hsame, if_neg hadj]
            rw [hbval]
            have hb6 : dist (v i) (v j) ≤ 6 := by
              have h := hb2
              rw [show scs4I2.b i j = 6 from by
                simp only [scs4I2, mkUnadornedV39, csAdj, if_neg hsame, if_neg hadj]] at h
              exact h
            exact hb6
  exact XWNHLMD_MM_p33 scs4I2 scs4T1 v SCS_4I2_IS_SCS_p33 SCS_4T1_IS_SCS_p33
    SCS_4I2_BASIC_p33 SCS_4T1_BASIC_p33 (by simp [K_SCS_4I2_p33, K_SCS_4T1_p33]) hv hBB'
    (by norm_num [scs4I2, scs4T1, mkUnadornedV39])
  -- DISCHARGED (2026-11-13, lane la33keys-w1): HOL ARDBZYE.hl:1357 chain —
  -- `SCS_4I2_GENERIC` -> `JCYFMRP_V3` (pinned edge) -> `JLXFDMJ` (all edges,
  -- via the `ge4` form `JLXFDMJ_ge4_p27` with `3 < 4` by `norm_num`) ->
  -- `BBsV39 scs4T1 v` (adjacent b-row `&2` from the edge equalities, residue
  -- classes via `CHANGE_W_IN_BBS_MOD_IS_SCS`) -> `XWNHLMD_MM`.  No new sorry;
  -- axioms = standard three.

/-- HOL `SCS_DIAG_4_CASES` (ARDBZYE.hl:1439). -/
theorem SCS_DIAG_4_CASES_p33 (i j : ℕ) :
    scsDiag 4 i j ↔ (i % 4 = 0 ∧ j % 4 = 2) ∨ (i % 4 = 1 ∧ j % 4 = 3) ∨
      (j % 4 = 0 ∧ i % 4 = 2) ∨ (j % 4 = 1 ∧ i % 4 = 3) := by
  constructor
  · intro h
    rcases diag_pair_cases_p33 i j h with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
    · exact Or.inl ⟨r1, r2⟩
    · exact Or.inr (Or.inl ⟨r1, r2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r2, r1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r2, r1⟩))
  · rintro (⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩)
    <;> rw [scsDiag] <;> omega

/-- `Periodic v 4` reduces every index to its residue. -/
private theorem per_mod4_p33 {v : ℕ → V3} (hv : Periodic v 4) (n : ℕ) :
    v n = v (n % 4) := by
  have key : ∀ m, v (n % 4 + 4 * m) = v (n % 4) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        have he : n % 4 + 4 * (k + 1) = (n % 4 + 4 * k) + 4 := by omega
        rw [he, hv]
        exact ih
  have h := key (n / 4)
  rwa [Nat.mod_add_div n 4] at h

/-- HOL `WLOG_4_BB_SCS` (ARDBZYE.hl:1455).  DISCHARGED 2026-09-20: the
mod-4 diag residue split + 4-periodicity of the `BBs` realisation + the
point-symmetry of `P`. -/
theorem WLOG_4_BB_SCS_p33 (s : ScsV39) (v : ℕ → V3) (i j : ℕ) (P : V3 → V3 → Prop)
    (hs : isScsV39 s) (hbb : BBsV39 s v) (hk : s.k = 4) (hd : scsDiag 4 i j)
    (hsym : ∀ i' j', P (v i') (v j') ↔ P (v j') (v i'))
    (hP : P (v i) (v j)) : P (v 0) (v 2) ∨ P (v 1) (v 3) := by
  have hp : Periodic v 4 := by rw [← hk]; exact hbb.2.1
  have ered : ∀ n r, n % 4 = r → v n = v r := fun n r hr => by
    rw [per_mod4_p33 hp n, hr]
  rcases diag_pair_cases_p33 i j hd with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  · refine Or.inl ?_
    have h2' := hP
    rwa [ered i 0 r1, ered j 2 r2] at h2'
  · refine Or.inr ?_
    have h2' := hP
    rwa [ered i 1 r1, ered j 3 r2] at h2'
  · refine Or.inl ?_
    have h2' := hP
    rw [ered i 2 r1, ered j 0 r2] at h2'
    exact (hsym 2 0).mp h2'
  · refine Or.inr ?_
    have h2' := hP
    rw [ered i 3 r1, ered j 1 r2] at h2'
    exact (hsym 3 1).mp h2'

/-- HOL `WLOG_4_BB_SCS_DIAG` (ARDBZYE.hl:1482).  DISCHARGED 2026-09-20: as
`WLOG_4_BB_SCS_p33`, with the two swap symmetries of the 4-ary `P`. -/
theorem WLOG_4_BB_SCS_DIAG_p33 (s : ScsV39) (v : ℕ → V3) (i j : ℕ)
    (P : V3 → V3 → V3 → V3 → Prop) (hs : isScsV39 s) (hbb : BBsV39 s v)
    (hk : s.k = 4) (hd : scsDiag 4 i j)
    (hsym1 : ∀ a b c d : ℕ, P (v a) (v b) (v c) (v d) ↔ P (v b) (v a) (v c) (v d))
    (hsym2 : ∀ a b c d : ℕ, P (v a) (v b) (v c) (v d) ↔ P (v a) (v b) (v d) (v c))
    (hP : P (v i) (v j) (v (i + 1)) (v (j + 1))) :
    P (v 0) (v 2) (v 1) (v 3) ∨ P (v 1) (v 3) (v 0) (v 2) := by
  have hp : Periodic v 4 := by rw [← hk]; exact hbb.2.1
  have ered : ∀ n r, n % 4 = r → v n = v r := fun n r hr => by
    rw [per_mod4_p33 hp n, hr]
  rcases diag_pair_cases_p33 i j hd with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  · refine Or.inl ?_
    have h2' := hP
    rwa [ered i 0 r1, ered j 2 r2, ered (i + 1) 1 (by omega),
      ered (j + 1) 3 (by omega)] at h2'
  · refine Or.inr ?_
    have h2' := hP
    rw [ered i 1 r1, ered j 3 r2, ered (i + 1) 2 (by omega),
      ered (j + 1) 0 (by omega)] at h2'
    exact (hsym2 1 3 2 0).mp h2'
  · refine Or.inl ?_
    have h2' := hP
    rw [ered i 2 r1, ered j 0 r2, ered (i + 1) 3 (by omega),
      ered (j + 1) 1 (by omega)] at h2'
    exact (hsym2 0 2 3 1).mp ((hsym1 2 0 3 1).mp h2')
  · refine Or.inr ?_
    have h2' := hP
    rw [ered i 3 r1, ered j 1 r2, ered (i + 1) 0 (by omega),
      ered (j + 1) 2 (by omega)] at h2'
    exact (hsym1 3 1 0 2).mp h2'

/-- HOL `DIST_DIAG_2_CASES_EQ_3` (ARDBZYE.hl:1536).  DISCHARGED 2026-09-20:
the mod-4 diag residue split over the `4I2` realisation (4-periodicity;
the off-diagonal pair readings are distance-commuted). -/
theorem DIST_DIAG_2_CASES_EQ_3_p33 (v : ℕ → V3) (i j : ℕ) (hv : v ∈ MMsV39 scs4I2)
    (hd : scsDiag 4 i j) (h1 : dist (v i) (v j) = 3)
    (h2 : dist (v (i + 1)) (v (j + 1)) = 3) :
    dist (v 0) (v 2) = 3 ∧ dist (v 1) (v 3) = 3 := by
  have hp : Periodic v 4 := by rw [← K_SCS_4I2_p33]; exact (MMs_imp_BBs_p33 hv).2.1
  have ered : ∀ n r, n % 4 = r → v n = v r := fun n r hr => by
    rw [per_mod4_p33 hp n, hr]
  rcases diag_pair_cases_p33 i j hd with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  · rw [ered i 0 r1, ered j 2 r2] at h1
    rw [ered (i + 1) 1 (by omega), ered (j + 1) 3 (by omega)] at h2
    exact ⟨h1, h2⟩
  · rw [ered i 1 r1, ered j 3 r2] at h1
    rw [ered (i + 1) 2 (by omega), ered (j + 1) 0 (by omega)] at h2
    exact ⟨by rw [dist_comm]; exact h2, h1⟩
  · rw [ered i 2 r1, ered j 0 r2] at h1
    rw [ered (i + 1) 3 (by omega), ered (j + 1) 1 (by omega)] at h2
    exact ⟨by rw [dist_comm]; exact h1, by rw [dist_comm]; exact h2⟩
  · rw [ered i 3 r1, ered j 1 r2] at h1
    rw [ered (i + 1) 0 (by omega), ered (j + 1) 2 (by omega)] at h2
    exact ⟨h2, by rw [dist_comm]; exact h1⟩

/-- HOL `SCS_DIAG_ADD1` (ARDBZYE.hl:1730). -/
theorem SCS_DIAG_ADD1_p33 (i j : ℕ) (h : scsDiag 4 i j) : scsDiag 4 (i + 1) (j + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  constructor <;> omega


/-- HOL `ASSUME_MIN_DIAG` (ARDBZYE.hl:1550).  DISCHARGED 2026-09-20: the
min-diag selection between the two diagonal classes (the `+2` shift reads
the same unordered pair, so the swapped class is distance-commuted). -/
theorem ASSUME_MIN_DIAG_p33 (v : ℕ → V3)
    (h : ∀ i j, v ∈ MMsV39 scs4I2 → scsDiag 4 i j → dist (v i) (v j) ≤ cstab →
      dist (v i) (v j) ≤ dist (v (i + 1)) (v (j + 1)) →
      MMsV39 scs4T1 ≠ ∅ ∨ MMsV39 scs4T2 ≠ ∅)
    (i j : ℕ) (hv : v ∈ MMsV39 scs4I2) (hd : scsDiag 4 i j)
    (hc : dist (v i) (v j) ≤ cstab) :
    MMsV39 scs4T1 ≠ ∅ ∨ MMsV39 scs4T2 ≠ ∅ := by
  rcases le_or_gt (dist (v (i + 1)) (v (j + 1))) (dist (v i) (v j)) with hle | hlt
  · have hshift : dist (v (i + 2)) (v (j + 2)) = dist (v i) (v j) := by
      have hp : Periodic v 4 := by rw [← K_SCS_4I2_p33]; exact (MMs_imp_BBs_p33 hv).2.1
      have ered : ∀ n r, n % 4 = r → v n = v r := fun n r hr => by
        rw [per_mod4_p33 hp n, hr]
      rcases diag_pair_cases_p33 i j hd with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ |
        ⟨r1, r2⟩
      · rw [ered (i + 2) 2 (by omega), ered (j + 2) 0 (by omega), ered i 0 r1,
          ered j 2 r2, dist_comm (v 2) (v 0)]
      · rw [ered (i + 2) 3 (by omega), ered (j + 2) 1 (by omega), ered i 1 r1,
          ered j 3 r2, dist_comm (v 3) (v 1)]
      · rw [ered (i + 2) 0 (by omega), ered (j + 2) 2 (by omega), ered i 2 r1,
          ered j 0 r2, dist_comm (v 0) (v 2)]
      · rw [ered (i + 2) 1 (by omega), ered (j + 2) 3 (by omega), ered i 3 r1,
          ered j 1 r2, dist_comm (v 1) (v 3)]
    exact h (i + 1) (j + 1) hv (SCS_DIAG_ADD1_p33 i j hd) (le_trans hle hc)
      (by rwa [hshift])
  · exact h i j hv hd hc (le_of_lt hlt)

/-- HOL `SCS_4I2_3_LE_A` (ARDBZYE.hl:1676): the a-diag value of `4I2` is 3. -/
theorem SCS_4I2_3_LE_A_p33 (v : ℕ → V3) (hbb : BBsV39 scs4I2 v) (i j : ℕ)
    (hd : scsDiag 4 i j) : 3 ≤ dist (v i) (v j) := by
  have h := (hbb.2.2.1 i j).1
  rw [a_diag_4I2_p33 i j hd] at h
  exact h

/-- `atn2 x y` is negative whenever `y < 0` (both branches of the definition). -/
private theorem atn2_neg_of_y_neg_p33 {x y : ℝ} (hy : y < 0) : atn2 x y < 0 := by
  unfold atn2
  by_cases h : |y| < x
  · rw [if_pos h]
    refine Real.arctan_lt_zero.mpr ?_
    exact div_neg_of_neg_of_pos hy (by linarith [abs_nonneg y])
  · rw [if_neg h, if_neg (by linarith), if_pos hy]
    have := Real.neg_pi_div_two_lt_arctan (x / y)
    linarith

/-- The upsilon determinant factors as a Heron product. -/
private theorem upsX_factor_p33 (a b c : ℝ) :
    upsX (a * a) (b * b) (c * c) = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
  unfold upsX
  ring

/-- `ups_x a² b² c² > 0` forces the triangle inequality `c < a + b`. -/
private theorem ups_triangle_p33 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 0 < upsX (a * a) (b * b) (c * c)) : c < a + b := by
  by_contra hle
  push_neg at hle
  have hfac := upsX_factor_p33 a b c
  have h4 : a + b - c ≤ 0 := by linarith
  have h2 : 0 < -a + b + c := by nlinarith
  have h3 : 0 < a - b + c := by nlinarith
  have h1 : 0 < a + b + c := by linarith
  have hprod : 0 < (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
    rw [← hfac]
    simpa only [pow_two] using h
  have hnonpos : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) ≤ 0 := by
    have hab : 0 ≤ (a + b + c) * (-a + b + c) * (a - b + c) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hab h4
  linarith

/-- HOL `ear_acute` (ARDBZYE.hl:1751): the `main_nonlinear_terminal_v11`
instance `2485876245a` (`delta4Y > 0` over the box) plus the `dihY`/atn2
rendering and the Heron factorization of `upsX` (which yields `y5 < y1 + y3`,
hence the registry's `y5 ≤ 2 * 2.52`).  PROVED 2026-11-05 (m1a-root-w4). -/
theorem ear_acute_p33 (_hmn : main_nonlinear_terminal_v11) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 ≤ y1 → y1 ≤ 2 * h0 → 2 ≤ y2 → y2 ≤ 2 * h0 →
      2 ≤ y3 → y3 ≤ 2 * h0 → 2 ≤ y4 → y4 ≤ 2 * h0 → 2 ≤ y6 → y6 ≤ 2 * h0 →
      3 ≤ y5 → 0 < upsX (y1 ^ 2) (y3 ^ 2) (y5 ^ 2) →
      dihY y1 y2 y3 y4 y5 y6 < Real.pi / 2 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy1u hy2 hy2u hy3 hy3u hy4 hy4u hy6 hy6u hy5 hups
  have h0val : h0 = (1.26 : ℝ) := rfl
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by rw [h0val]; norm_num
  have h1pos : (0 : ℝ) < y1 := by linarith
  have h3pos : (0 : ℝ) < y3 := by linarith
  have h5pos : (0 : ℝ) < y5 := by linarith
  have hups' : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) := by
    simpa only [pow_two] using hups
  have hupper : y5 < y1 + y3 := ups_triangle_p33 h1pos h3pos h5pos hups'
  have hy5u : y5 ≤ 2 * (2.52 : ℝ) := by
    have h1u : y1 ≤ 2 * h0 := hy1u
    have h3u : y3 ≤ 2 * h0 := hy3u
    nlinarith
  -- registry entry
  have hreg : mainEstimate_2485876245a :=
    _hmn "2485876245a" (by simp [mainNonlinearTerminalV11Ids_t11])
  have hdelta : 0 < delta4Y y1 y2 y3 y4 y5 y6 :=
    hreg y1 y2 y3 y4 y5 y6 hy1 (by rw [← h2h0]; exact hy1u) hy2 (by rw [← h2h0]; exact hy2u)
      hy3 (by rw [← h2h0]; exact hy3u) hy4 (by rw [← h2h0]; exact hy4u) (by linarith) hy5u
      hy6 (by rw [← h2h0]; exact hy6u)
  -- unfold dihY into its atn2 form
  have hdih : dihY y1 y2 y3 y4 y5 y6
      = Real.pi / 2 + atn2
          (Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6))
          (-(delta4Y y1 y2 y3 y4 y5 y6)) := by
    simp only [dihY, dihXf, deltaY, delta4Y, yOfX]
  rw [hdih]
  have hneg : atn2 (Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6))
      (-(delta4Y y1 y2 y3 y4 y5 y6)) < 0 :=
    atn2_neg_of_y_neg_p33 (by linarith)
  linarith


/-- HOL `SCS_DIAG_4_ADD2` (ARDBZYE.hl:1787). -/
theorem SCS_DIAG_4_ADD2_p33 (i : ℕ) : scsDiag 4 (i + 1) (i + 3) :=
  ⟨by omega, by omega, by omega⟩

/-- HOL `SCS_DIAG_4_ADD0` (ARDBZYE.hl:1792). -/
theorem SCS_DIAG_4_ADD0_p33 (i : ℕ) : scsDiag 4 i (i + 2) :=
  ⟨by omega, by omega, by omega⟩

/-- HOL `EDGE_4I2_LE_2H0` (ARDBZYE.hl:1801). -/
theorem EDGE_4I2_LE_2H0_p33 (v : ℕ → V3) (hbb : BBsV39 scs4I2 v) (i : ℕ) :
    dist (v i) (v (i + 1)) ≤ 2 * h0 ∧ 2 ≤ dist (v i) (v (i + 1)) := by
  have hb := (hbb.2.2.1 i (i + 1)).2
  have ha := (hbb.2.2.1 i (i + 1)).1
  rw [b_edge_4I2_p33] at hb
  rw [a_edge_4I2_p33] at ha
  exact ⟨hb, ha⟩

-- lane la33-straight-w1 kit: the `upsX`-positivity Gram lemma and the two
-- `azim`/`dihY` ear bridges consumed by `SCS_4I2_STRAIGHT_p33`.

private theorem upsX_pos_of_noncollinear_p33 {v1 v2 : V3}
    (hnc : ¬ Collinear ℝ ({(0:V3), v1, v2} : Set V3)) :
    0 < upsX (‖v1‖ ^ 2) (‖v2‖ ^ 2) (dist v1 v2 ^ 2) := by
  have hv1 : v1 ≠ 0 := by
    intro h; subst h
    exact hnc (by simpa using collinear_pair ℝ (0:V3) v2)
  have hgsq : 0 < (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) - (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2) := by
    by_contra hle
    have hAB : (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) ≤ (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2) := by
      linarith [not_lt.mp hle]
    have hcs : |v1 ⬝ᵥ v2| ≤ ‖v1‖ * ‖v2‖ := by
      rw [← inner_eq_dot]
      exact abs_real_inner_le_norm (x := v1) (y := v2)
    have hBA : (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2) ≤ (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) := by
      calc (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2)
          = |v1 ⬝ᵥ v2| * |v1 ⬝ᵥ v2| := (abs_mul_abs_self _).symm
        _ ≤ (‖v1‖ * ‖v2‖) * (‖v1‖ * ‖v2‖) := by
            nlinarith [hcs, abs_nonneg (v1 ⬝ᵥ v2),
              mul_nonneg (norm_nonneg v1) (norm_nonneg v2)]
        _ = (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) := by ring
    have hsqm : (‖v1‖ * ‖v2‖) * (‖v1‖ * ‖v2‖) = (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) := by
      ring
    have habs : |v1 ⬝ᵥ v2| = ‖v1‖ * ‖v2‖ := by
      refine (mul_self_inj_of_nonneg (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
      rw [abs_mul_abs_self, hsqm]
      linarith
    have hinner : ‖inner ℝ v1 v2‖ = ‖v1‖ * ‖v2‖ := by
      rw [inner_eq_dot, Real.norm_eq_abs]; exact habs
    rcases ((norm_inner_eq_norm_tfae ℝ v1 v2).out 1 3).mp hinner with h0 | ⟨c, hc⟩
    · exact hv1 h0
    · exact hnc (collinear3_iff_smul (v := (0:V3)) (w := v1) (w1 := v2) hv1 |>.mpr
        ⟨c, by simpa using hc⟩)
  have hcos : 2 * (v1 ⬝ᵥ v2) = ‖v1‖ ^ 2 + ‖v2‖ ^ 2 - ‖v1 - v2‖ ^ 2 := by
    have h := norm_sub_sq_real v1 v2
    rw [inner_eq_dot] at h
    linarith
  have hupseq : upsX (‖v1‖ ^ 2) (‖v2‖ ^ 2) (‖v1 - v2‖ ^ 2)
      = 4 * ((‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) - (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2)) := by
    simp only [upsX]
    linear_combination (2 * (v1 ⬝ᵥ v2) + ‖v1‖ ^ 2 + ‖v2‖ ^ 2 - ‖v1 - v2‖ ^ 2) * hcos
  rw [dist_eq_norm, hupseq]
  linarith

/-- `azim 0 b c d < π/2` from the `dihY` ear bound (first/second ray order). -/
private theorem azim_lt_half_pi_of_dihY_p33 (b c d : V3)
    (hnc1 : ¬ Collinear3 0 b c) (hnc2 : ¬ Collinear3 0 b d)
    (hle : azim 0 b c d ≤ Real.pi)
    (hdih : dihY ‖b‖ ‖c‖ ‖d‖ (dist c d) (dist b d) (dist b c) < Real.pi / 2) :
    azim 0 b c d < Real.pi / 2 := by
  rcases lt_or_ge (azim 0 b c d) Real.pi with hlt | hge
  · have hsame := azim_dihv_same hnc1 hnc2 hlt
    have hbr := DIHV_EQ_DIH_Y_4PT_B 0 b c d hnc1 hnc2
    rw [hsame, hbr]
    simpa only [dist_zero_left] using hdih
  · have hcompl := azim_dihv_compl hnc1 hnc2 hge
    have hbr := DIHV_EQ_DIH_Y_4PT_B 0 b c d hnc1 hnc2
    have h2 : azim 0 b c d = 2 * Real.pi - dihY ‖b‖ ‖c‖ ‖d‖ (dist c d) (dist b d) (dist b c) := by
      rw [hcompl, hbr]
      simp only [dist_zero_left]
    linarith [Real.pi_pos]

/-- `azim 0 b c d < π/2` from the `dihY` ear bound (swapped ray order). -/
private theorem azim_lt_half_pi_of_dihY_swap_p33 (b c d : V3)
    (hnc1 : ¬ Collinear3 0 b c) (hnc2 : ¬ Collinear3 0 b d)
    (hle : azim 0 b c d ≤ Real.pi)
    (hdih : dihY ‖b‖ ‖d‖ ‖c‖ (dist c d) (dist b c) (dist b d) < Real.pi / 2) :
    azim 0 b c d < Real.pi / 2 := by
  rcases lt_or_ge (azim 0 b c d) Real.pi with hlt | hge
  · have hsame := azim_dihv_same hnc1 hnc2 hlt
    have hsym := DIHV_SYM_2 0 b c d
    have hbr := DIHV_EQ_DIH_Y_4PT_B 0 b d c hnc2 hnc1
    rw [hsame, hsym, hbr]
    simpa only [dist_zero_left, dist_zero_right, dist_comm] using hdih
  · have hcompl := azim_dihv_compl hnc1 hnc2 hge
    have hsym := DIHV_SYM_2 0 b c d
    have hbr := DIHV_EQ_DIH_Y_4PT_B 0 b d c hnc2 hnc1
    have h2 : azim 0 b c d = 2 * Real.pi - dihY ‖b‖ ‖d‖ ‖c‖ (dist c d) (dist b c) (dist b d) := by
      rw [hcompl, hsym, hbr]
      simp only [dist_zero_left, dist_zero_right, dist_comm]
    linarith [Real.pi_pos]

/-- HOL `SCS_4I2_STRAIGHT` (ARDBZYE.hl:1813).  DISCHARGED 2026-11-05
(la33-straight-w1): the ear bound `ear_acute_p33` transported through the
`azim = dihV`/`dihV = dihY` bridge (the `azim >= pi` branch is killed by the
convex-local-fan wedge bound `azim <= pi`), then the two half-angles are
summed along the fan sector `(v i, v(i+1), v(i+2), v(i+3))`. -/
theorem SCS_4I2_STRAIGHT_p33 (_hmn : main_nonlinear_terminal_v11) (v : ℕ → V3) (i : ℕ)
    (hv : v ∈ MMsV39 scs4I2) : azim 0 (v i) (v (i + 1)) (v (i + 3)) < Real.pi := by
  have hbb : BBsV39 scs4I2 v := MMs_imp_BBs_p33 hv
  have hscs : isScsV39 scs4I2 := SCS_4I2_IS_SCS_p33
  have hp : Periodic v 4 := by
    have h := hbb.2.1
    rwa [K_SCS_4I2_p33] at h
  have hmod : ∀ n, v n = v (n % 4) := by
    intro n
    have key : ∀ m, v (n % 4 + 4 * m) = v (n % 4) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        have he : n % 4 + 4 * (k + 1) = (n % 4 + 4 * k) + 4 := by omega
        rw [he, hp (n % 4 + 4 * k)]
        exact ih
    have h := key (n / 4)
    rwa [Nat.mod_add_div n 4] at h
  have hvne : ∀ a b : ℕ, a % 4 ≠ b % 4 → v a ≠ v b := by
    intro a b hab h
    exact hab ((BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb a b).mp h)
  have hnorm : ∀ k, 2 ≤ ‖v k‖ ∧ ‖v k‖ ≤ 2 * h0 := fun k =>
    ballAnnulus_norm_bounds (hbb.1 ⟨k, rfl⟩)
  have hedge_le : ∀ k, dist (v k) (v (k + 1)) ≤ 2 * h0 :=
    fun k => (EDGE_4I2_LE_2H0_p33 v hbb k).1
  have hedge_ge : ∀ k, 2 ≤ dist (v k) (v (k + 1)) :=
    fun k => (EDGE_4I2_LE_2H0_p33 v hbb k).2
  have hdiag02 : 3 ≤ dist (v i) (v (i + 2)) :=
    SCS_4I2_3_LE_A_p33 v hbb i (i + 2) (SCS_DIAG_4_ADD0_p33 i)
  have hedge3_le : dist (v i) (v (i + 3)) ≤ 2 * h0 := by
    have h := hedge_le (i + 3)
    have he : v (i + 3 + 1) = v i := by
      rw [show i + 3 + 1 = i + 4 by omega, hp i]
    rw [he, dist_comm] at h
    exact h
  have hedge3_ge : 2 ≤ dist (v i) (v (i + 3)) := by
    have h := hedge_ge (i + 3)
    have he : v (i + 3 + 1) = v i := by
      rw [show i + 3 + 1 = i + 4 by omega, hp i]
    rw [he, dist_comm] at h
    exact h
  -- fan data
  have hclf : ConvexLocalFan (Set.range v)
      (Set.range fun k => ({v k, v (k + 1)} : Set V3))
      (Set.range fun k => (v k, v (k + 1))) :=
    BBS_IMP_CONVEX_LOCAL_FAN_p34 scs4I2 4 v (by norm_num) K_SCS_4I2_p33 hbb
  have hfan : LocalFan (Set.range v)
      (Set.range fun k => ({v k, v (k + 1)} : Set V3))
      (Set.range fun k => (v k, v (k + 1))) := hclf.1
  have hcvx := hclf.2
  have hdart : (v i, v (i + 1)) ∈ Set.range (fun k => (v k, v (k + 1))) := ⟨i, rfl⟩
  -- neighbour set at v i
  have hneigh : ee (v i) (Set.range fun k => ({v k, v (k + 1)} : Set V3))
      = {v (i + 1), v (i + 3)} := by
    ext w
    constructor
    · intro hw
      simp only [ee, Set.mem_setOf_eq] at hw
      obtain ⟨k, hk⟩ := hw
      have hk1 : v k ∈ ({v i, w} : Set V3) := hk ▸ (by simp : v k ∈ ({v k, v (k + 1)} : Set V3))
      have hk2 : v (k + 1) ∈ ({v i, w} : Set V3) :=
        hk ▸ (by simp : v (k + 1) ∈ ({v k, v (k + 1)} : Set V3))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk1 hk2
      have hgoal : w = v (i + 1) ∨ w = v (i + 3) := by
        rcases hk1 with h1 | h1 <;> rcases hk2 with h2 | h2
        · exfalso
          have h1' : k % 4 = i % 4 := (BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb k i).mp h1
          have h2' : (k + 1) % 4 = i % 4 := (BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb (k + 1) i).mp h2
          omega
        · left
          have hkmod : (k + 1) % 4 = (i + 1) % 4 := by
            have h1' : k % 4 = i % 4 := (BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb k i).mp h1
            omega
          rw [← h2, hmod (k + 1), hmod (i + 1), hkmod]
        · right
          have hkmod : k % 4 = (i + 3) % 4 := by
            have h2' : (k + 1) % 4 = i % 4 := (BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb (k + 1) i).mp h2
            omega
          rw [← h1, hmod k, hmod (i + 3), hkmod]
        · exfalso
          have h1' : (k + 1) % 4 = k % 4 :=
            (BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb (k + 1) k).mp (by rw [h2, ← h1])
          omega
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hgoal
    · intro hw
      have hw' : w = v (i + 1) ∨ w = v (i + 3) := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hw
      rcases hw' with h | h
      · rw [h]
        exact Set.mem_range_self i
      · rw [h]
        refine ⟨i + 3, ?_⟩
        show ({v (i + 3), v (i + 3 + 1)} : Set V3) = {v i, v (i + 3)}
        rw [show i + 3 + 1 = i + 4 by omega, hp i]
        exact Set.pair_comm _ _
  have hcard : 1 < (ee (v i) (Set.range fun k => ({v k, v (k + 1)} : Set V3))).ncard := by
    rw [hneigh]
    have hne : v (i + 1) ≠ v (i + 3) := hvne (i + 1) (i + 3) (by omega)
    rw [Set.ncard_pair hne]
    norm_num
  -- fan successor is v (i+3)
  have hsete : Kepler.Text.Fan.setOfEdge (v i) Set.univ
      (Set.range fun k => ({v k, v (k + 1)} : Set V3)) = {v (i + 1), v (i + 3)} := by
    rw [show Kepler.Text.Fan.setOfEdge (v i) Set.univ
        (Set.range fun k => ({v k, v (k + 1)} : Set V3))
        = ee (v i) (Set.range fun k => ({v k, v (k + 1)} : Set V3)) from by
      ext w
      simp only [Kepler.Text.Fan.setOfEdge, ee, Set.mem_setOf_eq, Set.mem_univ, and_true]]
    exact hneigh
  have hsigma : Kepler.Text.Fan.sigmaFan 0 Set.univ
      (Set.range fun k => ({v k, v (k + 1)} : Set V3)) (v i) (v (i + 1)) = v (i + 3) := by
    have hne1 : ({v (i + 1), v (i + 3)} : Set V3) ≠ {v (i + 1)} := by
      intro h
      have hmem : v (i + 3) ∈ ({v (i + 1)} : Set V3) := by
        rw [← h]; simp
      exact hvne (i + 3) (i + 1) (by omega) (by simpa using hmem)
    rw [Kepler.Text.Fan.sigmaFan, hsete, if_neg hne1]
    have hP : (fun w => w ∈ ({v (i + 1), v (i + 3)} : Set V3) ∧ w ≠ v (i + 1) ∧
        ∀ w1 ∈ ({v (i + 1), v (i + 3)} : Set V3), w1 ≠ v (i + 1) →
          azim 0 (v i) (v (i + 1)) w ≤ azim 0 (v i) (v (i + 1)) w1) (v (i + 3)) := by
      refine ⟨?_, ?_, ?_⟩
      · simp
      · exact hvne (i + 3) (i + 1) (by omega)
      · intro w1 hw1 hw1ne
        rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hw1) with h | h
        · exact absurd h hw1ne
        · rw [h]
    have huniq : ∀ w, (fun w => w ∈ ({v (i + 1), v (i + 3)} : Set V3) ∧ w ≠ v (i + 1) ∧
        ∀ w1 ∈ ({v (i + 1), v (i + 3)} : Set V3), w1 ≠ v (i + 1) →
          azim 0 (v i) (v (i + 1)) w ≤ azim 0 (v i) (v (i + 1)) w1) w → w = v (i + 3) := by
      intro w hw
      obtain ⟨hw1, hw2, -⟩ := hw
      rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hw1) with h | h
      · exact absurd h hw2
      · exact h
    exact huniq _ (Classical.epsilon_spec (p := fun w => w ∈ ({v (i + 1), v (i + 3)} : Set V3) ∧
      w ≠ v (i + 1) ∧ ∀ w1 ∈ ({v (i + 1), v (i + 3)} : Set V3), w1 ≠ v (i + 1) →
        azim 0 (v i) (v (i + 1)) w ≤ azim 0 (v i) (v (i + 1)) w1) ⟨v (i + 3), hP⟩)
  -- azim values
  have haz : azimInFan (v i, v (i + 1)) (Set.range fun k => ({v k, v (k + 1)} : Set V3))
      = azim 0 (v i) (v (i + 1)) (v (i + 3)) := by
    rw [Kepler.Text.azimInFan, if_pos hcard, hsigma]
  have hle_a : azim 0 (v i) (v (i + 1)) (v (i + 3)) ≤ Real.pi := by
    have h := (hcvx (v i, v (i + 1)) hdart).1
    rwa [haz] at h
  have hwedge : ∀ w ∈ Set.range v,
      azim 0 (v i) (v (i + 1)) w ≤ azim 0 (v i) (v (i + 1)) (v (i + 3)) := by
    intro w hw
    have h := (hcvx (v i, v (i + 1)) hdart).2 hw
    rw [Kepler.Text.wedgeInFanGe, if_pos hcard, hsigma] at h
    exact h.2
  have hle_a1 : azim 0 (v i) (v (i + 1)) (v (i + 2))
      ≤ azim 0 (v i) (v (i + 1)) (v (i + 3)) := hwedge (v (i + 2)) ⟨i + 2, rfl⟩
  -- non-collinearity from Generic
  have hgen : scsGeneric v := SCS_4I2_GENERIC_p33 v hv
  have hnc : ∀ a b : V3, a ∈ Set.range v → b ∈ Set.range v → a ≠ b →
      ¬ Collinear ℝ ({0, a, b} : Set V3) := by
    intro a b ha hb hne
    exact PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14 (Set.range v)
      (Set.range fun k => ({v k, v (k + 1)} : Set V3))
      (Set.range fun k => (v k, v (k + 1))) a b hfan ha hb hne hgen
  have hnc01 : ¬ Collinear3 0 (v i) (v (i + 1)) :=
    hnc (v i) (v (i + 1)) ⟨i, rfl⟩ ⟨i + 1, rfl⟩ (hvne i (i + 1) (by omega))
  have hnc02 : ¬ Collinear3 0 (v i) (v (i + 2)) :=
    hnc (v i) (v (i + 2)) ⟨i, rfl⟩ ⟨i + 2, rfl⟩ (hvne i (i + 2) (by omega))
  have hnc03 : ¬ Collinear3 0 (v i) (v (i + 3)) :=
    hnc (v i) (v (i + 3)) ⟨i, rfl⟩ ⟨i + 3, rfl⟩ (hvne i (i + 3) (by omega))
  -- ear bounds
  have hups02 : 0 < upsX (‖v i‖ ^ 2) (‖v (i + 2)‖ ^ 2) (dist (v i) (v (i + 2)) ^ 2) :=
    upsX_pos_of_noncollinear_p33 hnc02
  have hear1 : dihY (‖v i‖) (‖v (i + 1)‖) (‖v (i + 2)‖) (dist (v (i + 1)) (v (i + 2)))
      (dist (v i) (v (i + 2))) (dist (v i) (v (i + 1))) < Real.pi / 2 :=
    ear_acute_p33 _hmn (‖v i‖) (‖v (i + 1)‖) (‖v (i + 2)‖) (dist (v (i + 1)) (v (i + 2)))
      (dist (v i) (v (i + 2))) (dist (v i) (v (i + 1)))
      (hnorm i).1 (hnorm i).2 (hnorm (i + 1)).1 (hnorm (i + 1)).2
      (hnorm (i + 2)).1 (hnorm (i + 2)).2 (hedge_ge (i + 1)) (hedge_le (i + 1))
      (hedge_ge i) (hedge_le i) hdiag02 hups02
  have hear2 : dihY (‖v i‖) (‖v (i + 3)‖) (‖v (i + 2)‖) (dist (v (i + 2)) (v (i + 3)))
      (dist (v i) (v (i + 2))) (dist (v i) (v (i + 3))) < Real.pi / 2 :=
    ear_acute_p33 _hmn (‖v i‖) (‖v (i + 3)‖) (‖v (i + 2)‖) (dist (v (i + 2)) (v (i + 3)))
      (dist (v i) (v (i + 2))) (dist (v i) (v (i + 3)))
      (hnorm i).1 (hnorm i).2 (hnorm (i + 3)).1 (hnorm (i + 3)).2
      (hnorm (i + 2)).1 (hnorm (i + 2)).2 (hedge_ge (i + 2)) (hedge_le (i + 2))
      hedge3_ge hedge3_le hdiag02 hups02
  have hxv : v i ≠ 0 := by
    intro h0
    have h2 := (hnorm i).1
    rw [h0, norm_zero] at h2
    linarith
  have hsum : azim 0 (v i) (v (i + 1)) (v (i + 3))
      = azim 0 (v i) (v (i + 1)) (v (i + 2)) + azim 0 (v i) (v (i + 2)) (v (i + 3)) :=
    sum4_azim_fan (x := 0) (v := v i) (u := v (i + 1)) (w1 := v (i + 2)) (w2 := v (i + 3))
      hxv hnc01 hnc02 hnc03 hle_a1
  -- first angle
  have ha1 : azim 0 (v i) (v (i + 1)) (v (i + 2)) < Real.pi / 2 :=
    azim_lt_half_pi_of_dihY_p33 (v i) (v (i + 1)) (v (i + 2)) hnc01 hnc02
      (le_trans hle_a1 hle_a) hear1
  -- second angle bound from the split
  have hle_a2 : azim 0 (v i) (v (i + 2)) (v (i + 3)) ≤ Real.pi := by
    have h0 := azim_nonneg 0 (v i) (v (i + 1)) (v (i + 2))
    linarith
  have ha2 : azim 0 (v i) (v (i + 2)) (v (i + 3)) < Real.pi / 2 :=
    azim_lt_half_pi_of_dihY_swap_p33 (v i) (v (i + 2)) (v (i + 3)) hnc02 hnc03 hle_a2 hear2
  linarith
  -- DISCHARGES: NEEDS ARDBZYE.hl SCS_4I2_STRAIGHT.

/-- HOL `SCS_4I2_STRAIGHT_ALL` (ARDBZYE.hl:1919).  DISCHARGED 2026-11-05
(la33-straight-w1): the four residues instantiated from
`SCS_4I2_STRAIGHT_p33` with the 4-periodicity rewrites `v 4 = v 0`,
`v 5 = v 1`, `v 6 = v 2`. -/
theorem SCS_4I2_STRAIGHT_ALL_p33 (_hmn : main_nonlinear_terminal_v11) (v : ℕ → V3)
    (hv : v ∈ MMsV39 scs4I2) :
    azim 0 (v 0) (v 1) (v 3) < Real.pi ∧ azim 0 (v 1) (v 2) (v 0) < Real.pi ∧
      azim 0 (v 2) (v 3) (v 1) < Real.pi ∧ azim 0 (v 3) (v 0) (v 2) < Real.pi := by
  have hp : Periodic v 4 := by
    have h := (MMs_imp_BBs_p33 hv).2.1
    rwa [K_SCS_4I2_p33] at h
  have e4 : v 4 = v 0 := by simpa using hp 0
  have e5 : v 5 = v 1 := by simpa using hp 1
  have e6 : v 6 = v 2 := by simpa using hp 2
  have h0 : azim 0 (v 0) (v 1) (v 3) < Real.pi := SCS_4I2_STRAIGHT_p33 _hmn v 0 hv
  have h1 : azim 0 (v 1) (v 2) (v 0) < Real.pi := by
    have h : azim 0 (v 1) (v 2) (v 4) < Real.pi := SCS_4I2_STRAIGHT_p33 _hmn v 1 hv
    rwa [e4] at h
  have h2 : azim 0 (v 2) (v 3) (v 1) < Real.pi := by
    have h : azim 0 (v 2) (v 3) (v 5) < Real.pi := SCS_4I2_STRAIGHT_p33 _hmn v 2 hv
    rwa [e5] at h
  have h3 : azim 0 (v 3) (v 0) (v 2) < Real.pi := by
    have h : azim 0 (v 3) (v 4) (v 6) < Real.pi := SCS_4I2_STRAIGHT_p33 _hmn v 3 hv
    rwa [e4, e6] at h
  exact ⟨h0, h1, h2, h3⟩
  -- DISCHARGES: NEEDS ARDBZYE.hl SCS_4I2_STRAIGHT_ALL.

/-- HOL `EDGE_EQ_2_4I2` (ARDBZYE.hl:1965).  DISCHARGED 2026-11-12 (k3edge-w1):
the `CUXVZOZ_p21` instance at `p1 := i + 1` (dagcut `04ab3cac` opened the
LA21 engine to this file).  Side conditions: `hd` from `SCS_4I2_3_LE_A_p33`
+ 4-periodicity; `ha` by the mod-4 psort-class analysis (excluded class
`{(i), (i+2)}`, the other diagonal `> 3` from the inlined
`EXPAND_DIAG_4_DIST_p33` second conjunct); `hb` via `four_h0_lt_six_p20`;
`hang`/`hcase` from `SCS_4I2_STRAIGHT_p33` through the
`BB_RHO_NODE_IVS_p26` interior-angle bridge; `h2`/`hdc` from
`EDGE_4I2_LE_2H0_p33` + `two_h0_le_cstab_p20`. -/
theorem EDGE_EQ_2_4I2_p33 (_hmn : main_nonlinear_terminal_v11) (v : ℕ → V3) (i j : ℕ)
    (hv : v ∈ MMsV39 scs4I2) (hd : scsDiag 4 i j) (h3a : 3 ≤ dist (v i) (v j))
    (h3b : 3 < dist (v (i + 1)) (v (j + 1))) :
    dist (v (i + 1)) (v (i + 2)) = 2 := by
  have hbb : BBsV39 scs4I2 v := MMs_imp_BBs_p33 hv
  have hscs : isScsV39 scs4I2 := SCS_4I2_IS_SCS_p33
  have hgen : scsGeneric v := SCS_4I2_GENERIC_p33 v hv
  have hp : Periodic v 4 := by
    have hper := (MMs_imp_BBs_p33 hv).2.1
    rwa [K_SCS_4I2_p33] at hper
  have hvt : ∀ a b : ℕ, a % 4 = b % 4 → v a = v b := by
    intro a b hab
    have h := (BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb a b).mpr
    rw [K_SCS_4I2_p33] at h
    exact h hab
  -- interior-angle bridge: `interiorAngle1 0 FF (v p) = azim 0 (v p) (v (p+1)) (v (p+3))`
  have hia : ∀ p : ℕ, interiorAngle1 0 (Set.range fun k => (v k, v (k + 1))) (v p) =
      azim 0 (v p) (v (p + 1)) (v (p + 3)) := by
    intro p
    have hbr := BB_RHO_NODE_IVS_p26 scs4I2 4 v (v p) (Set.range v)
        (Set.range fun k => ({v k, v (k + 1)} : Set V3))
        (Set.range fun k => (v k, v (k + 1))) p K_SCS_4I2_p33 rfl rfl rfl rfl hscs
        (by norm_num) hbb
    obtain ⟨hrho, hivs⟩ := hbr
    show azim 0 (v p) (rhoNode1 (Set.range fun k => (v k, v (k + 1))) (v p))
        (ivsRhoNode1 (Set.range fun k => (v k, v (k + 1))) (v p)) = _
    rw [hrho, hivs]
    have hp31 : p + 4 - 1 = p + 3 := by omega
    rw [hp31]
  -- psort residue form
  have h4r : ∀ x y : ℕ, psort 4 (x, y) =
      (if x % 4 ≤ y % 4 then (x % 4, y % 4) else (y % 4, x % 4)) := fun x y => rfl
  -- the three interior-angle bounds from straightness
  have hang1 : interiorAngle1 0 (Set.range fun k => (v k, v (k + 1))) (v (i + 1)) < Real.pi := by
    rw [hia (i + 1)]
    exact SCS_4I2_STRAIGHT_p33 _hmn v (i + 1) hv
  have hcase1 : interiorAngle1 0 (Set.range fun k => (v k, v (k + 1))) (v (i + 1 + 1)) < Real.pi := by
    rw [show i + 1 + 1 = i + 2 from rfl, hia (i + 2)]
    exact SCS_4I2_STRAIGHT_p33 _hmn v (i + 2) hv
  -- the strict other-diagonal bound (`EXPAND_DIAG_4_DIST_p33` conjunct two,
  -- inlined: this declaration precedes it in file order)
  have hv13 : 3 < dist (v (i + 1)) (v (i + 3)) := by
    have hd1 : scsDiag 4 (i + 1) (j + 1) := SCS_DIAG_ADD1_p33 i j hd
    have hd1' : scsDiag 4 (j + 1) (i + 1) :=
      ⟨fun h => hd1.1 h.symm, fun h => hd1.2.2 h.symm, fun h => hd1.2.1 h.symm⟩
    have hmod2 : (i + 1) % 4 = (j + 3) % 4 := EXPAND_DIAG_4_p33 (j + 1) (i + 1) hd1'
    have hkey : (i + 3) % 4 = (j + 1) % 4 := by omega
    have hvj1 : v (j + 1) = v (i + 3) := by
      have h := (BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb (j + 1) (i + 3)).mpr
      rw [K_SCS_4I2_p33] at h
      exact h hkey.symm
    rw [← hvj1]; exact h3b
  -- the a-table strictness on diagonals (excluded psort class = `(i + 4, i + 2)`)
  have ha : ∀ a' b' : ℕ, scsDiag 4 a' b' →
      psort 4 (a', b') ≠ psort 4 (i + 1 + 3, i + 1 + 1) →
      scs4I2.a a' b' < dist (v a') (v b') := by
    intro a' b' hd' hne'
    have hmod : b' % 4 = (a' + 2) % 4 := EXPAND_DIAG_4_p33 a' b' hd'
    have hclass : a' % 4 = i % 4 ∨ a' % 4 = (i + 1) % 4 ∨ a' % 4 = (i + 2) % 4 ∨
        a' % 4 = (i + 3) % 4 := by
      have h1 : a' % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have h2 : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
      omega
    have e1 : (i + 1 + 3) % 4 = i % 4 := by omega
    have e2 : (i + 1 + 1) % 4 = (i + 2) % 4 := by omega
    rcases hclass with h | h | h | h
    · exfalso
      apply hne'
      have hb2 : b' % 4 = (i + 2) % 4 := by rw [hmod]; omega
      rw [h4r a' b', h4r (i + 1 + 3) (i + 1 + 1), h, hb2, e1, e2]
      try (split_ifs <;> simp only [Prod.mk.injEq] <;> omega)
    · have ea : v a' = v (i + 1) := hvt a' (i + 1) h
      have eb : v b' = v (i + 3) := hvt b' (i + 3) (by rw [hmod]; omega)
      rw [a_diag_4I2_p33 a' b' hd', ea, eb]
      exact hv13
    · exfalso
      apply hne'
      have hb0 : b' % 4 = i % 4 := by rw [hmod]; omega
      rw [h4r a' b', h4r (i + 1 + 3) (i + 1 + 1), h, hb0, e1, e2]
      try (split_ifs <;> simp only [Prod.mk.injEq] <;> omega)
    · have ea : v a' = v (i + 3) := hvt a' (i + 3) h
      have eb : v b' = v (i + 1) := hvt b' (i + 1) (by rw [hmod]; omega)
      rw [a_diag_4I2_p33 a' b' hd', ea, eb, dist_comm]
      exact hv13
  -- the b-table slack on diagonals
  have hb : ∀ a' b' : ℕ, scsDiag 4 a' b' → 4 * h0 < scs4I2.b a' b' := by
    intro a' b' hd'
    rw [b_diag_4I2_p33 a' b' hd']
    exact four_h0_lt_six_p20
  -- CUXVZOZ instantiation at `p1 := i + 1`
  exact CUXVZOZ_p21 _hmn scs4I2 (Set.range fun k => (v k, v (k + 1))) 4 (i + 1) v
    rfl hscs (K_SCS_4I2_p33.symm) (by norm_num) hv SCS_4I2_BASIC_p33 hgen
    (by
      rw [show i + 1 + 3 = i + 4 by omega, hp i]
      exact SCS_4I2_3_LE_A_p33 v hbb i (i + 2) (SCS_DIAG_4_ADD0_p33 i))
    ha hb hang1 (Or.inr hcase1)
    (a_edge_4I2_p33 (i + 1))
    (le_of_eq (b_edge_4I2_p33 (i + 1)))
    (by
      rw [show i + 1 + 3 = i + 4 by omega, hp i]
      exact (EDGE_4I2_LE_2H0_p33 v hbb i).2)
    (by
      rw [show i + 1 + 3 = i + 4 by omega, hp i]
      exact (EDGE_4I2_LE_2H0_p33 v hbb i).1.trans two_h0_le_cstab_p20)
  -- DISCHARGES: NEEDS ARDBZYE.hl EDGE_EQ_2_4I2.

/-- HOL `EXPAND_DIAG_4_DIST` (ARDBZYE.hl:2084).  DISCHARGED 2026-11-12
(k3edge-w1): pure mod-4 transport — `EXPAND_DIAG_4_p33` gives
`j % 4 = (i + 2) % 4` and `SCS_DIAG_ADD1_p33` + `EXPAND_DIAG_4_p33` give
`(i + 3) % 4 = (j + 1) % 4`; the two distance facts then ride
`BB_VV_FUN_EQ_p26` (mod-k injectivity/surjectivity of `v`) from
`(v i, v j)` resp. `(v (i + 1), v (j + 1))` to the stated pairs.  No
`main_nonlinear_terminal_v11` content consumed (`_hmn` unused). -/
theorem EXPAND_DIAG_4_DIST_p33 (_hmn : main_nonlinear_terminal_v11) (v : ℕ → V3)
    (i j : ℕ) (hv : v ∈ MMsV39 scs4I2) (hd : scsDiag 4 i j)
    (h3a : 3 ≤ dist (v i) (v j)) (h3b : 3 < dist (v (i + 1)) (v (j + 1))) :
    3 ≤ dist (v i) (v (i + 2)) ∧ 3 < dist (v (i + 1)) (v (i + 3)) := by
  have hbb : BBsV39 scs4I2 v := MMs_imp_BBs_p33 hv
  have hscs : isScsV39 scs4I2 := SCS_4I2_IS_SCS_p33
  -- first diagonal: `v j = v (i + 2)` from `j % 4 = (i + 2) % 4`
  have hmod_ij : j % 4 = (i + 2) % 4 := EXPAND_DIAG_4_p33 i j hd
  have hvj : v j = v (i + 2) := by
    have h := (BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb j (i + 2)).mpr
    rw [K_SCS_4I2_p33] at h
    exact h hmod_ij
  -- second diagonal: `(i + 3) % 4 = (j + 1) % 4`, hence `v (j + 1) = v (i + 3)`
  have hd1 : scsDiag 4 (i + 1) (j + 1) := SCS_DIAG_ADD1_p33 i j hd
  have hd1' : scsDiag 4 (j + 1) (i + 1) :=
    ⟨fun h => hd1.1 h.symm, fun h => hd1.2.2 h.symm, fun h => hd1.2.1 h.symm⟩
  have hmod2 : (i + 1) % 4 = (j + 3) % 4 := EXPAND_DIAG_4_p33 (j + 1) (i + 1) hd1'
  have hkey : (i + 3) % 4 = (j + 1) % 4 := by omega
  have hvj1 : v (j + 1) = v (i + 3) := by
    have h := (BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb (j + 1) (i + 3)).mpr
    rw [K_SCS_4I2_p33] at h
    exact h hkey.symm
  refine ⟨?_, ?_⟩
  · rw [← hvj]; exact h3a
  · rw [← hvj1]; exact h3b
  -- DISCHARGES: NEEDS ARDBZYE.hl EXPAND_DIAG_4_DIST.

/-- HOL `B_LE_CSTAB_SCS_4I2_prime` (ARDBZYE.hl:2107). -/
theorem B_LE_CSTAB_SCS_4I2_prime_p33 (i : ℕ) :
    scs4I2.a (i + 1) (1 * 4 + i) = 2 ∧ scs4I2.b (i + 1) (1 * 4 + i) ≤ 2 * h0 := by
  have hneg : ¬((i + 1) % 4 = (1 * 4 + i) % 4) := by omega
  have hpos : (1 * 4 + i) % 4 = ((i + 1) + 1) % 4 ∨
      (1 * 4 + i + 1) % 4 = (i + 1) % 4 := by omega
  refine ⟨?_, ?_⟩
  · simp only [scs4I2, mkUnadornedV39, csAdj, if_neg hneg, if_pos hpos]
  · simp only [scs4I2, mkUnadornedV39, csAdj, if_neg hneg, if_pos hpos]
    exact le_refl _

/-- HOL `EDGE_EQ_2_4I2_1` (ARDBZYE.hl:2118).  DISCHARGED 2026-11-12 (k3edge-w1):
the mirrored `CJBDXXN_p21` instance at `p1 := i + 1` (backward edge: the
`ha12`/`hb12` slots evaluate the a/b table at `((i+1), (i+4))` via `csAdj`
split-ifs), conclusion `DIST_SYM`-flipped. -/
theorem EDGE_EQ_2_4I2_1_p33 (_hmn : main_nonlinear_terminal_v11) (v : ℕ → V3) (i j : ℕ)
    (hv : v ∈ MMsV39 scs4I2) (hd : scsDiag 4 i j) (h3a : 3 ≤ dist (v i) (v j))
    (h3b : 3 < dist (v (i + 1)) (v (j + 1))) :
    dist (v i) (v (i + 1)) = 2 := by
  have hbb : BBsV39 scs4I2 v := MMs_imp_BBs_p33 hv
  have hscs : isScsV39 scs4I2 := SCS_4I2_IS_SCS_p33
  have hgen : scsGeneric v := SCS_4I2_GENERIC_p33 v hv
  have hp : Periodic v 4 := by
    have hper := (MMs_imp_BBs_p33 hv).2.1
    rwa [K_SCS_4I2_p33] at hper
  have hvt : ∀ a b : ℕ, a % 4 = b % 4 → v a = v b := by
    intro a b hab
    have h := (BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb a b).mpr
    rw [K_SCS_4I2_p33] at h
    exact h hab
  have hia : ∀ p : ℕ, interiorAngle1 0 (Set.range fun k => (v k, v (k + 1))) (v p) =
      azim 0 (v p) (v (p + 1)) (v (p + 3)) := by
    intro p
    have hbr := BB_RHO_NODE_IVS_p26 scs4I2 4 v (v p) (Set.range v)
        (Set.range fun k => ({v k, v (k + 1)} : Set V3))
        (Set.range fun k => (v k, v (k + 1))) p K_SCS_4I2_p33 rfl rfl rfl rfl hscs
        (by norm_num) hbb
    obtain ⟨hrho, hivs⟩ := hbr
    show azim 0 (v p) (rhoNode1 (Set.range fun k => (v k, v (k + 1))) (v p))
        (ivsRhoNode1 (Set.range fun k => (v k, v (k + 1))) (v p)) = _
    rw [hrho, hivs]
    have hp31 : p + 4 - 1 = p + 3 := by omega
    rw [hp31]
  have h4r : ∀ x y : ℕ, psort 4 (x, y) =
      (if x % 4 ≤ y % 4 then (x % 4, y % 4) else (y % 4, x % 4)) := fun x y => rfl
  have hang1 : interiorAngle1 0 (Set.range fun k => (v k, v (k + 1))) (v (i + 1)) < Real.pi := by
    rw [hia (i + 1)]
    exact SCS_4I2_STRAIGHT_p33 _hmn v (i + 1) hv
  have hcase1 : interiorAngle1 0 (Set.range fun k => (v k, v (k + 1))) (v (i + 1 + 3)) < Real.pi := by
    rw [show i + 1 + 3 = i + 4 by omega, hp i, hia i]
    exact SCS_4I2_STRAIGHT_p33 _hmn v i hv
  have hv13 : 3 < dist (v (i + 1)) (v (i + 3)) := by
    have hd1 : scsDiag 4 (i + 1) (j + 1) := SCS_DIAG_ADD1_p33 i j hd
    have hd1' : scsDiag 4 (j + 1) (i + 1) :=
      ⟨fun h => hd1.1 h.symm, fun h => hd1.2.2 h.symm, fun h => hd1.2.1 h.symm⟩
    have hmod2 : (i + 1) % 4 = (j + 3) % 4 := EXPAND_DIAG_4_p33 (j + 1) (i + 1) hd1'
    have hkey : (i + 3) % 4 = (j + 1) % 4 := by omega
    have hvj1 : v (j + 1) = v (i + 3) := by
      have h := (BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb (j + 1) (i + 3)).mpr
      rw [K_SCS_4I2_p33] at h
      exact h hkey.symm
    rw [← hvj1]; exact h3b
  have ha : ∀ a' b' : ℕ, scsDiag 4 a' b' →
      psort 4 (a', b') ≠ psort 4 (i + 1 + 1, i + 1 + 3) →
      scs4I2.a a' b' < dist (v a') (v b') := by
    intro a' b' hd' hne'
    have hmod : b' % 4 = (a' + 2) % 4 := EXPAND_DIAG_4_p33 a' b' hd'
    have hclass : a' % 4 = i % 4 ∨ a' % 4 = (i + 1) % 4 ∨ a' % 4 = (i + 2) % 4 ∨
        a' % 4 = (i + 3) % 4 := by
      have h1 : a' % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have h2 : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
      omega
    have e1 : (i + 1 + 3) % 4 = i % 4 := by omega
    have e2 : (i + 1 + 1) % 4 = (i + 2) % 4 := by omega
    rcases hclass with h | h | h | h
    · exfalso
      apply hne'
      have hb2 : b' % 4 = (i + 2) % 4 := by rw [hmod]; omega
      rw [h4r a' b', h4r (i + 1 + 1) (i + 1 + 3), h, hb2, e2, e1]
      try (split_ifs <;> simp only [Prod.mk.injEq] <;> omega)
    · have ea : v a' = v (i + 1) := hvt a' (i + 1) h
      have eb : v b' = v (i + 3) := hvt b' (i + 3) (by rw [hmod]; omega)
      rw [a_diag_4I2_p33 a' b' hd', ea, eb]
      exact hv13
    · exfalso
      apply hne'
      have hb0 : b' % 4 = i % 4 := by rw [hmod]; omega
      rw [h4r a' b', h4r (i + 1 + 1) (i + 1 + 3), h, hb0, e2, e1]
      try (split_ifs <;> simp only [Prod.mk.injEq] <;> omega)
    · have ea : v a' = v (i + 3) := hvt a' (i + 3) h
      have eb : v b' = v (i + 1) := hvt b' (i + 1) (by rw [hmod]; omega)
      rw [a_diag_4I2_p33 a' b' hd', ea, eb, dist_comm]
      exact hv13
  have hb : ∀ a' b' : ℕ, scsDiag 4 a' b' → 4 * h0 < scs4I2.b a' b' := by
    intro a' b' hd'
    rw [b_diag_4I2_p33 a' b' hd']
    exact four_h0_lt_six_p20
  have ha12 : scs4I2.a (i + 1) (i + 1 + 3) = 2 := by
    simp only [scs4I2, mkUnadornedV39, csAdj]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
  have hb12 : scs4I2.b (i + 1) (i + 1 + 3) ≤ 2 * h0 := by
    simp only [scs4I2, mkUnadornedV39, csAdj]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
  have h := CJBDXXN_p21 _hmn scs4I2 (Set.range fun k => (v k, v (k + 1))) 4 (i + 1) v
    rfl hscs (K_SCS_4I2_p33.symm) (by norm_num) hv SCS_4I2_BASIC_p33 hgen
    (by
      rw [show i + 1 + 3 = i + 4 by omega, hp i, dist_comm]
      exact SCS_4I2_3_LE_A_p33 v hbb i (i + 2) (SCS_DIAG_4_ADD0_p33 i))
    ha hb hang1 (Or.inr hcase1) ha12 hb12
    (by
      rw [dist_comm]
      exact (EDGE_4I2_LE_2H0_p33 v hbb (i + 1)).2)
    (by
      rw [dist_comm]
      exact (EDGE_4I2_LE_2H0_p33 v hbb (i + 1)).1.trans two_h0_le_cstab_p20)
  rw [show i + 1 + 3 = i + 4 by omega, hp i, dist_comm] at h
  exact h
  -- DISCHARGES: NEEDS ARDBZYE.hl EDGE_EQ_2_4I2_1.

/-- HOL `EDGE_EQ_2_4I2_2` (ARDBZYE.hl:2235).  DISCHARGED 2026-11-12 (k3edge-w1):
`EDGE_EQ_2_4I2_1_p33` at the shifted diagonal pair `(i+2, i)`
(`SCS_DIAG_4_ADD0_p33` symmetry-flipped), distances `DIST_SYM`-transported
from `EXPAND_DIAG_4_DIST_p33`. -/
theorem EDGE_EQ_2_4I2_2_p33 (_hmn : main_nonlinear_terminal_v11) (v : ℕ → V3) (i j : ℕ)
    (hv : v ∈ MMsV39 scs4I2) (hd : scsDiag 4 i j) (h3a : 3 ≤ dist (v i) (v j))
    (h3b : 3 < dist (v (i + 1)) (v (j + 1))) :
    dist (v (i + 2)) (v (i + 3)) = 2 := by
  obtain ⟨h02, h13⟩ := EXPAND_DIAG_4_DIST_p33 _hmn v i j hv hd h3a h3b
  -- the shifted diagonal pair `(i + 2, i)`
  have hd2 : scsDiag 4 (i + 2) i := by
    have h := SCS_DIAG_4_ADD0_p33 i
    exact ⟨fun hh => h.1 hh.symm, fun hh => h.2.2 hh.symm, fun hh => h.2.1 hh.symm⟩
  have h3a' : 3 ≤ dist (v (i + 2)) (v i) := by
    rw [dist_comm]; exact h02
  have h3b' : 3 < dist (v (i + 2 + 1)) (v (i + 1)) := by
    rw [show i + 2 + 1 = i + 3 by omega, dist_comm]; exact h13
  have h := EDGE_EQ_2_4I2_1_p33 _hmn v (i + 2) i hv hd2 h3a' h3b'
  rwa [show i + 2 + 1 = i + 3 by omega] at h
  -- DISCHARGES: NEEDS ARDBZYE.hl EDGE_EQ_2_4I2_2.

/-- HOL `EDGE_EQ_2_4I2_3` (ARDBZYE.hl:2256).  DISCHARGED 2026-11-12 (k3edge-w1):
`EDGE_EQ_2_4I2_p33` at `(i+2, i)` + 4-periodicity (`v (i+4) = v i`) +
`DIST_SYM`. -/
theorem EDGE_EQ_2_4I2_3_p33 (_hmn : main_nonlinear_terminal_v11) (v : ℕ → V3) (i j : ℕ)
    (hv : v ∈ MMsV39 scs4I2) (hd : scsDiag 4 i j) (h3a : 3 ≤ dist (v i) (v j))
    (h3b : 3 < dist (v (i + 1)) (v (j + 1))) :
    dist (v i) (v (i + 3)) = 2 := by
  obtain ⟨h02, h13⟩ := EXPAND_DIAG_4_DIST_p33 _hmn v i j hv hd h3a h3b
  have hd2 : scsDiag 4 (i + 2) i := by
    have h := SCS_DIAG_4_ADD0_p33 i
    exact ⟨fun hh => h.1 hh.symm, fun hh => h.2.2 hh.symm, fun hh => h.2.1 hh.symm⟩
  have h3a' : 3 ≤ dist (v (i + 2)) (v i) := by
    rw [dist_comm]; exact h02
  have h3b' : 3 < dist (v (i + 2 + 1)) (v (i + 1)) := by
    rw [show i + 2 + 1 = i + 3 by omega, dist_comm]; exact h13
  have h := EDGE_EQ_2_4I2_p33 _hmn v (i + 2) i hv hd2 h3a' h3b'
  -- `h : dist (v (i + 2 + 1)) (v (i + 2 + 2)) = 2`; fold to `(i + 3, i)` by 4-periodicity
  have hp : Periodic v 4 := by
    have hper := (MMs_imp_BBs_p33 hv).2.1
    rwa [K_SCS_4I2_p33] at hper
  have e1 : i + 2 + 1 = i + 3 := by omega
  have e2 : i + 2 + 2 = i + 4 := by omega
  rw [e1, e2, hp i, dist_comm] at h
  exact h
  -- DISCHARGES: NEEDS ARDBZYE.hl EDGE_EQ_2_4I2_3.

/-- HOL `EDGE_EQ_2_4I2_ALL` (ARDBZYE.hl:2282).  DISCHARGED 2026-11-12
(k3edge-w1): the four residues `i, i+1, i+2, i+3` from the four EDGE
lemmas; arbitrary `i'` by mod-4 transport (`BB_VV_FUN_EQ_p26`). -/
theorem EDGE_EQ_2_4I2_ALL_p33 (_hmn : main_nonlinear_terminal_v11) (v : ℕ → V3) (i j : ℕ)
    (hv : v ∈ MMsV39 scs4I2) (hd : scsDiag 4 i j) (h3a : 3 ≤ dist (v i) (v j))
    (h3b : 3 < dist (v (i + 1)) (v (j + 1))) :
    ∀ i', dist (v i') (v (i' + 1)) = 2 := by
  have he1 : dist (v i) (v (i + 1)) = 2 := EDGE_EQ_2_4I2_1_p33 _hmn v i j hv hd h3a h3b
  have he2 : dist (v (i + 1)) (v (i + 2)) = 2 := EDGE_EQ_2_4I2_p33 _hmn v i j hv hd h3a h3b
  have hd2 : scsDiag 4 (i + 2) i := by
    have h := SCS_DIAG_4_ADD0_p33 i
    exact ⟨fun hh => h.1 hh.symm, fun hh => h.2.2 hh.symm, fun hh => h.2.1 hh.symm⟩
  have h3a' : 3 ≤ dist (v (i + 2)) (v i) := by
    rw [dist_comm]
    exact (EXPAND_DIAG_4_DIST_p33 _hmn v i j hv hd h3a h3b).1
  have h3b' : 3 < dist (v (i + 2 + 1)) (v (i + 1)) := by
    rw [show i + 2 + 1 = i + 3 by omega, dist_comm]
    exact (EXPAND_DIAG_4_DIST_p33 _hmn v i j hv hd h3a h3b).2
  have he3 : dist (v (i + 2)) (v (i + 3)) = 2 := by
    have h := EDGE_EQ_2_4I2_1_p33 _hmn v (i + 2) i hv hd2 h3a' h3b'
    rwa [show i + 2 + 1 = i + 3 by omega] at h
  have he4 : dist (v i) (v (i + 3)) = 2 := by
    have h := EDGE_EQ_2_4I2_p33 _hmn v (i + 2) i hv hd2 h3a' h3b'
    have hp : Periodic v 4 := by
      have hper := (MMs_imp_BBs_p33 hv).2.1
      rwa [K_SCS_4I2_p33] at hper
    rw [show i + 2 + 1 = i + 3 by omega, show i + 2 + 2 = i + 4 by omega, hp i,
      dist_comm] at h
    exact h
  -- the four edges at residues `i, i+1, i+2, i+3`
  intro i'
  have hbb : BBsV39 scs4I2 v := MMs_imp_BBs_p33 hv
  have hscs : isScsV39 scs4I2 := SCS_4I2_IS_SCS_p33
  -- generic transport: `v a = v b` from a mod-4 equality
  have hvt : ∀ a b : ℕ, a % 4 = b % 4 → v a = v b := by
    intro a b hab
    have h := (BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb a b).mpr
    rw [K_SCS_4I2_p33] at h
    exact h hab
  have hcases : i' % 4 = (i + 0) % 4 ∨ i' % 4 = (i + 1) % 4 ∨
      i' % 4 = (i + 2) % 4 ∨ i' % 4 = (i + 3) % 4 := by
    have h1 : i' % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h2 : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    omega
  rcases hcases with h0 | h1 | h2 | h3
  · have e0 : v i' = v i := hvt i' (i + 0) h0
    have e1 : v (i' + 1) = v (i + 1) := hvt (i' + 1) (i + 1) (by omega)
    rw [e0, e1]; exact he1
  · have e0 : v i' = v (i + 1) := hvt i' (i + 1) h1
    have e1 : v (i' + 1) = v (i + 2) := hvt (i' + 1) (i + 2) (by omega)
    rw [e0, e1]; exact he2
  · have e0 : v i' = v (i + 2) := hvt i' (i + 2) h2
    have e1 : v (i' + 1) = v (i + 3) := hvt (i' + 1) (i + 3) (by omega)
    rw [e0, e1]; exact he3
  · have e0 : v i' = v (i + 3) := hvt i' (i + 3) h3
    have e1 : v (i' + 1) = v (i + 4) := hvt (i' + 1) (i + 4) (by omega)
    have hp : Periodic v 4 := by
      have hper := (MMs_imp_BBs_p33 hv).2.1
      rwa [K_SCS_4I2_p33] at hper
    rw [e0, e1, hp i, dist_comm]
    exact he4

  -- DISCHARGES: NEEDS ARDBZYE.hl EDGE_EQ_2_4I2_ALL.

/-- HOL `MM_4I2_IMP_4T2_4T1` (ARDBZYE.hl:2339).  DISCHARGED 2026-11-12
(k3edge-w1): `ASSUME_MIN_DIAG_p33` reduction, then the
`dist (v (i+1)) (v (j+1)) = 3 ∨ 3 < …` split — the `= 3` branch closes
through `DIST_DIAG_2_CASES_EQ_3_p33` (all diagonals `= 3`) into a direct
`BBsV39 scs4T2` four-cell walk and `XWNHLMD_MM_p33`; the `3 <` branch rides
`EDGE_EQ_2_4I2_ALL_p33` (all edges `= 2`) into `BBsV39 scs4T1` and
`XWNHLMD_MM_p33`. -/
theorem MM_4I2_IMP_4T2_4T1_p33 (_hmn : main_nonlinear_terminal_v11) (v : ℕ → V3)
    (i j : ℕ) (hv : v ∈ MMsV39 scs4I2) (hd : scsDiag 4 i j)
    (hc : dist (v i) (v j) ≤ cstab) :
    MMsV39 scs4T1 ≠ ∅ ∨ MMsV39 scs4T2 ≠ ∅ := by
  -- shared 4-periodicity and transports
  have hbb : BBsV39 scs4I2 v := MMs_imp_BBs_p33 hv
  have hscs : isScsV39 scs4I2 := SCS_4I2_IS_SCS_p33
  have hp : Periodic v 4 := by
    have hper := (MMs_imp_BBs_p33 hv).2.1
    rwa [K_SCS_4I2_p33] at hper
  have hvt : ∀ a b : ℕ, a % 4 = b % 4 → v a = v b := by
    intro a b hab
    have h := (BB_VV_FUN_EQ_p26 scs4I2 v hscs hbb a b).mpr
    rw [K_SCS_4I2_p33] at h
    exact h hab
  have per4 : ∀ n : ℕ, v n = v (n % 4) := by
    intro n
    have key : ∀ m : ℕ, v (n % 4 + 4 * m) = v (n % 4) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        have he : n % 4 + 4 * (k + 1) = (n % 4 + 4 * k) + 4 := by omega
        rw [he, hp (n % 4 + 4 * k)]
        exact ih
    have h := key (n / 4)
    rwa [Nat.mod_add_div n 4] at h
  have ered : ∀ n r : ℕ, n % 4 = r → v n = v r := fun n r hr => by
    rw [per4 n, hr]
  -- reduce to the min-diagonal instance (HOL `ASSUME_MIN_DIAG`)
  refine ASSUME_MIN_DIAG_p33 v ?_ i j hv hd hc
  intro i' j' hv' hd' hc' hmin
  have hbb' : BBsV39 scs4I2 v := MMs_imp_BBs_p33 hv'
  -- the two diagonal lower bounds
  have h3a' : 3 ≤ dist (v i') (v j') := SCS_4I2_3_LE_A_p33 v hbb' i' j' hd'
  have h3b' : 3 ≤ dist (v (i' + 1)) (v (j' + 1)) :=
    SCS_4I2_3_LE_A_p33 v hbb' (i' + 1) (j' + 1) (SCS_DIAG_ADD1_p33 i' j' hd')
  rcases eq_or_lt_of_le h3b' with heq3 | hlt3
  · -- case `dist (v (i' + 1)) (v (j' + 1)) = 3`: all diagonals equal 3, target 4T2
    have hdij : dist (v i') (v j') = 3 :=
      le_antisymm (hmin.trans (le_of_eq heq3.symm)) h3a'
    obtain ⟨hd02, hd13⟩ := DIST_DIAG_2_CASES_EQ_3_p33 v i' j' hv' hd' hdij heq3.symm
    have hpd : ∀ a b : ℕ, scsDiag 4 a b → dist (v a) (v b) = 3 := by
      intro a b hdab
      rcases diag_pair_cases_p33 a b hdab with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rw [ered a 0 r1, ered b 2 r2]; exact hd02
      · rw [ered a 1 r1, ered b 3 r2]; exact hd13
      · rw [ered a 2 r1, ered b 0 r2, dist_comm]; exact hd02
      · rw [ered a 3 r1, ered b 1 r2, dist_comm]; exact hd13
    have hbb42 : BBsV39 scs4T2 v := by
      refine ⟨hbb'.1, ?_, ?_, ?_⟩
      · rw [K_SCS_4T2_p33]; exact hbb'.2.1
      · intro a b
        simp only [scs4T2, mkUnadornedV39, csAdj]
        split_ifs with h0 h1
        · refine ⟨dist_nonneg, ?_⟩
          have e : v a = v b := hvt a b h0
          rw [e, dist_self]
        · rcases h1 with h1 | h1
          · refine ⟨?_, ?_⟩
            · have e : v b = v (a + 1) := hvt b (a + 1) h1
              rw [e]
              exact (EDGE_4I2_LE_2H0_p33 v hbb' a).2
            · have e : v b = v (a + 1) := hvt b (a + 1) h1
              rw [e]
              exact (EDGE_4I2_LE_2H0_p33 v hbb' a).1
          · refine ⟨?_, ?_⟩
            · have e : v a = v (b + 1) := hvt a (b + 1) h1.symm
              rw [e, dist_comm]
              exact (EDGE_4I2_LE_2H0_p33 v hbb' b).2
            · have e : v a = v (b + 1) := hvt a (b + 1) h1.symm
              rw [e, dist_comm]
              exact (EDGE_4I2_LE_2H0_p33 v hbb' b).1
        · have hdab : scsDiag 4 a b :=
            ⟨h0, fun hh => h1 (Or.inl hh.symm), fun hh => h1 (Or.inr hh.symm)⟩
          refine ⟨?_, ?_⟩
          · have h2 := (hbb'.2.2.1 a b).1
            rw [a_diag_4I2_p33 a b hdab] at h2
            exact h2
          · have h2 := hpd a b hdab
            rw [h2]
      · rw [K_SCS_4T2_p33]; exact hbb'.2.2.2
    exact Or.inr (XWNHLMD_MM_p33 scs4I2 scs4T2 v hscs SCS_4T2_IS_SCS_p33
      SCS_4I2_BASIC_p33 SCS_4T2_BASIC_p33 (by rw [K_SCS_4I2_p33, K_SCS_4T2_p33]) hv'
      hbb42 (le_refl _))
  · -- case `3 < dist (v (i' + 1)) (v (j' + 1))`: all edges equal 2, target 4T1
    have hall : ∀ i', dist (v i') (v (i' + 1)) = 2 :=
      EDGE_EQ_2_4I2_ALL_p33 _hmn v i' j' hv' hd' h3a' hlt3
    have hbb41 : BBsV39 scs4T1 v := by
      refine ⟨hbb'.1, ?_, ?_, ?_⟩
      · rw [K_SCS_4T1_p33]; exact hbb'.2.1
      · intro a b
        simp only [scs4T1, mkUnadornedV39, csAdj]
        split_ifs with h0 h1
        · refine ⟨dist_nonneg, ?_⟩
          have e : v a = v b := hvt a b h0
          rw [e, dist_self]
        · rcases h1 with h1 | h1
          · refine ⟨?_, ?_⟩
            · have e : v b = v (a + 1) := hvt b (a + 1) h1
              rw [e]
              exact le_of_eq (hall a).symm
            · have e : v b = v (a + 1) := hvt b (a + 1) h1
              rw [e]
              exact le_of_eq (hall a)
          · refine ⟨?_, ?_⟩
            · have e : v a = v (b + 1) := hvt a (b + 1) h1.symm
              rw [e, dist_comm]
              exact le_of_eq (hall b).symm
            · have e : v a = v (b + 1) := hvt a (b + 1) h1.symm
              rw [e, dist_comm]
              exact le_of_eq (hall b)
        · have hdab : scsDiag 4 a b :=
            ⟨h0, fun hh => h1 (Or.inl hh.symm), fun hh => h1 (Or.inr hh.symm)⟩
          refine ⟨?_, ?_⟩
          · have h2 := (hbb'.2.2.1 a b).1
            rw [a_diag_4I2_p33 a b hdab] at h2
            exact h2
          · have h2 := (hbb'.2.2.1 a b).2
            rw [b_diag_4I2_p33 a b hdab] at h2
            exact h2
      · rw [K_SCS_4T1_p33]; exact hbb'.2.2.2
    exact Or.inl (XWNHLMD_MM_p33 scs4I2 scs4T1 v hscs SCS_4T1_IS_SCS_p33
      SCS_4I2_BASIC_p33 SCS_4T1_BASIC_p33 (by rw [K_SCS_4I2_p33, K_SCS_4T1_p33]) hv'
      hbb41 (le_refl _))

  -- DISCHARGES: NEEDS ARDBZYE.hl MM_4I2_IMP_4T2_4T1.

/-- HOL `ARDBZYE` (ARDBZYE.hl:2514), the master `4I2` arrow.  DISCHARGED
2026-10-28 (la33-w2): the definition-level assembly over the two frozen
NEEDS leaves (`SCS_4I2_IMP_SCS_4T1_p33` in the all-diags-open branch,
`MM_4I2_IMP_4T2_4T1_p33` in the diag-closed branch); the `isScs` half is
the `SCS_4T1/4T2_IS_SCS_p33` bank.  sorryAx standing via `_hmn` (口径 B)
and the leaves. -/
theorem ARDBZYE_p33 (_hmn : main_nonlinear_terminal_v11) :
    scsArrowV39 {scs4I2} {scs4T1, scs4T2} := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases Set.mem_insert_iff.mp ht with h | h
    · subst h; exact SCS_4T1_IS_SCS_p33
    · rw [Set.mem_singleton_iff] at h; subst h; exact SCS_4T2_IS_SCS_p33
  · by_cases hex : (MMsV39 scs4I2).Nonempty
    · obtain ⟨v, hv⟩ := hex
      by_cases hopen : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)
      · exact Or.inr ⟨scs4T1, Set.mem_insert_iff.mpr (Or.inl rfl),
          SCS_4I2_IMP_SCS_4T1_p33 _hmn v hv hopen⟩
      · push_neg at hopen
        obtain ⟨i, j, hd, hc⟩ := hopen
        rcases MM_4I2_IMP_4T2_4T1_p33 _hmn v i j hv hd hc with h1 | h1
        · exact Or.inr ⟨scs4T1, Set.mem_insert_iff.mpr (Or.inl rfl), h1⟩
        · exact Or.inr ⟨scs4T2, Set.mem_insert_iff.mpr (Or.inr rfl), h1⟩
    · refine Or.inl (fun s hs => ?_)
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact Set.not_nonempty_iff_eq_empty.mp hex
  -- DISCHARGES: NEEDS ARDBZYE.hl ARDBZYE (2026-10-28, la33-w2: assembly over
  -- the two frozen leaves; farm gap list in the lane DELIVERY).

/-- HOL `SCS_4I1_IMP_SCS_4I2` (ARDBZYE.hl:2575).  DISCHARGED 2026-11-13
(la33keys-w1): `BBsV39 scs4I2 v` reconstruction — the b-row is shared, the
diagonal `a`-row upgrades from `2*h0` to `3` by the open-diagonal hypothesis —
then `XWNHLMD_MM_p33` (`d = 0.206 ≤ 0.467`). -/
theorem SCS_4I1_IMP_SCS_4I2_p33 (_hmn : main_nonlinear_terminal_v11) (v : ℕ → V3)
    (hv : v ∈ MMsV39 scs4I1)
    (hdiag : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) :
    MMsV39 scs4I2 ≠ ∅ := by
  have hBB : BBsV39 scs4I1 v := MMs_imp_BBs_p33 hv
  have hfan : ConvexLocalFan (Set.range v) (Set.range fun i => ({v i, v (i + 1)} : Set V3))
      (Set.range fun i => (v i, v (i + 1))) :=
    (hBB.2.2.2).resolve_left (by rw [K_SCS_4I1_p33]; norm_num)
  have hBB' : BBsV39 scs4I2 v := by
    refine ⟨hBB.1, ?_, ?_, Or.inr hfan⟩
    · simpa [K_SCS_4I1_p33, K_SCS_4I2_p33] using hBB.2.1
    · intro i j
      constructor
      · by_cases hsame : i % 4 = j % 4
        · simp only [scs4I2, mkUnadornedV39, csAdj, if_pos hsame]
          exact dist_nonneg
        · by_cases hadj : j % 4 = (i + 1) % 4 ∨ (j + 1) % 4 = i % 4
          · have h1 := (hBB.2.2.1 i j).1
            simp only [scs4I1, mkUnadornedV39, csAdj, if_neg hsame, if_pos hadj] at h1
            simpa only [scs4I2, mkUnadornedV39, csAdj, if_neg hsame, if_pos hadj] using h1
          · have hd : scsDiag 4 i j :=
              ⟨hsame, fun hh => hadj (Or.inl hh.symm), fun hh => hadj (Or.inr hh.symm)⟩
            have hc := hdiag i j hd
            simp only [scs4I2, mkUnadornedV39, csAdj, if_neg hsame, if_neg hadj]
            have h3 : (3 : ℝ) ≤ dist (v i) (v j) := by
              rw [cstab] at hc; linarith
            exact h3
      · simpa only [scs4I1, scs4I2, mkUnadornedV39] using (hBB.2.2.1 i j).2
  exact XWNHLMD_MM_p33 scs4I1 scs4I2 v SCS_4I1_IS_SCS_p33 SCS_4I2_IS_SCS_p33
    SCS_4I1_BASIC_p33 SCS_4I2_BASIC_p33 (by simp [K_SCS_4I1_p33, K_SCS_4I2_p33]) hv hBB'
    (by norm_num [scs4I1, scs4I2, mkUnadornedV39, dTame])
  -- DISCHARGED (2026-11-13, lane la33keys-w1): HOL ARDBZYE.hl:2575 — the
  -- 4I1 b-table equals 4I2's, and the only `a`-row gap (diagonal
  -- `2*h0` vs `3`) is supplied by the open-diagonal hypothesis
  -- (`cstab = 3.01`); `XWNHLMD_MM` upgrades with `d = d_tame 4 ≤ 0.467`.
  -- No new sorry; axioms = standard three.

/-- HOL `SCS_4I1_STAB_DIAG` (ARDBZYE.hl:2642). -/
theorem SCS_4I1_STAB_DIAG_p33 (v : ℕ → V3) (i j : ℕ) (hbb : BBsV39 scs4I1 v)
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    BBsV39 (scsStabDiagV39 scs4I1 i j) v :=
  BB_STAN_p33 scs4I1 SCS_4I1_IS_SCS_p33 v i j hbb hc

/-- HOL `STAB_4I1_SCS` (ARDBZYE.hl:2679). -/
theorem STAB_4I1_SCS_p33 (i j : ℕ) (h : scsDiag scs4I1.k i j) :
    isScsV39 (scsStabDiagV39 scs4I1 i j) ∧ scsBasicV39 (scsStabDiagV39 scs4I1 i j) :=
  STAB_SCS_p33 scs4I1 SCS_4I1_IS_SCS_p33 SCS_4I1_BASIC_p33 K_SCS_4I1_p33
    (fun i' j' hd => by rw [a_diag_4I1_p33 i' j' hd]; exact two_h0_le_cstab_p20) i j
    (show scsDiag 4 i j from h)

/-- HOL `MM_4I1_IMP_STAB_4I1` (ARDBZYE.hl:2689). -/
theorem MM_4I1_IMP_STAB_4I1_p33 {v : ℕ → V3} (i j : ℕ) (hv : v ∈ MMsV39 scs4I1)
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    MMsV39 (scsStabDiagV39 scs4I1 i j) ≠ ∅ :=
  MM_STAN_p33 scs4I1 SCS_4I1_IS_SCS_p33 SCS_4I1_BASIC_p33 i j
    (show scsDiag scs4I1.k i j from hd) (STAB_4I1_SCS_p33 i j hd) hv hc

/-- HOL `SCS_4I1_ARROW_SCS_4I2_STAB_4I1` (ARDBZYE.hl:2707).  DISCHARGED
2026-10-28 (la33-w2): the definition-level assembly — the `isScs` half via
`SCS_4I2_IS_SCS_p33`/`STAB_4I1_SCS_p33`, the empty branch, the all-diags-open
branch over the frozen leaf `SCS_4I1_IMP_SCS_4I2_p33`, and the diag-closed
branch via the discharged `MM_4I1_IMP_STAB_4I1_p33`.  sorryAx standing via
`_hmn` (口径 B) and the leaf. -/
theorem SCS_4I1_ARROW_SCS_4I2_STAB_4I1_p33 (_hmn : main_nonlinear_terminal_v11) :
    scsArrowV39 {scs4I1}
      ({scs4I2} ∪ {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4I1 i j}) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases Set.mem_union _ _ _ |>.mp ht with h | h
    · rw [Set.mem_singleton_iff] at h; subst h; exact SCS_4I2_IS_SCS_p33
    · rw [Set.mem_setOf_eq] at h
      obtain ⟨i, j, hd, rfl⟩ := h
      exact (STAB_4I1_SCS_p33 i j (show scsDiag scs4I1.k i j from hd)).1
  · by_cases hex : (MMsV39 scs4I1).Nonempty
    · obtain ⟨v, hv⟩ := hex
      by_cases hopen : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)
      · exact Or.inr ⟨scs4I2, Set.mem_union_left _ (Set.mem_singleton_iff.mpr rfl),
          SCS_4I1_IMP_SCS_4I2_p33 _hmn v hv hopen⟩
      · push_neg at hopen
        obtain ⟨i, j, hd, hc⟩ := hopen
        have hne := MM_4I1_IMP_STAB_4I1_p33 i j hv hd hc
        refine Or.inr ⟨scsStabDiagV39 scs4I1 i j, ?_, hne⟩
        refine Set.mem_union_right _ ⟨i, j, hd, ?_⟩
        rfl
    · refine Or.inl (fun s hs => ?_)
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact Set.not_nonempty_iff_eq_empty.mp hex
  -- DISCHARGES: NEEDS ARDBZYE.hl SCS_4I1_ARROW_SCS_4I2_STAB_4I1 (2026-10-28,
  -- la33-w2: assembly over the frozen all-open leaf; farm gap list in lane DELIVERY).

/-- HOL `SET_STAB_4I1` (ARDBZYE.hl:2768). -/
theorem SET_STAB_4I1_p33 :
    {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4I1 i j} =
      {x | ∃ i j, scsDiag 4 (i % 4) (j % 4) ∧
        x = scsStabDiagV39 scs4I1 (i % 4) (j % 4)} :=
  SET_STAB_GEN4_p33 scs4I1 SCS_4I1_IS_SCS_p33 K_SCS_4I1_p33

/-- HOL `EXPAND_STAB_DIAG_4` (ARDBZYE.hl:2796). -/
theorem EXPAND_STAB_DIAG_4_p33 (s : ScsV39) (hs : isScsV39 s) (hk : s.k = 4) :
    {x | ∃ i j, j % 4 = (i % 4 + 2) % 4 ∧ x = scsStabDiagV39 s (i % 4) (j % 4)} =
      {x | ∃ i, i < 4 ∧ x = scsStabDiagV39 s (i + 2) i} :=
  EXPAND_STAB_DIAG_GEN4_p33 s hs hk

/-- HOL `EXPAND_STAB_DIAG_4I1` (ARDBZYE.hl:2818). -/
theorem EXPAND_STAB_DIAG_4I1_p33 :
    {x | ∃ i j, j % 4 = (i % 4 + 2) % 4 ∧ x = scsStabDiagV39 scs4I1 (i % 4) (j % 4)} =
      {x | ∃ i, i < 4 ∧ x = scsStabDiagV39 scs4I1 (i + 2) i} :=
  EXPAND_STAB_DIAG_4_p33 scs4I1 SCS_4I1_IS_SCS_p33 K_SCS_4I1_p33

/-- HOL `h0_EQ_B_SCS_4I1` (ARDBZYE.hl:2826). -/
theorem h0_EQ_B_SCS_4I1_p33 :
    (∀ i j, scsDiag 4 i j → scs4I1.b i j = 6) ∧
      (∀ i j, scsDiag 4 i j → scs4I1.a i j = 2 * h0) := by
  constructor <;> intro i j hd
  · rw [b_diag_4I1_p33 i j hd]
  · rw [a_diag_4I1_p33 i j hd]

/-! ### The `stab 4I1` diag-class chain (`EQ_DIAG_STAB_4I1*`)

The two diagonal stabilisations of `4I1` are prop-equation re-indexings of
one another: `pe (stab 4I1 1 3) 1 = stab 4I1 0 2` (the `(1,3)` override
class shifts to `(2,0) = (0,2)` and the csAdj tables are rotation
invariant), so the `(1,3)`-class systems arrow to the `(0,2)` class via
`YXIONXL3`. -/

/-- HOL `SCS_DIAG_SCS_4I1_02` (AUEAHEH.hl:101).  HOISTED above the
stab-class chain (moved verbatim from its Section A source position). -/
theorem SCS_DIAG_SCS_4I1_02_p33 : scsDiag scs4I1.k 0 2 := by
  rw [K_SCS_4I1_p33]; unfold scsDiag; decide

/-- The `(1,3)` diag pair of `4I1` (needed by the stab-class chain; the
AUEAHEH source lists the `_02` twin only). -/
theorem SCS_DIAG_SCS_4I1_13_p33 : scsDiag scs4I1.k 1 3 := by
  rw [K_SCS_4I1_p33]; unfold scsDiag; decide

/-- `psort 4` classes shift with the index. -/
private theorem psort_shift_p33 (i j : ℕ) :
    psort 4 (1, 3) = psort 4 (1 + i, 1 + j) ↔ psort 4 (0, 2) = psort 4 (i, j) := by
  have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
  have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
  have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
  simp only [psort, e1, e2]
  interval_cases i % 4 <;> interval_cases j % 4 <;> simp <;> decide

private theorem psort_ne_p33 : psort 4 (0, 2) ≠ psort 4 (1, 3) := by
  decide

/-- The `csAdj 4` tables are invariant under the index rotation `+1`. -/
private theorem csAdj_rot_p33 (a1 a2 : ℝ) (i j : ℕ) :
    csAdj 4 a1 a2 (1 + i) (1 + j) = csAdj 4 a1 a2 i j := by
  simp only [csAdj]
  have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
  have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
  have e3 : (1 + i + 1) % 4 = (i % 4 + 1 + 1) % 4 := by omega
  have e4 : (1 + j + 1) % 4 = (j % 4 + 1 + 1) % 4 := by omega
  have e5 : (i + 1) % 4 = (i % 4 + 1) % 4 := by omega
  have e6 : (j + 1) % 4 = (j % 4 + 1) % 4 := by omega
  rw [e1, e2, e3, e4, e5, e6]
  have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
  have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
  interval_cases i % 4 <;> interval_cases j % 4 <;> simp

/-- The `(1,3)` diagonal stabilisation of `4I1` re-indexed by `1` is the
`(0,2)` one. -/
private theorem STAB_PE_ROT_p33 :
    scsPropEquV39 (scsStabDiagV39 scs4I1 1 3) 1 = scsStabDiagV39 scs4I1 0 2 := by
  have hb1 : scsBasicV39 (scsPropEquV39 (scsStabDiagV39 scs4I1 1 3) 1) :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  have hb2 : scsBasicV39 (scsStabDiagV39 scs4I1 0 2) :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  refine scs_inj _ _ hb1 hb2 rfl rfl ?_ ?_
  · funext i j
    simp only [scsPropEquV39, scsStabDiagV39, scs4I1, mkUnadornedV39, csAdj]
    exact csAdj_rot_p33 2 (2 * h0) i j
  · funext i j
    simp only [scsPropEquV39, scsStabDiagV39, scs4I1, mkUnadornedV39]
    show (if psort 4 (1, 3) = psort 4 (1 + i, 1 + j) then cstab
        else csAdj 4 (2 * h0) 6 (1 + i) (1 + j)) =
      (if psort 4 (0, 2) = psort 4 (i, j) then cstab else csAdj 4 (2 * h0) 6 i j)
    by_cases hps : psort 4 (0, 2) = psort 4 (i, j)
    · rw [if_pos ((psort_shift_p33 i j).mpr hps), if_pos hps]
    · rw [if_neg (fun hc => hps ((psort_shift_p33 i j).mp hc)), if_neg hps]
      exact csAdj_rot_p33 (2 * h0) 6 i j

/-- HOL `EQ_DIAG_STAB_4I1_02` (ARDBZYE.hl:2835).  DISCHARGED 2026-09-20:
even residues give the same stabilisation (`STAB_MOD`/`STAB_SYM`); odd
residues give the `(1,3)` class, which re-indexes onto `(0,2)` via
`STAB_PE_ROT_p33` + `YXIONXL3_p33`. -/
theorem EQ_DIAG_STAB_4I1_02_p33 (i : ℕ) :
    scsArrowV39 {scsStabDiagV39 scs4I1 (i + 2) i} {scsStabDiagV39 scs4I1 0 2} := by
  have his02 : isScsV39 (scsStabDiagV39 scs4I1 0 2) :=
    (STAB_4I1_SCS_p33 0 2 SCS_DIAG_SCS_4I1_02_p33).1
  have his13 : isScsV39 (scsStabDiagV39 scs4I1 1 3) :=
    (STAB_4I1_SCS_p33 1 3 SCS_DIAG_SCS_4I1_13_p33).1
  have harrow : scsArrowV39 {scsStabDiagV39 scs4I1 1 3}
      {scsStabDiagV39 scs4I1 0 2} := by
    have h := YXIONXL3_p33 (scsStabDiagV39 scs4I1 1 3) 1 his13
    rw [STAB_PE_ROT_p33] at h
    exact h
  have hmod : scsStabDiagV39 scs4I1 ((i + 2) % 4) (i % 4) =
      scsStabDiagV39 scs4I1 (i + 2) i :=
    STAB_MOD4_p33 scs4I1 SCS_4I1_IS_SCS_p33 K_SCS_4I1_p33 (i + 2) i
  have h3 : (i + 2) % 4 = (i % 4 + 2) % 4 := by omega
  have h4 : i % 4 < 4 := Nat.mod_lt i (by omega)
  rw [← hmod, h3]
  interval_cases i % 4 <;> simp only [Nat.reduceAdd, Nat.reduceMod]
  · rw [STAB_SYM scs4I1 2 0]
    exact REFL_SING_p33 _ his02
  · rw [STAB_SYM scs4I1 3 1]
    exact harrow
  · exact REFL_SING_p33 _ his02
  · exact harrow

/-- HOL `SET_EQ_DIAG_STAB_4I1_02` (ARDBZYE.hl:2860).  DISCHARGED 2026-09-20:
the four residues collapse onto `{stab 0 2, stab 1 3}` pointwise
(`STAB_SYM`/`STAB_MOD`), then `EQ_DIAG_STAB_4I1_02_p33`. -/
theorem SET_EQ_DIAG_STAB_4I1_02_p33 :
    scsArrowV39 {x | ∃ i, i < 4 ∧ x = scsStabDiagV39 scs4I1 (i + 2) i}
      {scsStabDiagV39 scs4I1 0 2} := by
  have his02 : isScsV39 (scsStabDiagV39 scs4I1 0 2) :=
    (STAB_4I1_SCS_p33 0 2 SCS_DIAG_SCS_4I1_02_p33).1
  have his13 : isScsV39 (scsStabDiagV39 scs4I1 1 3) :=
    (STAB_4I1_SCS_p33 1 3 SCS_DIAG_SCS_4I1_13_p33).1
  have harrow : scsArrowV39 {scsStabDiagV39 scs4I1 1 3}
      {scsStabDiagV39 scs4I1 0 2} := by
    have h := YXIONXL3_p33 (scsStabDiagV39 scs4I1 1 3) 1 his13
    rw [STAB_PE_ROT_p33] at h
    exact h
  refine FZIOTEF_TRANS _ _ _
    (FZIOTEF_SUBSET_p33 _ {scsStabDiagV39 scs4I1 0 2, scsStabDiagV39 scs4I1 1 3} ?_ ?_) ?_
  · intro t ht
    rw [Set.mem_setOf_eq] at ht
    obtain ⟨m, hm, rfl⟩ := ht
    interval_cases m
    · rw [Set.mem_insert_iff]
      exact Or.inl (STAB_SYM scs4I1 2 0)
    · rw [Set.mem_insert_iff]
      exact Or.inr (Set.mem_singleton_iff.mpr (STAB_SYM scs4I1 3 1))
    · rw [Set.mem_insert_iff]
      exact Or.inl (STAB_MOD4_p33 scs4I1 SCS_4I1_IS_SCS_p33 K_SCS_4I1_p33 4 2).symm
    · rw [Set.mem_insert_iff]
      exact Or.inr (Set.mem_singleton_iff.mpr
        (STAB_MOD4_p33 scs4I1 SCS_4I1_IS_SCS_p33 K_SCS_4I1_p33 5 3).symm)
  · intro t ht
    rcases Set.mem_insert_iff.mp ht with h | h
    · subst h; exact (STAB_4I1_SCS_p33 0 2 SCS_DIAG_SCS_4I1_02_p33).1
    · rw [Set.mem_singleton_iff] at h; subst h
      exact (STAB_4I1_SCS_p33 1 3 SCS_DIAG_SCS_4I1_13_p33).1
  · exact FZIOTEF_BOTH_p33 {scsStabDiagV39 scs4I1 0 2} {scsStabDiagV39 scs4I1 1 3}
      {scsStabDiagV39 scs4I1 0 2} (REFL_SING_p33 _ his02) harrow
      (fun t ht => by rw [Set.mem_singleton_iff] at ht; subst ht; exact his02)

/-- HOL `SET_EQ_DIAG_STAB_4I1` (ARDBZYE.hl:2875).  DISCHARGED 2026-09-20:
`SET_EQ_DIAG_STAB_GEN4_p33` onto the two classes, then `REFL` on `(0,2)` and
`EQ_DIAG_STAB_4I1_02_p33`'s `(1,3)`-class arrow. -/
theorem SET_EQ_DIAG_STAB_4I1_p33 :
    scsArrowV39 {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4I1 i j}
      {scsStabDiagV39 scs4I1 0 2} := by
  have his02 : isScsV39 (scsStabDiagV39 scs4I1 0 2) :=
    (STAB_4I1_SCS_p33 0 2 SCS_DIAG_SCS_4I1_02_p33).1
  have his13 : isScsV39 (scsStabDiagV39 scs4I1 1 3) :=
    (STAB_4I1_SCS_p33 1 3 SCS_DIAG_SCS_4I1_13_p33).1
  have harrow : scsArrowV39 {scsStabDiagV39 scs4I1 1 3}
      {scsStabDiagV39 scs4I1 0 2} := by
    have h := YXIONXL3_p33 (scsStabDiagV39 scs4I1 1 3) 1 his13
    rw [STAB_PE_ROT_p33] at h
    exact h
  refine FZIOTEF_TRANS _ _ _
    (SET_EQ_DIAG_STAB_GEN4_p33 scs4I1 SCS_4I1_IS_SCS_p33 SCS_4I1_BASIC_p33
      K_SCS_4I1_p33
      (fun i' j' hd => by rw [a_diag_4I1_p33 i' j' hd]; exact two_h0_le_cstab_p20))
    ?_
  exact FZIOTEF_BOTH_p33 {scsStabDiagV39 scs4I1 0 2} {scsStabDiagV39 scs4I1 1 3}
    {scsStabDiagV39 scs4I1 0 2} (REFL_SING_p33 _ his02) harrow
    (fun t ht => by
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact his02)

/-- HOL `FYSSVEV` (ARDBZYE.hl:2881).  DISCHARGED 2026-10-28 (la33-w2): the
HOL `FZIOTEF_TRANS` route through `{scs4I2} ∪ {stab-diag class}` — first leg
`SCS_4I1_ARROW_SCS_4I2_STAB_4I1_p33`, second leg `FZIOTEF_BOTH` of the
`scs4I2` singleton pad and `SET_EQ_DIAG_STAB_4I1_p33`.  sorryAx standing via
`_hmn` (口径 B) and the arrow's leaf. -/
theorem FYSSVEV_p33 (_hmn : main_nonlinear_terminal_v11) :
    scsArrowV39 {scs4I1} {scs4I2, scsStabDiagV39 scs4I1 0 2} := by
  have hisT : ∀ t ∈ ({scs4I2, scsStabDiagV39 scs4I1 0 2} : Set ScsV39), isScsV39 t := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with h | h
    · subst h; exact SCS_4I2_IS_SCS_p33
    · rw [Set.mem_singleton_iff] at h; subst h
      exact (STAB_4I1_SCS_p33 0 2 SCS_DIAG_SCS_4I1_02_p33).1
  refine FZIOTEF_TRANS _ _ _ (SCS_4I1_ARROW_SCS_4I2_STAB_4I1_p33 _hmn) ?_
  exact FZIOTEF_BOTH_p33 {scs4I2}
    {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4I1 i j}
    {scs4I2, scsStabDiagV39 scs4I1 0 2}
    (SING_PAD_p33 scs4I2 _ (Set.mem_insert_iff.mpr (Or.inl rfl)) hisT)
    (FZIOTEF_TRANS _ _ _ SET_EQ_DIAG_STAB_4I1_p33
      (SING_PAD_p33 (scsStabDiagV39 scs4I1 0 2) _
        (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))) hisT))
    hisT
  -- DISCHARGES: NEEDS ARDBZYE.hl FYSSVEV (2026-10-28, la33-w2).

/-! ## Section A: AUEAHEH (AUEAHEH.hl, 101 theorems, source order) -/

private theorem la33slice_set02 {a b : ℕ} :
    ({a, b} : Set ℕ) = ({0, 2} : Set ℕ) ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  constructor
  · intro h
    have h0 : (0 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    have h2 : (2 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h2
    rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2
    · exact absurd h2 (by rw [← h0]; decide)
    · exact Or.inl ⟨h0.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h0.symm⟩
    · exact absurd h2 (by rw [← h0]; decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext x <;> simp <;> tauto

private theorem la33slice_set02s {a : ℕ} :
    ({a} : Set ℕ) = ({0, 2} : Set ℕ) ↔ False := by
  constructor
  · intro h
    have h0 : (0 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
    have h2 : (2 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
    simp only [Set.mem_singleton_iff] at h0 h2
    exact absurd h2 (by rw [← h0]; decide)
  · rintro h
    exact h.elim

/-! ### 4I1 stab(0,2) vs `pe scs_3M1 1` (both halves) -/

private theorem la33slice_cA_4I1_02 (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4I1 0 2) 0 2 0.103 False).a i j
      = (scsPropEquV39 scs3M1 1).a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4I1,
    scs3M1]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02,
        la33slice_set02s]

private theorem la33slice_cB_4I1_02 (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4I1 0 2) 0 2 0.103 False).b i j
      = (scsPropEquV39 scs3M1 1).b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4I1,
    scs3M1]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02,
        la33slice_set02s]

private theorem la33slice_half_4I1_02_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs4I1 0 2) 0 2 0.103 False
      = scsPropEquV39 scs3M1 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4I1, scs3M1]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la33slice_cA_4I1_02 i j
  · funext i j; exact la33slice_cA_4I1_02 i j
  · funext i j; exact la33slice_cB_4I1_02 i j
  · funext i j; exact la33slice_cB_4I1_02 i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la33slice_cA_4I1_02hi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4I1 0 2) 2 0 0.103 False).a i j
      = (scsPropEquV39 scs3M1 1).a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4I1,
    scs3M1]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02,
        la33slice_set02s]

private theorem la33slice_cB_4I1_02hi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4I1 0 2) 2 0 0.103 False).b i j
      = (scsPropEquV39 scs3M1 1).b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4I1,
    scs3M1]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02,
        la33slice_set02s]

private theorem la33slice_half_4I1_02_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs4I1 0 2) 2 0 0.103 False
      = scsPropEquV39 scs3M1 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4I1, scs3M1]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la33slice_cA_4I1_02hi i j
  · funext i j; exact la33slice_cA_4I1_02hi i j
  · funext i j; exact la33slice_cB_4I1_02hi i j
  · funext i j; exact la33slice_cB_4I1_02hi i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

/-! ### 4M2 stab(1,3): lo vs `pe scs_3M1 1`, hi vs `scs_3T4` -/

private theorem la33slice_cA_4M2_13 (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M2 1 3) 1 3 0.103 False).a i j
      = (scsPropEquV39 scs3M1 1).a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4M2,
    scs3M1]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02,
        la33slice_set02s]

private theorem la33slice_cB_4M2_13 (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M2 1 3) 1 3 0.103 False).b i j
      = (scsPropEquV39 scs3M1 1).b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4M2,
    scs3M1]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02,
        la33slice_set02s]

private theorem la33slice_half_4M2_13_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs4M2 1 3) 1 3 0.103 False
      = scsPropEquV39 scs3M1 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M2, scs3M1]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la33slice_cA_4M2_13 i j
  · funext i j; exact la33slice_cA_4M2_13 i j
  · funext i j; exact la33slice_cB_4M2_13 i j
  · funext i j; exact la33slice_cB_4M2_13 i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la33slice_cA_4M2_13hi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M2 1 3) 3 1 0.2759 False).a i j
      = scs3T4.a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scs4M2, scs3T4]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 _ _ _ i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02,
        la33slice_set02s]

private theorem la33slice_cB_4M2_13hi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M2 1 3) 3 1 0.2759 False).b i j
      = scs3T4.b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scs4M2, scs3T4]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 _ _ _ i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02,
        la33slice_set02s]

private theorem la33slice_half_4M2_13_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs4M2 1 3) 3 1 0.2759 False
      = scs3T4 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scs4M2, scs3T4]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la33slice_cA_4M2_13hi i j
  · funext i j; exact la33slice_cA_4M2_13hi i j
  · funext i j; exact la33slice_cB_4M2_13hi i j
  · funext i j; exact la33slice_cB_4M2_13hi i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl





private theorem la33slice_cA_4M3_13 (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M3' 1 3) 1 3 0.11 False).a i j
      = (scsPropEquV39 scs3T1 1).a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4M3', scs3T1]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_cB_4M3_13 (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M3' 1 3) 1 3 0.11 False).b i j
      = (scsPropEquV39 scs3T1 1).b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4M3', scs3T1]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_half_4M3_13_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs4M3' 1 3) 1 3 0.11 False
      = scsPropEquV39 scs3T1 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M3', scs3T1]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la33slice_cA_4M3_13 i j
  · funext i j; exact la33slice_cA_4M3_13 i j
  · funext i j; exact la33slice_cB_4M3_13 i j
  · funext i j; exact la33slice_cB_4M3_13 i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la33slice_cA_4M3_13hi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M3' 1 3) 3 1 0.4348 False).a i j
      = (scsPropEquV39 scs3T6' 2).a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4M3', scs3T6']
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
  have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_cB_4M3_13hi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M3' 1 3) 3 1 0.4348 False).b i j
      = (scsPropEquV39 scs3T6' 2).b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4M3', scs3T6']
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
  have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_half_4M3_13_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs4M3' 1 3) 3 1 0.4348 False
      = scsPropEquV39 scs3T6' 2 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M3', scs3T6']
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la33slice_cA_4M3_13hi i j
  · funext i j; exact la33slice_cA_4M3_13hi i j
  · funext i j; exact la33slice_cB_4M3_13hi i j
  · funext i j; exact la33slice_cB_4M3_13hi i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl


private theorem la33slice_cA_4M4_13 (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M4' 1 3) 1 3 0.2759 False).a i j
      = (scsPropEquV39 scs3T4 2).a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4M4', scs3T4]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
  have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_cB_4M4_13 (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M4' 1 3) 1 3 0.2759 False).b i j
      = (scsPropEquV39 scs3T4 2).b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4M4', scs3T4]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
  have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_half_4M4_13_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs4M4' 1 3) 1 3 0.2759 False
      = scsPropEquV39 scs3T4 2 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M4', scs3T4]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la33slice_cA_4M4_13 i j
  · funext i j; exact la33slice_cA_4M4_13 i j
  · funext i j; exact la33slice_cB_4M4_13 i j
  · funext i j; exact la33slice_cB_4M4_13 i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la33slice_cA_4M4_13hi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M4' 1 3) 3 1 0.2759 False).a i j
      = scs3T4.a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, la33slice_set02,
    scs4M4', scs3T4]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 _ _ _ i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_cB_4M4_13hi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M4' 1 3) 3 1 0.2759 False).b i j
      = scs3T4.b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, la33slice_set02,
    scs4M4', scs3T4]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 _ _ _ i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_half_4M4_13_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs4M4' 1 3) 3 1 0.2759 False
      = scs3T4 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scs4M4', scs3T4]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la33slice_cA_4M4_13hi i j
  · funext i j; exact la33slice_cA_4M4_13hi i j
  · funext i j; exact la33slice_cB_4M4_13hi i j
  · funext i j; exact la33slice_cB_4M4_13hi i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl


private theorem la33slice_cA_4M4_02 (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M4' 0 2) 0 2 0.476 False).a i j
      = scs3T3.a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, la33slice_set02,
    scs4M4', scs3T3]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 _ _ _ i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_cB_4M4_02 (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M4' 0 2) 0 2 0.476 False).b i j
      = scs3T3.b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, la33slice_set02,
    scs4M4', scs3T3]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 _ _ _ i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_half_4M4_02_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs4M4' 0 2) 0 2 0.476 False
      = scs3T3 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scs4M4', scs3T3]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la33slice_cA_4M4_02 i j
  · funext i j; exact la33slice_cA_4M4_02 i j
  · funext i j; exact la33slice_cB_4M4_02 i j
  · funext i j; exact la33slice_cB_4M4_02 i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la33slice_cA_4M4_02hi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M4' 0 2) 2 0 0.103 False).a i j
      = (scsPropEquV39 scs3M1 1).a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4M4', scs3M1]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_cB_4M4_02hi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M4' 0 2) 2 0 0.103 False).b i j
      = (scsPropEquV39 scs3M1 1).b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la33slice_set02, scs4M4', scs3M1]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_half_4M4_02_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs4M4' 0 2) 2 0 0.103 False
      = scsPropEquV39 scs3M1 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M4', scs3M1]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la33slice_cA_4M4_02hi i j
  · funext i j; exact la33slice_cA_4M4_02hi i j
  · funext i j; exact la33slice_cB_4M4_02hi i j
  · funext i j; exact la33slice_cB_4M4_02hi i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl


private theorem la33slice_cA_4M5_13 (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M5' 1 3) 1 3 0.2759 False).a i j
      = scs3T4.a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, la33slice_set02,
    scs4M5', scs3T4]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 _ _ _ i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_cB_4M5_13 (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M5' 1 3) 1 3 0.2759 False).b i j
      = scs3T4.b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, la33slice_set02,
    scs4M5', scs3T4]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 _ _ _ i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_half_4M5_13_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs4M5' 1 3) 1 3 0.2759 False
      = scs3T4 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scs4M5', scs3T4]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la33slice_cA_4M5_13 i j
  · funext i j; exact la33slice_cA_4M5_13 i j
  · funext i j; exact la33slice_cB_4M5_13 i j
  · funext i j; exact la33slice_cB_4M5_13 i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la33slice_cA_4M5_13hi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M5' 1 3) 3 1 0.2759 False).a i j
      = scs3T4.a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, la33slice_set02,
    scs4M5', scs3T4]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 _ _ _ i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_cB_4M5_13hi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M5' 1 3) 3 1 0.2759 False).b i j
      = scs3T4.b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, la33slice_set02,
    scs4M5', scs3T4]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 _ _ _ i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [csAdj, funlistV39, psort, assocdV39, la33slice_set02, la33slice_set02s]

private theorem la33slice_half_4M5_13_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs4M5' 1 3) 3 1 0.2759 False
      = scs3T4 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scs4M5', scs3T4]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la33slice_cA_4M5_13hi i j
  · funext i j; exact la33slice_cA_4M5_13hi i j
  · funext i j; exact la33slice_cB_4M5_13hi i j
  · funext i j; exact la33slice_cB_4M5_13hi i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl



/-- HOL `SCS_4I1_SLICE_02` (AUEAHEH.hl:107): the LKGRQUI half-slice of
`stab 4I1 0 2` at `(0, 2)`.  DISCHARGED 2026-10-28 (la33-slice-w1):
`LKGRQUI_p27` instance over the `la33slice_half_4I1_02_lo/_hi` record
identities (both halves of the `(0, 2)` slice fold to `pe scs_3M1 1`;
3×3 mod-case sweeps + J/D collars; sorryAx standing via `LKGRQUI_p27`'s
in-ledger roots). -/
theorem SCS_4I1_SLICE_02_p33 :
    scsArrowV39 {scsStabDiagV39 scs4I1 0 2} {scsPropEquV39 scs3M1 1} := by
  have mkjF : (scsPropEquV39 scs3M1 1).J 0
      ((scsPropEquV39 scs3M1 1).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs4I1 0 2)
      (scsPropEquV39 scs3M1 1) (scsPropEquV39 scs3M1 1) 0 2 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la33slice_half_4I1_02_lo.symm, la33slice_half_4I1_02_hi.symm⟩
    · show (0.103 : ℝ) < 0.9
      norm_num
    · show (0.103 : ℝ) < 0.9
      norm_num
    · show dTame 4 ≤ 0.103 + 0.103
      norm_num [dTame]
    · show cstab < 4
      norm_num [cstab]
    · left
      rfl
    · rw [mkjF]
      exact fun hc => False.elim hc
  have har := LKGRQUI_p27 (scsStabDiagV39 scs4I1 0 2) (scsPropEquV39 scs3M1 1)
    (scsPropEquV39 scs3M1 1) 0 2 0 0 True
    (STAB_4I1_SCS_p33 0 2 SCS_DIAG_SCS_4I1_02_p33).1 SCS_DIAG_SCS_4I1_02_p33 hsl
  rwa [show ({scsPropEquV39 scs3M1 1, scsPropEquV39 scs3M1 1} : Set ScsV39)
      = {scsPropEquV39 scs3M1 1} from by ext t; simp] at har
  -- DISCHARGES: NEEDS AUEAHEH.hl SCS_4I1_SLICE_02 (slice table identity).

/-- HOL `AUEAHEH` (AUEAHEH.hl:245). Proved modulo `SCS_4I1_SLICE_02_p33`,
via `PRO_EQU_ID1_p33`/`YXIONXL3_p33` (`3M1 = pe (pe 3M1 1) 2`). -/
theorem AUEAHEH_p33 :
    scsArrowV39 {scsStabDiagV39 scs4I1 0 2} {scs3M1} :=
  FZIOTEF_TRANS _ _ _ SCS_4I1_SLICE_02_p33 (pe_3M1_arrow_p33)

/-- BB-transfer driver: a fixed realisation `v` stays a `BBs`-witness when
the target a-table is dominated by `dist` pointwise and the source b-table
dominates the target's. -/
theorem BB_mono_p33 (s s' : ScsV39) (v : ℕ → V3) (hbb : BBsV39 s v)
    (hk : s'.k = s.k) (ha : ∀ i j, s'.a i j ≤ dist (v i) (v j))
    (hb : ∀ i j, s.b i j ≤ s'.b i j) : BBsV39 s' v := by
  refine ⟨hbb.1, ?_, ?_, ?_⟩
  · rw [hk]; exact hbb.2.1
  · intro i j
    exact ⟨ha i j, le_trans (hbb.2.2.1 i j).2 (hb i j)⟩
  · rw [hk]; exact hbb.2.2.2

/-- HOL `BB_4I3_IMP_4T4` (AUEAHEH.hl:258).  DISCHARGED 2026-09-20: the
`4T4` a-table equals the `4I3` one verbatim and its b-table is dominated by
the `stab 4I3 1 3` b-table class-by-class (the `(1,3)` override supplies the
`cstab` slot). -/
theorem BB_4I3_IMP_4T4_p33 (v : ℕ → V3)
    (hbb : BBsV39 (scsStabDiagV39 scs4I3 1 3) v) : BBsV39 scs4T4 v := by
  refine BB_mono_p33 _ _ v hbb rfl ?_ ?_
  · intro i j
    show funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)]
        2 4 i j ≤ dist (v i) (v j)
    exact (hbb.2.2.1 i j).1
  · intro i j
    simp only [scsStabDiagV39, scs4I3, scs4T4, mkUnadornedV39, funlistV39, psort]
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;> simp [assocdV39, h, h']

/-- HOL `STAB_4I3_SCS` (AUEAHEH.hl:274). -/
theorem STAB_4I3_SCS_p33 (i j : ℕ) (h : scsDiag scs4I3.k i j) :
    isScsV39 (scsStabDiagV39 scs4I3 i j) ∧ scsBasicV39 (scsStabDiagV39 scs4I3 i j) :=
  STAB_SCS_p33 scs4I3 SCS_4I3_IS_SCS_p33 SCS_4I3_BASIC_p33 K_SCS_4I3_p33
    (fun i' j' hd => by rw [a_diag_4I3_p33 i' j' hd]; exact sqrt8_LE_CSTAB) i j
    (show scsDiag 4 i j from h)

/-- HOL `STAB_4M2_SCS` (AUEAHEH.hl:285). -/
theorem STAB_4M2_SCS_p33 (i j : ℕ) (h : scsDiag scs4M2.k i j) :
    isScsV39 (scsStabDiagV39 scs4M2 i j) ∧ scsBasicV39 (scsStabDiagV39 scs4M2 i j) :=
  STAB_SCS_p33 scs4M2 SCS_4M2_IS_SCS SCS_4M2_BASIC K_SCS_4M2
    (fun i' j' hd => by rw [a_diag_4M2_p33 i' j' hd]; exact two_h0_le_cstab_p20) i j
    (show scsDiag 4 i j from h)

/-- HOL `STAB_4M3_SCS` (AUEAHEH.hl:297). -/
theorem STAB_4M3_SCS_p33 (i j : ℕ) (h : scsDiag scs4M3'.k i j) :
    isScsV39 (scsStabDiagV39 scs4M3' i j) ∧ scsBasicV39 (scsStabDiagV39 scs4M3' i j) :=
  STAB_SCS_p33 scs4M3' is_scs_4M3_p33 SCS_4M3_BASIC_p33 K_SCS_4M3_p33
    (fun i' j' hd => by rw [a_diag_4M3_p33 i' j' hd]; exact sqrt8_LE_CSTAB) i j
    (show scsDiag 4 i j from h)

/-- HOL `STAB_4M4_SCS` (AUEAHEH.hl:309). -/
theorem STAB_4M4_SCS_p33 (i j : ℕ) (h : scsDiag scs4M4'.k i j) :
    isScsV39 (scsStabDiagV39 scs4M4' i j) ∧ scsBasicV39 (scsStabDiagV39 scs4M4' i j) :=
  STAB_SCS_p33 scs4M4' is_scs_4M4_p33 SCS_4M4_BASIC_p33 K_SCS_4M4_p33
    (fun i' j' hd => by rw [a_diag_4M4_p33 i' j' hd]; exact two_h0_le_cstab_p20) i j
    (show scsDiag 4 i j from h)

/-- HOL `STAB_4M5_SCS` (AUEAHEH.hl:323). -/
theorem STAB_4M5_SCS_p33 (i j : ℕ) (h : scsDiag scs4M5'.k i j) :
    isScsV39 (scsStabDiagV39 scs4M5' i j) ∧ scsBasicV39 (scsStabDiagV39 scs4M5' i j) :=
  STAB_SCS_p33 scs4M5' is_scs_4M5_p33 SCS_4M5_BASIC_p33 K_SCS_4M5_p33
    (fun i' j' hd => by rw [a_diag_4M5_p33 i' j' hd]; exact two_h0_le_cstab_p20) i j
    (show scsDiag 4 i j from h)

/-- HOL `STAB_4M6_SCS` (AUEAHEH.hl:337). -/
theorem STAB_4M6_SCS_p33 (i j : ℕ) (h : scsDiag scs4M6'.k i j) :
    isScsV39 (scsStabDiagV39 scs4M6' i j) ∧ scsBasicV39 (scsStabDiagV39 scs4M6' i j) :=
  STAB_SCS_p33 scs4M6' is_scs_4M6_p33 SCS_4M6_BASIC K_SCS_4M6
    (fun i' j' hd => by rw [a_diag_4M6_p33 i' j' hd]) i j
    (show scsDiag 4 i j from h)

/-- HOL `STAB_4M7_SCS` (AUEAHEH.hl:350). -/
theorem STAB_4M7_SCS_p33 (i j : ℕ) (h : scsDiag scs4M7.k i j) :
    isScsV39 (scsStabDiagV39 scs4M7 i j) ∧ scsBasicV39 (scsStabDiagV39 scs4M7 i j) :=
  STAB_SCS_p33 scs4M7 is_scs_4M7_p33 SCS_4M7_BASIC_p33 K_SCS_4M7_p33
    (fun i' j' hd => by rw [a_diag_4M7_p33 i' j' hd]) i j
    (show scsDiag 4 i j from h)

/-- HOL `STAB_4M8_SCS` (AUEAHEH.hl:363). -/
theorem STAB_4M8_SCS_p33 (i j : ℕ) (h : scsDiag scs4M8.k i j) :
    isScsV39 (scsStabDiagV39 scs4M8 i j) ∧ scsBasicV39 (scsStabDiagV39 scs4M8 i j) :=
  STAB_SCS_p33 scs4M8 is_scs_4M8_p33 SCS_4M8_BASIC_p33 K_SCS_4M8_p33
    (fun i' j' hd => by rw [a_diag_4M8_p33 i' j' hd]) i j
    (show scsDiag 4 i j from h)

/-- HOL `SCS_DIAG_SCS_4I3_02` (AUEAHEH.hl:375). -/
theorem SCS_DIAG_SCS_4I3_02_p33 : scsDiag scs4I3.k 0 2 := by
  rw [K_SCS_4I3_p33]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4I3_13` (AUEAHEH.hl:379). -/
theorem SCS_DIAG_SCS_4I3_13_p33 : scsDiag scs4I3.k 1 3 := by
  rw [K_SCS_4I3_p33]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M2_02` (AUEAHEH.hl:384). -/
theorem SCS_DIAG_SCS_4M2_02_p33 : scsDiag scs4M2.k 0 2 := by
  rw [K_SCS_4M2]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M2_13` (AUEAHEH.hl:388). -/
theorem SCS_DIAG_SCS_4M2_13_p33 : scsDiag scs4M2.k 1 3 := by
  rw [K_SCS_4M2]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M3_02` (AUEAHEH.hl:393). -/
theorem SCS_DIAG_SCS_4M3_02_p33 : scsDiag scs4M3'.k 0 2 := by
  rw [K_SCS_4M3_p33]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M3_13` (AUEAHEH.hl:397). -/
theorem SCS_DIAG_SCS_4M3_13_p33 : scsDiag scs4M3'.k 1 3 := by
  rw [K_SCS_4M3_p33]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M4_02` (AUEAHEH.hl:401). -/
theorem SCS_DIAG_SCS_4M4_02_p33 : scsDiag scs4M4'.k 0 2 := by
  rw [K_SCS_4M4_p33]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M4_13` (AUEAHEH.hl:405). -/
theorem SCS_DIAG_SCS_4M4_13_p33 : scsDiag scs4M4'.k 1 3 := by
  rw [K_SCS_4M4_p33]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M5_02` (AUEAHEH.hl:409). -/
theorem SCS_DIAG_SCS_4M5_02_p33 : scsDiag scs4M5'.k 0 2 := by
  rw [K_SCS_4M5_p33]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M5_13` (AUEAHEH.hl:413). -/
theorem SCS_DIAG_SCS_4M5_13_p33 : scsDiag scs4M5'.k 1 3 := by
  rw [K_SCS_4M5_p33]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M6_02` (AUEAHEH.hl:417). -/
theorem SCS_DIAG_SCS_4M6_02_p33 : scsDiag scs4M6'.k 0 2 := by
  rw [K_SCS_4M6]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M6_13` (AUEAHEH.hl:421). -/
theorem SCS_DIAG_SCS_4M6_13_p33 : scsDiag scs4M6'.k 1 3 := by
  rw [K_SCS_4M6]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M7_02` (AUEAHEH.hl:426). -/
theorem SCS_DIAG_SCS_4M7_02_p33 : scsDiag scs4M7.k 0 2 := by
  rw [K_SCS_4M7_p33]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M7_13` (AUEAHEH.hl:430). -/
theorem SCS_DIAG_SCS_4M7_13_p33 : scsDiag scs4M7.k 1 3 := by
  rw [K_SCS_4M7_p33]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M8_02` (AUEAHEH.hl:434). -/
theorem SCS_DIAG_SCS_4M8_02_p33 : scsDiag scs4M8.k 0 2 := by
  rw [K_SCS_4M8_p33]; unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M8_13` (AUEAHEH.hl:438). -/
theorem SCS_DIAG_SCS_4M8_13_p33 : scsDiag scs4M8.k 1 3 := by
  rw [K_SCS_4M8_p33]; unfold scsDiag; decide

/-- HOL `MM_4I3_IMP_4T4` (AUEAHEH.hl:443). Proved modulo
`BB_4I3_IMP_4T4_p33`. -/
theorem MM_4I3_IMP_4T4_p33 {v : ℕ → V3}
    (hv : v ∈ MMsV39 (scsStabDiagV39 scs4I3 1 3)) : MMsV39 scs4T4 ≠ ∅ := by
  obtain ⟨h1, h2⟩ := STAB_4I3_SCS_p33 1 3 SCS_DIAG_SCS_4I3_13_p33
  refine XWNHLMD_MM_p33 _ scs4T4 v h1 SCS_4T4_IS_SCS_p33 h2 SCS_4T4_BASIC_p33 rfl hv
    (BB_4I3_IMP_4T4_p33 v (MMs_imp_BBs_p33 hv)) ?_
  rw [stab_d_eq_p33]; exact le_refl _

/-- HOL `SCS_4I3_ARROW_4T4` (AUEAHEH.hl:460). Proved modulo
`BB_4I3_IMP_4T4_p33`. -/
theorem SCS_4I3_ARROW_4T4_p33 :
    scsArrowV39 {scsStabDiagV39 scs4I3 1 3} {scs4T4} :=
  ARROW_SING_p33 _ _ SCS_4T4_IS_SCS_p33 (fun v hv => MM_4I3_IMP_4T4_p33 hv)

/-! ### Opp / prop-equ re-indexing kit

The `peropp2`/`scs_prop_equ_v39` composition `pe (opp (stab 0 2)) 2` reads the
underlying tables at the reflection index `T i = 4 - ((2 + i) % 4 + 1)`
(`(1 - i) mod 4`), which fixes the edge pairs `{0,1}`/`{2,3}` setwise and
swaps the two diag classes `{0,2} ↔ {1,3}`.  The generic reduction
`PROP_OPP_DIAG_GEN4_p33` is instantiated once per system by a 16-cell
residue sweep of the two tables under `T`. -/

/-- `psort 4` transfers the `(0,2)` class across the reflection `T`. -/
private theorem psort_T_p33 (i j : ℕ) :
    psort 4 (0, 2) = psort 4 (4 - ((2 + i) % 4 + 1), 4 - ((2 + j) % 4 + 1)) ↔
      psort 4 (1, 3) = psort 4 (i, j) := by
  have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
  have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
  have h3 : (2 + i) % 4 = (i % 4 + 2) % 4 := by omega
  have h4 : (2 + j) % 4 = (j % 4 + 2) % 4 := by omega
  simp only [psort, h3, h4]
  interval_cases i % 4 <;> interval_cases j % 4 <;> simp <;> decide

/-- Generic form: `stab s 1 3 = pe (opp (stab s 0 2)) 2` for any system whose
a/b tables are invariant under the reflection `T i = 4 - ((2 + i) % 4 + 1)`. -/
private theorem PROP_OPP_DIAG_GEN4_p33 (s : ScsV39) (hk : s.k = 4)
    (hA : ∀ i j, s.a i j = s.a (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1)))
    (hB : ∀ i j, s.b i j = s.b (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1))) :
    scsStabDiagV39 s 1 3 = scsPropEquV39 (scsOppV39 (scsStabDiagV39 s 0 2)) 2 := by
  have hbas1 : scsBasicV39 (scsStabDiagV39 s 1 3) :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  have hbas2 : scsBasicV39 (scsPropEquV39 (scsOppV39 (scsStabDiagV39 s 0 2)) 2) :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  refine scs_inj _ _ hbas1 hbas2 rfl rfl ?_ ?_
  · funext i j
    simp only [scsStabDiagV39, scsPropEquV39, scsOppV39, mkUnadornedV39, peropp2, hk]
    exact hA i j
  · funext i j
    simp only [scsStabDiagV39, scsPropEquV39, scsOppV39, mkUnadornedV39, peropp2, hk]
    by_cases hps : psort 4 (1, 3) = psort 4 (i, j)
    · rw [if_pos hps, if_pos ((psort_T_p33 i j).mpr hps)]
    · rw [if_neg hps, if_neg (fun hc => hps ((psort_T_p33 i j).mp hc)), hB i j]

/-- HOL `PROP_OPP_DIAG_4I3_13` (AUEAHEH.hl:487).  DISCHARGED 2026-09-20:
`PROP_OPP_DIAG_GEN4_p33` instantiated by the 16-cell reflection sweeps of
the `4I3` tables (edge pairs fixed setwise; `a`/`b` agree on the two diag
classes). -/
theorem PROP_OPP_DIAG_4I3_13_p33 :
    scsStabDiagV39 scs4I3 1 3 =
      scsPropEquV39 (scsOppV39 (scsStabDiagV39 scs4I3 0 2)) 2 :=
  PROP_OPP_DIAG_GEN4_p33 scs4I3 K_SCS_4I3_p33
    (fun i j => by
      have h1 : (4 - ((2 + i) % 4 + 1)) % 4 = 4 - ((2 + i) % 4 + 1) := by omega
      have h2 : (4 - ((2 + j) % 4 + 1)) % 4 = 4 - ((2 + j) % 4 + 1) := by omega
      have h3 : (2 + i) % 4 = (i % 4 + 2) % 4 := by omega
      have h4 : (2 + j) % 4 = (j % 4 + 2) % 4 := by omega
      show funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4 i j =
        funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4 (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1))
      rw [← funlist_mod_p20 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4 i j (by omega),
        ← funlist_mod_p20 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4 (4 - ((2 + i) % 4 + 1))
          (4 - ((2 + j) % 4 + 1)) (by omega), h1, h2, h3, h4]
      have h5 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h6 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;>
        simp [funlistV39, psort, assocdV39])

    (fun i j => by
      have h1 : (4 - ((2 + i) % 4 + 1)) % 4 = 4 - ((2 + i) % 4 + 1) := by omega
      have h2 : (4 - ((2 + j) % 4 + 1)) % 4 = 4 - ((2 + j) % 4 + 1) := by omega
      have h3 : (2 + i) % 4 = (i % 4 + 2) % 4 := by omega
      have h4 : (2 + j) % 4 = (j % 4 + 2) % 4 := by omega
      show funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i j =
        funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4
          (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1))
      rw [← funlist_mod_p20 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((1, 3), 6)]
          (2 * h0) 4 i j (by omega),
        ← funlist_mod_p20 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((1, 3), 6)]
          (2 * h0) 4 (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1)) (by omega),
        h1, h2, h3, h4]
      have h5 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h6 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;>
        simp [funlistV39, psort, assocdV39])


/-- HOL `STAB_4I3_02_ARROW_4I3_13` (AUEAHEH.hl:521). Proved modulo
`PROP_OPP_DIAG_4I3_13_p33` and the `YXIONXL2_p33`/`OPP_IS_SCS_p33` twins. -/
theorem STAB_4I3_02_ARROW_4I3_13_p33 :
    scsArrowV39 {scsStabDiagV39 scs4I3 0 2} {scsStabDiagV39 scs4I3 1 3} := by
  rw [PROP_OPP_DIAG_4I3_13_p33]
  have h1 := (STAB_4I3_SCS_p33 0 2 SCS_DIAG_SCS_4I3_02_p33).1
  refine FZIOTEF_TRANS _ {scsOppV39 (scsStabDiagV39 scs4I3 0 2)} _ ?_ ?_
  · exact YXIONXL2_p33 _ h1 (by decide)
  · exact YXIONXL3_p33 _ 2 (OPP_IS_SCS_p33 _ h1)

/-- HOL `ZNLLLDL` (AUEAHEH.hl:539). Proved modulo `BB_4I3_IMP_4T4_p33`. -/
theorem ZNLLLDL_p33 :
    scsArrowV39 {scsStabDiagV39 scs4I3 0 2} {scs4T4} :=
  FZIOTEF_TRANS _ _ _ (STAB_4I3_02_ARROW_4I3_13_p33) (SCS_4I3_ARROW_4T4_p33)

/-- HOL `BB_4I3_IMP_BB_4M6` (AUEAHEH.hl:547).  DISCHARGED 2026-09-20:
pointwise class comparison of the `4I3`/`4M6'` tables (diag slots via
`hdiag`/`√8 ≤ cstab`; edges and defaults agree). -/
theorem BB_4I3_IMP_BB_4M6_p33 (v : ℕ → V3) (hbb : BBsV39 scs4I3 v)
    (hdiag : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) :
    BBsV39 scs4M6' v := by
  refine BB_mono_p33 _ _ v hbb rfl ?_ ?_
  · intro i j
    have hbnd := (hbb.2.2.1 i j).1
    simp only [scs4M6', scs4I3, mkUnadornedV39, funlistV39, psort] at hbnd ⊢
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hi4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hj4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hi4 with hi | hi | hi | hi <;> rcases hj4 with hj | hj | hj | hj <;>
      simp only [hi, hj] at hbnd ⊢ <;> simp [assocdV39] at hbnd ⊢ <;>
      first | exact hbnd | exact LE_sqrt8_2h0.trans hbnd |
        exact le_of_lt (hdiag i j (by rw [EXPAND_DIAG_4V_p33]; omega)) | exact le_refl _
  · intro i j
    simp only [scs4M6', scs4I3, mkUnadornedV39, funlistV39, psort]
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;> simp [assocdV39, h, h'] <;>
      first | exact sqrt8_LE_CSTAB | simp

/-- HOL `MM_4I3_IMP_4M6` (AUEAHEH.hl:581). Proved modulo
`BB_4I3_IMP_BB_4M6_p33`. -/
theorem MM_4I3_IMP_4M6_p33 {v : ℕ → V3} (hv : v ∈ MMsV39 scs4I3)
    (hdiag : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) :
    MMsV39 scs4M6' ≠ ∅ :=
  XWNHLMD_MM_p33 scs4I3 scs4M6' v SCS_4I3_IS_SCS_p33 is_scs_4M6_p33
    SCS_4I3_BASIC_p33 SCS_4M6_BASIC rfl hv
    (BB_4I3_IMP_BB_4M6_p33 v (MMs_imp_BBs_p33 hv) hdiag)
    (by norm_num [scs4I3, scs4M6', mkUnadornedV39])

/-- HOL `BB_4I3_IMP_BB_STAN_4I3` (AUEAHEH.hl:599). -/
theorem BB_4I3_IMP_BB_STAN_4I3_p33 (v : ℕ → V3) (i j : ℕ) (hbb : BBsV39 scs4I3 v)
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    BBsV39 (scsStabDiagV39 scs4I3 i j) v :=
  BB_STAN_p33 scs4I3 SCS_4I3_IS_SCS_p33 v i j hbb hc

/-- HOL `MM_4I3_IMP_STAB_4I3` (AUEAHEH.hl:623). -/
theorem MM_4I3_IMP_STAB_4I3_p33 {v : ℕ → V3} (i j : ℕ) (hv : v ∈ MMsV39 scs4I3)
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    MMsV39 (scsStabDiagV39 scs4I3 i j) ≠ ∅ :=
  MM_STAN_p33 scs4I3 SCS_4I3_IS_SCS_p33 SCS_4I3_BASIC_p33 i j
    (show scsDiag scs4I3.k i j from hd) (STAB_4I3_SCS_p33 i j hd) hv hc

/-- HOL `SCS_4I3_ARROW_SCS_4M6_STAB_4I3` (AUEAHEH.hl:639). Proved modulo
`BB_4I3_IMP_BB_4M6_p33`. -/
theorem SCS_4I3_ARROW_SCS_4M6_STAB_4I3_p33 :
    scsArrowV39 {scs4I3}
      ({scs4M6'} ∪ {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4I3 i j}) :=
  ARROW_SPLIT_p33 scs4I3 scs4M6' _ is_scs_4M6_p33
    (by intro t ht
        obtain ⟨i, j, hd, rfl⟩ := ht
        exact (STAB_4I3_SCS_p33 i j hd).1)
    (fun v hv hall => MM_4I3_IMP_4M6_p33 hv hall)
    (by intro v hv hdiag
        obtain ⟨i, j, hd, hc⟩ := hdiag
        exact ⟨scsStabDiagV39 scs4I3 i j, ⟨i, j, hd, rfl⟩,
          MM_4I3_IMP_STAB_4I3_p33 i j hv hd hc⟩)

/-- HOL `SET_STAB_4I3` (AUEAHEH.hl:708). -/
theorem SET_STAB_4I3_p33 :
    {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4I3 i j} =
      {x | ∃ i j, scsDiag 4 (i % 4) (j % 4) ∧
        x = scsStabDiagV39 scs4I3 (i % 4) (j % 4)} :=
  SET_STAB_GEN4_p33 scs4I3 SCS_4I3_IS_SCS_p33 K_SCS_4I3_p33

/-- HOL `EXPAND_STAB_DIAG_4I3` (AUEAHEH.hl:712). -/
theorem EXPAND_STAB_DIAG_4I3_p33 :
    {x | ∃ i j, j % 4 = (i % 4 + 2) % 4 ∧ x = scsStabDiagV39 scs4I3 (i % 4) (j % 4)} =
      {x | ∃ i, i < 4 ∧ x = scsStabDiagV39 scs4I3 (i + 2) i} :=
  EXPAND_STAB_DIAG_4_p33 scs4I3 SCS_4I3_IS_SCS_p33 K_SCS_4I3_p33

/-- HOL `SET_EQ_DIAG_STAB_4I3` (AUEAHEH.hl:719). -/
theorem SET_EQ_DIAG_STAB_4I3_p33 :
    scsArrowV39 {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4I3 i j}
      {scsStabDiagV39 scs4I3 0 2, scsStabDiagV39 scs4I3 1 3} :=
  SET_EQ_DIAG_STAB_GEN4_p33 scs4I3 SCS_4I3_IS_SCS_p33 SCS_4I3_BASIC_p33 K_SCS_4I3_p33
    (fun i j hd => by rw [a_diag_4I3_p33 i j hd]; exact sqrt8_LE_CSTAB)

/-- HOL `VQFYMZY` (AUEAHEH.hl:772). Proved modulo `BB_4I3_IMP_4T4_p33` and
`BB_4I3_IMP_BB_4M6_p33`. -/
theorem VQFYMZY_p33 : scsArrowV39 {scs4I3} {scs4M6', scs4T4} := by
  have hisT : ∀ t ∈ ({scs4M6', scs4T4} : Set ScsV39), isScsV39 t := by
    intro t ht
    rcases ht with h | h
    · subst h; exact is_scs_4M6_p33
    · subst h; exact SCS_4T4_IS_SCS_p33
  have hstab : scsArrowV39
      {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4I3 i j} {scs4T4} :=
    FZIOTEF_TRANS _ _ _ (SET_EQ_DIAG_STAB_4I3_p33)
      (FZIOTEF_BOTH_p33 {scsStabDiagV39 scs4I3 0 2} {scsStabDiagV39 scs4I3 1 3}
        {scs4T4} (ZNLLLDL_p33) (SCS_4I3_ARROW_4T4_p33)
      (fun t ht => by
        have h2 := Set.mem_singleton_iff.mp ht
        subst h2
        exact SCS_4T4_IS_SCS_p33))
  refine FZIOTEF_TRANS _ _ _ (SCS_4I3_ARROW_SCS_4M6_STAB_4I3_p33) ?_
  refine FZIOTEF_TRANS _ _ _
    (FZIOTEF_UNION _ _ _ _ (REFL_SING_p33 scs4M6' is_scs_4M6_p33) hstab) ?_
  exact FZIOTEF_SUBSET_p33 _ _
    (by intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at ht ⊢
        tauto)
    hisT

/-- HOL `BB_4M2_IMP_BB_4M6` (AUEAHEH.hl:801).  DISCHARGED 2026-09-20:
pointwise class comparison of the `4M2`/`4M6'` tables (diag slots via
`hdiag`; the `2*h0` diag entries of `4M2` give the anchor; b-tables equal). -/
theorem BB_4M2_IMP_BB_4M6_p33 (v : ℕ → V3) (hbb : BBsV39 scs4M2 v)
    (hdiag : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) :
    BBsV39 scs4M6' v := by
  refine BB_mono_p33 _ _ v hbb rfl ?_ ?_
  · intro i j
    have hbnd := (hbb.2.2.1 i j).1
    simp only [scs4M6', scs4M2, mkUnadornedV39, funlistV39, psort] at hbnd ⊢
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hi4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hj4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hi4 with hi | hi | hi | hi <;> rcases hj4 with hj | hj | hj | hj <;>
      simp only [hi, hj] at hbnd ⊢ <;> simp [assocdV39] at hbnd ⊢ <;>
      first | exact hbnd | exact LE_sqrt8_2h0.trans hbnd |
        exact le_of_lt (hdiag i j (by rw [EXPAND_DIAG_4V_p33]; omega)) | exact le_refl _
  · intro i j
    simp only [scs4M6', scs4M2, mkUnadornedV39, funlistV39, psort]
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;> simp [assocdV39, h, h']

/-- HOL `MM_4M2_IMP_4M6` (AUEAHEH.hl:836). Proved modulo
`BB_4M2_IMP_BB_4M6_p33`. -/
theorem MM_4M2_IMP_4M6_p33 {v : ℕ → V3} (hv : v ∈ MMsV39 scs4M2)
    (hdiag : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) :
    MMsV39 scs4M6' ≠ ∅ :=
  XWNHLMD_MM_p33 scs4M2 scs4M6' v SCS_4M2_IS_SCS is_scs_4M6_p33
    SCS_4M2_BASIC SCS_4M6_BASIC rfl hv
    (BB_4M2_IMP_BB_4M6_p33 v (MMs_imp_BBs_p33 hv) hdiag)
    (by norm_num [scs4M2, scs4M6', mkUnadornedV39])

/-- HOL `BB_4M2_IMP_BB_STAN_4M2` (AUEAHEH.hl:855). -/
theorem BB_4M2_IMP_BB_STAN_4M2_p33 (v : ℕ → V3) (i j : ℕ) (hbb : BBsV39 scs4M2 v)
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    BBsV39 (scsStabDiagV39 scs4M2 i j) v :=
  BB_STAN_p33 scs4M2 SCS_4M2_IS_SCS v i j hbb hc

/-- HOL `MM_4M2_IMP_STAB_4M2` (AUEAHEH.hl:880). -/
theorem MM_4M2_IMP_STAB_4M2_p33 {v : ℕ → V3} (i j : ℕ) (hv : v ∈ MMsV39 scs4M2)
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    MMsV39 (scsStabDiagV39 scs4M2 i j) ≠ ∅ :=
  MM_STAN_p33 scs4M2 SCS_4M2_IS_SCS SCS_4M2_BASIC i j
    (show scsDiag scs4M2.k i j from hd) (STAB_4M2_SCS_p33 i j hd) hv hc

/-- HOL `SCS_4M2_ARROW_SCS_4M6_STAB_4M2` (AUEAHEH.hl:898). Proved modulo
`BB_4M2_IMP_BB_4M6_p33`. -/
theorem SCS_4M2_ARROW_SCS_4M6_STAB_4M2_p33 :
    scsArrowV39 {scs4M2}
      ({scs4M6'} ∪ {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M2 i j}) :=
  ARROW_SPLIT_p33 scs4M2 scs4M6' _ is_scs_4M6_p33
    (by intro t ht
        obtain ⟨i, j, hd, rfl⟩ := ht
        exact (STAB_4M2_SCS_p33 i j hd).1)
    (fun v hv hall => MM_4M2_IMP_4M6_p33 hv hall)
    (by intro v hv hdiag
        obtain ⟨i, j, hd, hc⟩ := hdiag
        exact ⟨scsStabDiagV39 scs4M2 i j, ⟨i, j, hd, rfl⟩,
          MM_4M2_IMP_STAB_4M2_p33 i j hv hd hc⟩)

/-- HOL `SET_STAB_4M2` (AUEAHEH.hl:968). -/
theorem SET_STAB_4M2_p33 :
    {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M2 i j} =
      {x | ∃ i j, scsDiag 4 (i % 4) (j % 4) ∧
        x = scsStabDiagV39 scs4M2 (i % 4) (j % 4)} :=
  SET_STAB_GEN4_p33 scs4M2 SCS_4M2_IS_SCS K_SCS_4M2

/-- HOL `EXPAND_STAB_DIAG_4M2` (AUEAHEH.hl:972). -/
theorem EXPAND_STAB_DIAG_4M2_p33 :
    {x | ∃ i j, j % 4 = (i % 4 + 2) % 4 ∧ x = scsStabDiagV39 scs4M2 (i % 4) (j % 4)} =
      {x | ∃ i, i < 4 ∧ x = scsStabDiagV39 scs4M2 (i + 2) i} :=
  EXPAND_STAB_DIAG_4_p33 scs4M2 SCS_4M2_IS_SCS K_SCS_4M2

/-- HOL `SET_EQ_DIAG_STAB_4M2` (AUEAHEH.hl:979). -/
theorem SET_EQ_DIAG_STAB_4M2_p33 :
    scsArrowV39 {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M2 i j}
      {scsStabDiagV39 scs4M2 0 2, scsStabDiagV39 scs4M2 1 3} :=
  SET_EQ_DIAG_STAB_GEN4_p33 scs4M2 SCS_4M2_IS_SCS SCS_4M2_BASIC K_SCS_4M2
    (fun i j hd => by rw [a_diag_4M2_p33 i j hd]; exact two_h0_le_cstab_p20)

/-- HOL `PROP_OPP_DIAG_4M2_13` (AUEAHEH.hl:1033).  DISCHARGED 2026-09-20:
`PROP_OPP_DIAG_GEN4_p33` + `funlist_T_p33` reflection sweeps over the `4M2`
tables. -/
theorem PROP_OPP_DIAG_4M2_13_p33 :
    scsStabDiagV39 scs4M2 1 3 =
      scsPropEquV39 (scsOppV39 (scsStabDiagV39 scs4M2 0 2)) 2 :=
  PROP_OPP_DIAG_GEN4_p33 scs4M2 K_SCS_4M2
    (fun i j => by
      have h1 : (4 - ((2 + i) % 4 + 1)) % 4 = 4 - ((2 + i) % 4 + 1) := by omega
      have h2 : (4 - ((2 + j) % 4 + 1)) % 4 = 4 - ((2 + j) % 4 + 1) := by omega
      have h3 : (2 + i) % 4 = (i % 4 + 2) % 4 := by omega
      have h4 : (2 + j) % 4 = (j % 4 + 2) % 4 := by omega
      show funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4 i j =
        funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4 (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1))
      rw [← funlist_mod_p20 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4 i j (by omega),
        ← funlist_mod_p20 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4 (4 - ((2 + i) % 4 + 1))
          (4 - ((2 + j) % 4 + 1)) (by omega), h1, h2, h3, h4]
      have h5 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h6 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;>
        simp [funlistV39, psort, assocdV39])

    (fun i j => by
      have h1 : (4 - ((2 + i) % 4 + 1)) % 4 = 4 - ((2 + i) % 4 + 1) := by omega
      have h2 : (4 - ((2 + j) % 4 + 1)) % 4 = 4 - ((2 + j) % 4 + 1) := by omega
      have h3 : (2 + i) % 4 = (i % 4 + 2) % 4 := by omega
      have h4 : (2 + j) % 4 = (j % 4 + 2) % 4 := by omega
      show funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i j =
        funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4
          (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1))
      rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)]
          (2 * h0) 4 i j (by omega),
        ← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)]
          (2 * h0) 4 (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1)) (by omega),
        h1, h2, h3, h4]
      have h5 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h6 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;>
        simp [funlistV39, psort, assocdV39])


/-- HOL `STAB_4M2_02_ARROW_4M2_13` (AUEAHEH.hl:1064). Proved modulo
`PROP_OPP_DIAG_4M2_13_p33`. -/
theorem STAB_4M2_02_ARROW_4M2_13_p33 :
    scsArrowV39 {scsStabDiagV39 scs4M2 0 2} {scsStabDiagV39 scs4M2 1 3} := by
  rw [PROP_OPP_DIAG_4M2_13_p33]
  have h1 := (STAB_4M2_SCS_p33 0 2 SCS_DIAG_SCS_4M2_02_p33).1
  refine FZIOTEF_TRANS _ {scsOppV39 (scsStabDiagV39 scs4M2 0 2)} _ ?_ ?_
  · exact YXIONXL2_p33 _ h1 (by decide)
  · exact YXIONXL3_p33 _ 2 (OPP_IS_SCS_p33 _ h1)

/-- HOL `SCS_4M2_SLICE_13` (AUEAHEH.hl:1081).  The half-slice table identity of
`stab 4M2 1 3` at `(1, 3)`.  DISCHARGED 2026-10-28 (la33-slice-w1):
`LKGRQUI_p27` instance over the `la33slice_half_4M2_13_lo/_hi` record
identities (the `(1, 3)` half folds to `pe scs_3M1 1`, the `(3, 1)` half to
`scs_3T4`; sorryAx standing via `LKGRQUI_p27`'s in-ledger roots). -/
theorem SCS_4M2_SLICE_13_p33 :
    scsArrowV39 {scsStabDiagV39 scs4M2 1 3}
      {scsPropEquV39 scs3M1 1, scs3T4} := by
  have mkjF : (scsPropEquV39 scs3M1 1).J 0
      ((scsPropEquV39 scs3M1 1).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs4M2 1 3)
      (scsPropEquV39 scs3M1 1) scs3T4 1 3 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la33slice_half_4M2_13_lo.symm, la33slice_half_4M2_13_hi.symm⟩
    · show (0.103 : ℝ) < 0.9
      norm_num
    · show (0.2759 : ℝ) < 0.9
      norm_num
    · show (0.3789 : ℝ) ≤ 0.103 + 0.2759
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · left
      rfl
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs4M2 1 3) (scsPropEquV39 scs3M1 1)
    scs3T4 1 3 0 0 True
    (STAB_4M2_SCS_p33 1 3 SCS_DIAG_SCS_4M2_13_p33).1 SCS_DIAG_SCS_4M2_13_p33 hsl
  -- DISCHARGES: NEEDS AUEAHEH.hl SCS_4M2_SLICE_13 (LKGRQUI slice identity).

/-- HOL `BNAWVNH` (AUEAHEH.hl:1204). Proved modulo the `4M2` BB strut and
the slice/opp twins. -/
theorem BNAWVNH_p33 : scsArrowV39 {scs4M2} {scs4M6', scs3M1, scs3T4} := by
  have hisT : ∀ t ∈ ({scs4M6', scs3M1, scs3T4} : Set ScsV39), isScsV39 t := by
    intro t ht
    rcases ht with h | h | h
    · subst h; exact is_scs_4M6_p33
    · subst h; exact SCS_3M1_IS_SCS
    · subst h; exact is_scs_3T4_p33
  have hisM : ∀ t ∈ ({scs3M1, scs3T4} : Set ScsV39), isScsV39 t := by
    intro t ht
    rcases ht with h | h
    · subst h; exact SCS_3M1_IS_SCS
    · subst h; exact is_scs_3T4_p33
  have hstab : scsArrowV39
      {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M2 i j}
      {scs3M1, scs3T4} :=
    FZIOTEF_TRANS _ _ _ (SET_EQ_DIAG_STAB_4M2_p33)
      (FZIOTEF_BOTH_p33 {scsStabDiagV39 scs4M2 0 2} {scsStabDiagV39 scs4M2 1 3}
        {scs3M1, scs3T4}
        (FZIOTEF_TRANS _ _ _ (STAB_4M2_02_ARROW_4M2_13_p33)
          (FZIOTEF_TRANS _ _ _ (SCS_4M2_SLICE_13_p33)
            (FZIOTEF_BOTH_p33 {scsPropEquV39 scs3M1 1} {scs3T4} {scs3M1, scs3T4}
              (pe_3M1_pad_p33 (Set.mem_insert _ _) hisM)
              (SING_PAD_p33 scs3T4 _ (Set.mem_insert_of_mem _ rfl) hisM)
              hisM)))
        (FZIOTEF_TRANS _ _ _ (SCS_4M2_SLICE_13_p33)
          (FZIOTEF_BOTH_p33 {scsPropEquV39 scs3M1 1} {scs3T4} {scs3M1, scs3T4}
            (pe_3M1_pad_p33 (Set.mem_insert _ _) hisM)
            (SING_PAD_p33 scs3T4 _ (Set.mem_insert_of_mem _ rfl) hisM)
            hisM))
        hisM)
  refine FZIOTEF_TRANS _ _ _ (SCS_4M2_ARROW_SCS_4M6_STAB_4M2_p33) ?_
  refine FZIOTEF_TRANS _ _ _
    (FZIOTEF_UNION _ _ _ _ (REFL_SING_p33 scs4M6' is_scs_4M6_p33) hstab) ?_
  exact FZIOTEF_SUBSET_p33 _ _
    (by intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at ht ⊢
        tauto)
    hisT

/-- HOL `BB_4M3_IMP_BB_4M6` (AUEAHEH.hl:1256).  DISCHARGED 2026-09-20:
pointwise class comparison of the `4M3'`/`4M6'` tables (diag slots via
`√8 ≤ cstab`; b-tables equal). -/
theorem BB_4M3_IMP_BB_4M6_p33 (v : ℕ → V3) (hbb : BBsV39 scs4M3' v)
    (hdiag : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) :
    BBsV39 scs4M6' v := by
  refine BB_mono_p33 _ _ v hbb rfl ?_ ?_
  · intro i j
    have hbnd := (hbb.2.2.1 i j).1
    simp only [scs4M6', scs4M3', mkUnadornedV39, funlistV39, psort] at hbnd ⊢
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hi4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hj4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hi4 with hi | hi | hi | hi <;> rcases hj4 with hj | hj | hj | hj <;>
      simp only [hi, hj] at hbnd ⊢ <;> simp [assocdV39] at hbnd ⊢ <;>
      first | exact hbnd | exact LE_sqrt8_2h0.trans hbnd |
        exact le_of_lt (hdiag i j (by rw [EXPAND_DIAG_4V_p33]; omega)) | exact le_refl _
  · intro i j
    simp only [scs4M6', scs4M3', mkUnadornedV39, funlistV39, psort]
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;> simp [assocdV39, h, h']

/-- HOL `MM_4M3_IMP_4M6` (AUEAHEH.hl:1292). Proved modulo
`BB_4M3_IMP_BB_4M6_p33`. -/
theorem MM_4M3_IMP_4M6_p33 {v : ℕ → V3} (hv : v ∈ MMsV39 scs4M3')
    (hdiag : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) :
    MMsV39 scs4M6' ≠ ∅ :=
  XWNHLMD_MM_p33 scs4M3' scs4M6' v is_scs_4M3_p33 is_scs_4M6_p33
    SCS_4M3_BASIC_p33 SCS_4M6_BASIC rfl hv
    (BB_4M3_IMP_BB_4M6_p33 v (MMs_imp_BBs_p33 hv) hdiag)
    (by norm_num [scs4M3', scs4M6', mkUnadornedV39])

/-- HOL `BB_4M3_IMP_BB_STAN_4M3` (AUEAHEH.hl:1311). -/
theorem BB_4M3_IMP_BB_STAN_4M3_p33 (v : ℕ → V3) (i j : ℕ) (hbb : BBsV39 scs4M3' v)
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    BBsV39 (scsStabDiagV39 scs4M3' i j) v :=
  BB_STAN_p33 scs4M3' is_scs_4M3_p33 v i j hbb hc

/-- HOL `MM_4M3_IMP_STAB_4M3` (AUEAHEH.hl:1338). -/
theorem MM_4M3_IMP_STAB_4M3_p33 {v : ℕ → V3} (i j : ℕ) (hv : v ∈ MMsV39 scs4M3')
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    MMsV39 (scsStabDiagV39 scs4M3' i j) ≠ ∅ :=
  MM_STAN_p33 scs4M3' is_scs_4M3_p33 SCS_4M3_BASIC_p33 i j
    (show scsDiag scs4M3'.k i j from hd) (STAB_4M3_SCS_p33 i j hd) hv hc

/-- HOL `SCS_4M3_ARROW_SCS_4M6_STAB_4M3` (AUEAHEH.hl:1357). Proved modulo
`BB_4M3_IMP_BB_4M6_p33`. -/
theorem SCS_4M3_ARROW_SCS_4M6_STAB_4M3_p33 :
    scsArrowV39 {scs4M3'}
      ({scs4M6'} ∪ {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M3' i j}) :=
  ARROW_SPLIT_p33 scs4M3' scs4M6' _ is_scs_4M6_p33
    (by intro t ht
        obtain ⟨i, j, hd, rfl⟩ := ht
        exact (STAB_4M3_SCS_p33 i j hd).1)
    (fun v hv hall => MM_4M3_IMP_4M6_p33 hv hall)
    (by intro v hv hdiag
        obtain ⟨i, j, hd, hc⟩ := hdiag
        exact ⟨scsStabDiagV39 scs4M3' i j, ⟨i, j, hd, rfl⟩,
          MM_4M3_IMP_STAB_4M3_p33 i j hv hd hc⟩)

/-- HOL `SET_STAB_4M3` (AUEAHEH.hl:1428). -/
theorem SET_STAB_4M3_p33 :
    {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M3' i j} =
      {x | ∃ i j, scsDiag 4 (i % 4) (j % 4) ∧
        x = scsStabDiagV39 scs4M3' (i % 4) (j % 4)} :=
  SET_STAB_GEN4_p33 scs4M3' is_scs_4M3_p33 K_SCS_4M3_p33

/-- HOL `EXPAND_STAB_DIAG_4M3` (AUEAHEH.hl:1432). -/
theorem EXPAND_STAB_DIAG_4M3_p33 :
    {x | ∃ i j, j % 4 = (i % 4 + 2) % 4 ∧ x = scsStabDiagV39 scs4M3' (i % 4) (j % 4)} =
      {x | ∃ i, i < 4 ∧ x = scsStabDiagV39 scs4M3' (i + 2) i} :=
  EXPAND_STAB_DIAG_4_p33 scs4M3' is_scs_4M3_p33 K_SCS_4M3_p33

/-- HOL `SET_EQ_DIAG_STAB_4M3` (AUEAHEH.hl:1439). -/
theorem SET_EQ_DIAG_STAB_4M3_p33 :
    scsArrowV39 {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M3' i j}
      {scsStabDiagV39 scs4M3' 0 2, scsStabDiagV39 scs4M3' 1 3} :=
  SET_EQ_DIAG_STAB_GEN4_p33 scs4M3' is_scs_4M3_p33 SCS_4M3_BASIC_p33 K_SCS_4M3_p33
    (fun i j hd => by rw [a_diag_4M3_p33 i j hd]; exact sqrt8_LE_CSTAB)

/-- HOL `PROP_OPP_DIAG_4M3_13` (AUEAHEH.hl:1522).  DISCHARGED 2026-09-20:
`PROP_OPP_DIAG_GEN4_p33` + `funlist_T_p33` reflection sweeps over the `4M3'`
tables. -/
theorem PROP_OPP_DIAG_4M3_13_p33 :
    scsStabDiagV39 scs4M3' 1 3 =
      scsPropEquV39 (scsOppV39 (scsStabDiagV39 scs4M3' 0 2)) 2 :=
  PROP_OPP_DIAG_GEN4_p33 scs4M3' K_SCS_4M3_p33
    (fun i j => by
      have h1 : (4 - ((2 + i) % 4 + 1)) % 4 = 4 - ((2 + i) % 4 + 1) := by omega
      have h2 : (4 - ((2 + j) % 4 + 1)) % 4 = 4 - ((2 + j) % 4 + 1) := by omega
      have h3 : (2 + i) % 4 = (i % 4 + 2) % 4 := by omega
      have h4 : (2 + j) % 4 = (j % 4 + 2) % 4 := by omega
      show funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4 i j =
        funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4 (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1))
      rw [← funlist_mod_p20 [((0, 1), Real.sqrt 8), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4 i j (by omega),
        ← funlist_mod_p20 [((0, 1), Real.sqrt 8), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4 (4 - ((2 + i) % 4 + 1))
          (4 - ((2 + j) % 4 + 1)) (by omega), h1, h2, h3, h4]
      have h5 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h6 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;>
        simp [funlistV39, psort, assocdV39])

    (fun i j => by
      have h1 : (4 - ((2 + i) % 4 + 1)) % 4 = 4 - ((2 + i) % 4 + 1) := by omega
      have h2 : (4 - ((2 + j) % 4 + 1)) % 4 = 4 - ((2 + j) % 4 + 1) := by omega
      have h3 : (2 + i) % 4 = (i % 4 + 2) % 4 := by omega
      have h4 : (2 + j) % 4 = (j % 4 + 2) % 4 := by omega
      show funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i j =
        funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4
          (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1))
      rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)]
          (2 * h0) 4 i j (by omega),
        ← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)]
          (2 * h0) 4 (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1)) (by omega),
        h1, h2, h3, h4]
      have h5 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h6 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;>
        simp [funlistV39, psort, assocdV39])


/-- HOL `STAB_4M3_02_ARROW_4M3_13` (AUEAHEH.hl:1539). Proved modulo
`PROP_OPP_DIAG_4M3_13_p33`. -/
theorem STAB_4M3_02_ARROW_4M3_13_p33 :
    scsArrowV39 {scsStabDiagV39 scs4M3' 0 2} {scsStabDiagV39 scs4M3' 1 3} := by
  rw [PROP_OPP_DIAG_4M3_13_p33]
  have h1 := (STAB_4M3_SCS_p33 0 2 SCS_DIAG_SCS_4M3_02_p33).1
  refine FZIOTEF_TRANS _ {scsOppV39 (scsStabDiagV39 scs4M3' 0 2)} _ ?_ ?_
  · exact YXIONXL2_p33 _ h1 (by decide)
  · exact YXIONXL3_p33 _ 2 (OPP_IS_SCS_p33 _ h1)

/-- HOL `SCS_4M3_SLICE_13` (AUEAHEH.hl:1752).  The half-slice table identity of
`stab 4M3' 1 3` against `pe scs_3T1 1` / `pe scs_3T6' 2`.  DISCHARGED
2026-10-28 (la33-slice-w1): `LKGRQUI_p27` instance over the
`la33slice_half_4M3_13_lo/_hi` record identities (the `(1, 3)` half folds to
`pe scs_3T1 1`, the `(3, 1)` half to `pe scs_3T6' 2`; sorryAx standing via
`LKGRQUI_p27`'s in-ledger roots). -/
theorem SCS_4M3_SLICE_13_p33 :
    scsArrowV39 {scsStabDiagV39 scs4M3' 1 3}
      {scsPropEquV39 scs3T1 1, scsPropEquV39 scs3T6' 2} := by
  have mkjF : (scsPropEquV39 scs3T1 1).J 0
      ((scsPropEquV39 scs3T1 1).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs4M3' 1 3)
      (scsPropEquV39 scs3T1 1) (scsPropEquV39 scs3T6' 2) 1 3 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la33slice_half_4M3_13_lo.symm, la33slice_half_4M3_13_hi.symm⟩
    · show (0.11 : ℝ) < 0.9
      norm_num
    · show (0.4348 : ℝ) < 0.9
      norm_num
    · show (0.513 : ℝ) ≤ 0.11 + 0.4348
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · left
      rfl
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs4M3' 1 3) (scsPropEquV39 scs3T1 1)
    (scsPropEquV39 scs3T6' 2) 1 3 0 0 True
    (STAB_4M3_SCS_p33 1 3 SCS_DIAG_SCS_4M3_13_p33).1 SCS_DIAG_SCS_4M3_13_p33 hsl
  -- DISCHARGES: NEEDS AUEAHEH.hl SCS_4M3_SLICE_13 (LKGRQUI slice identity).

/-- HOL `RAWZDIB` (AUEAHEH.hl:1764). Proved modulo the `4M3'` BB strut and
the slice/pe twins. -/
theorem RAWZDIB_p33 : scsArrowV39 {scs4M3'} {scs4M6', scs3T1, scs3T6'} := by
  have hisT : ∀ t ∈ ({scs4M6', scs3T1, scs3T6'} : Set ScsV39), isScsV39 t := by
    intro t ht
    rcases ht with h | h | h
    · subst h; exact is_scs_4M6_p33
    · subst h; exact is_scs_3T1_p33
    · subst h; exact is_scs_3T6_p33
  have hisM : ∀ t ∈ ({scs3T1, scs3T6'} : Set ScsV39), isScsV39 t := by
    intro t ht
    rcases ht with h | h
    · subst h; exact is_scs_3T1_p33
    · subst h; exact is_scs_3T6_p33
  have hstab : scsArrowV39
      {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M3' i j}
      {scs3T1, scs3T6'} :=
    FZIOTEF_TRANS _ _ _ (SET_EQ_DIAG_STAB_4M3_p33)
      (FZIOTEF_BOTH_p33 {scsStabDiagV39 scs4M3' 0 2} {scsStabDiagV39 scs4M3' 1 3}
        {scs3T1, scs3T6'}
        (FZIOTEF_TRANS _ _ _ (STAB_4M3_02_ARROW_4M3_13_p33)
          (FZIOTEF_TRANS _ _ _ (SCS_4M3_SLICE_13_p33)
            (FZIOTEF_BOTH_p33 {scsPropEquV39 scs3T1 1} {scsPropEquV39 scs3T6' 2}
              {scs3T1, scs3T6'}
              (pe_3T1_pad_p33 (Set.mem_insert _ _) hisM)
              (pe_3T6_pad_p33 (Set.mem_insert_of_mem _ rfl) hisM)
              hisM)))
        (FZIOTEF_TRANS _ _ _ (SCS_4M3_SLICE_13_p33)
          (FZIOTEF_BOTH_p33 {scsPropEquV39 scs3T1 1} {scsPropEquV39 scs3T6' 2}
            {scs3T1, scs3T6'}
            (pe_3T1_pad_p33 (Set.mem_insert _ _) hisM)
            (pe_3T6_pad_p33 (Set.mem_insert_of_mem _ rfl) hisM)
            hisM))
        hisM)
  refine FZIOTEF_TRANS _ _ _ (SCS_4M3_ARROW_SCS_4M6_STAB_4M3_p33) ?_
  refine FZIOTEF_TRANS _ _ _
    (FZIOTEF_UNION _ _ _ _ (REFL_SING_p33 scs4M6' is_scs_4M6_p33) hstab) ?_
  exact FZIOTEF_SUBSET_p33 _ _
    (by intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at ht ⊢
        tauto)
    hisT

/-- HOL `BB_4M4_IMP_BB_4M7` (AUEAHEH.hl:2303).  DISCHARGED 2026-09-20:
pointwise class comparison of the `4M4'`/`4M7` tables (the `cstab` diag
slots of `4M7` come from `hdiag`; b-tables agree class-by-class). -/
theorem BB_4M4_IMP_BB_4M7_p33 (v : ℕ → V3) (hbb : BBsV39 scs4M4' v)
    (hdiag : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) :
    BBsV39 scs4M7 v := by
  have hdiag' : ∀ i j, scsDiag 4 i j → cstab ≤ dist (v i) (v j) :=
    fun i j hd => le_of_lt (hdiag i j hd)
  refine BB_mono_p33 _ _ v hbb rfl ?_ ?_
  · intro i j
    have hbnd := (hbb.2.2.1 i j).1
    simp only [scs4M7, scs4M4', mkUnadornedV39, funlistV39, psort] at hbnd ⊢
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hi4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hj4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hi4 with hi | hi | hi | hi <;> rcases hj4 with hj | hj | hj | hj <;>
      simp only [hi, hj] at hbnd ⊢ <;> simp [assocdV39] at hbnd ⊢ <;>
      first | exact hbnd |
        exact hdiag' i j (by rw [EXPAND_DIAG_4V_p33]; omega) | exact le_refl _
  · intro i j
    simp only [scs4M7, scs4M4', mkUnadornedV39, funlistV39, psort]
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;> simp [assocdV39, h, h']

/-- HOL `MM_4M4_IMP_4M7` (AUEAHEH.hl:2347). Proved modulo
`BB_4M4_IMP_BB_4M7_p33`. -/
theorem MM_4M4_IMP_4M7_p33 {v : ℕ → V3} (hv : v ∈ MMsV39 scs4M4')
    (hdiag : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) :
    MMsV39 scs4M7 ≠ ∅ :=
  XWNHLMD_MM_p33 scs4M4' scs4M7 v is_scs_4M4_p33 is_scs_4M7_p33
    SCS_4M4_BASIC_p33 SCS_4M7_BASIC_p33 rfl hv
    (BB_4M4_IMP_BB_4M7_p33 v (MMs_imp_BBs_p33 hv) hdiag)
    (by norm_num [scs4M4', scs4M7, mkUnadornedV39])

/-- HOL `BB_4M4_IMP_BB_STAN_4M4` (AUEAHEH.hl:2365). -/
theorem BB_4M4_IMP_BB_STAN_4M4_p33 (v : ℕ → V3) (i j : ℕ) (hbb : BBsV39 scs4M4' v)
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    BBsV39 (scsStabDiagV39 scs4M4' i j) v :=
  BB_STAN_p33 scs4M4' is_scs_4M4_p33 v i j hbb hc

/-- HOL `MM_4M4_IMP_STAB_4M4` (AUEAHEH.hl:2365 ff). -/
theorem MM_4M4_IMP_STAB_4M4_p33 {v : ℕ → V3} (i j : ℕ) (hv : v ∈ MMsV39 scs4M4')
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    MMsV39 (scsStabDiagV39 scs4M4' i j) ≠ ∅ :=
  MM_STAN_p33 scs4M4' is_scs_4M4_p33 SCS_4M4_BASIC_p33 i j
    (show scsDiag scs4M4'.k i j from hd) (STAB_4M4_SCS_p33 i j hd) hv hc

/-- HOL `SCS_4M4_ARROW_SCS_4M7_STAB_4M4` (AUEAHEH.hl:1814). Proved modulo
`BB_4M4_IMP_BB_4M7_p33`. -/
theorem SCS_4M4_ARROW_SCS_4M7_STAB_4M4_p33 :
    scsArrowV39 {scs4M4'}
      ({scs4M7} ∪ {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M4' i j}) :=
  ARROW_SPLIT_p33 scs4M4' scs4M7 _ is_scs_4M7_p33
    (by intro t ht
        obtain ⟨i, j, hd, rfl⟩ := ht
        exact (STAB_4M4_SCS_p33 i j hd).1)
    (fun v hv hall => MM_4M4_IMP_4M7_p33 hv hall)
    (by intro v hv hdiag
        obtain ⟨i, j, hd, hc⟩ := hdiag
        exact ⟨scsStabDiagV39 scs4M4' i j, ⟨i, j, hd, rfl⟩,
          MM_4M4_IMP_STAB_4M4_p33 i j hv hd hc⟩)

/-- HOL `SET_STAB_4M4` (AUEAHEH.hl:1885). -/
theorem SET_STAB_4M4_p33 :
    {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M4' i j} =
      {x | ∃ i j, scsDiag 4 (i % 4) (j % 4) ∧
        x = scsStabDiagV39 scs4M4' (i % 4) (j % 4)} :=
  SET_STAB_GEN4_p33 scs4M4' is_scs_4M4_p33 K_SCS_4M4_p33

/-- HOL `EXPAND_STAB_DIAG_4M4` (AUEAHEH.hl:1889). -/
theorem EXPAND_STAB_DIAG_4M4_p33 :
    {x | ∃ i j, j % 4 = (i % 4 + 2) % 4 ∧ x = scsStabDiagV39 scs4M4' (i % 4) (j % 4)} =
      {x | ∃ i, i < 4 ∧ x = scsStabDiagV39 scs4M4' (i + 2) i} :=
  EXPAND_STAB_DIAG_4_p33 scs4M4' is_scs_4M4_p33 K_SCS_4M4_p33

/-- HOL `SET_EQ_DIAG_STAB_4M4` (AUEAHEH.hl:1896). -/
theorem SET_EQ_DIAG_STAB_4M4_p33 :
    scsArrowV39 {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M4' i j}
      {scsStabDiagV39 scs4M4' 0 2, scsStabDiagV39 scs4M4' 1 3} :=
  SET_EQ_DIAG_STAB_GEN4_p33 scs4M4' is_scs_4M4_p33 SCS_4M4_BASIC_p33 K_SCS_4M4_p33
    (fun i j hd => by rw [a_diag_4M4_p33 i j hd]; exact two_h0_le_cstab_p20)

/-- HOL `SCS_4M4_SLICE_13` (AUEAHEH.hl:1948).  The half-slice table identity of
`stab 4M4' 1 3` against `pe scs_3T4 2` / `scs_3T4`.  DISCHARGED 2026-10-28
(la33-slice-w1): `LKGRQUI_p27` instance over the
`la33slice_half_4M4_13_lo/_hi` record identities (the `(1, 3)` half folds to
`pe scs_3T4 2`, the `(3, 1)` half to `scs_3T4`; sorryAx standing via
`LKGRQUI_p27`'s in-ledger roots). -/
theorem SCS_4M4_SLICE_13_p33 :
    scsArrowV39 {scsStabDiagV39 scs4M4' 1 3}
      {scsPropEquV39 scs3T4 2, scs3T4} := by
  have mkjF : (scsPropEquV39 scs3T4 2).J 0
      ((scsPropEquV39 scs3T4 2).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs4M4' 1 3)
      (scsPropEquV39 scs3T4 2) scs3T4 1 3 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la33slice_half_4M4_13_lo.symm, la33slice_half_4M4_13_hi.symm⟩
    · show (0.2759 : ℝ) < 0.9
      norm_num
    · show (0.2759 : ℝ) < 0.9
      norm_num
    · show (0.513 : ℝ) ≤ 0.2759 + 0.2759
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · left
      rfl
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs4M4' 1 3) (scsPropEquV39 scs3T4 2)
    scs3T4 1 3 0 0 True
    (STAB_4M4_SCS_p33 1 3 SCS_DIAG_SCS_4M4_13_p33).1 SCS_DIAG_SCS_4M4_13_p33 hsl
  -- DISCHARGES: NEEDS AUEAHEH.hl SCS_4M4_SLICE_13 (LKGRQUI slice identity).

/-- HOL `SCS_4M4_SLICE_02` (AUEAHEH.hl:2075).  The half-slice table identity of
`stab 4M4' 0 2` against `scs_3T3` / `pe scs_3M1 1`.  DISCHARGED 2026-10-28
(la33-slice-w1): `LKGRQUI_p27` instance over the
`la33slice_half_4M4_02_lo/_hi` record identities (the `(0, 2)` half folds to
`scs_3T3`, the `(2, 0)` half to `pe scs_3M1 1`; sorryAx standing via
`LKGRQUI_p27`'s in-ledger roots). -/
theorem SCS_4M4_SLICE_02_p33 :
    scsArrowV39 {scsStabDiagV39 scs4M4' 0 2}
      {scs3T3, scsPropEquV39 scs3M1 1} := by
  have mkjF : scs3T3.J 0 (scs3T3.k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs4M4' 0 2)
      scs3T3 (scsPropEquV39 scs3M1 1) 0 2 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la33slice_half_4M4_02_lo.symm, la33slice_half_4M4_02_hi.symm⟩
    · show (0.476 : ℝ) < 0.9
      norm_num
    · show (0.103 : ℝ) < 0.9
      norm_num
    · show (0.513 : ℝ) ≤ 0.476 + 0.103
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · left
      rfl
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs4M4' 0 2) scs3T3
    (scsPropEquV39 scs3M1 1) 0 2 0 0 True
    (STAB_4M4_SCS_p33 0 2 SCS_DIAG_SCS_4M4_02_p33).1 SCS_DIAG_SCS_4M4_02_p33 hsl
  -- DISCHARGES: NEEDS AUEAHEH.hl SCS_4M4_SLICE_02 (LKGRQUI slice identity).

/-- HOL `MFKLVDK` (AUEAHEH.hl:2211). Proved modulo the `4M4'` BB strut and
the slice/pe twins. -/
theorem MFKLVDK_p33 :
    scsArrowV39 {scs4M4'} {scs4M7, scs3T3, scs3M1, scs3T4} := by
  have hisT : ∀ t ∈ ({scs4M7, scs3T3, scs3M1, scs3T4} : Set ScsV39), isScsV39 t := by
    intro t ht
    rcases ht with h | h | h | h
    · subst h; exact is_scs_4M7_p33
    · subst h; exact SCS_3T3_IS_SCS_p33
    · subst h; exact SCS_3M1_IS_SCS
    · subst h; exact is_scs_3T4_p33
  have hisM : ∀ t ∈ ({scs3T3, scs3M1, scs3T4} : Set ScsV39), isScsV39 t := by
    intro t ht
    rcases ht with h | h | h
    · subst h; exact SCS_3T3_IS_SCS_p33
    · subst h; exact SCS_3M1_IS_SCS
    · subst h; exact is_scs_3T4_p33
  have hstab : scsArrowV39
      {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M4' i j}
      {scs3T3, scs3M1, scs3T4} :=
    FZIOTEF_TRANS _ _ _ (SET_EQ_DIAG_STAB_4M4_p33)
      (FZIOTEF_BOTH_p33 {scsStabDiagV39 scs4M4' 0 2} {scsStabDiagV39 scs4M4' 1 3}
        {scs3T3, scs3M1, scs3T4}
        (FZIOTEF_TRANS _ _ _ (SCS_4M4_SLICE_02_p33)
          (FZIOTEF_BOTH_p33 {scs3T3} {scsPropEquV39 scs3M1 1} {scs3T3, scs3M1, scs3T4}
            (SING_PAD_p33 scs3T3 _ (Set.mem_insert _ _) hisM)
            (pe_3M1_pad_p33 (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hisM)
            hisM))
        (FZIOTEF_TRANS _ _ _ (SCS_4M4_SLICE_13_p33)
          (FZIOTEF_BOTH_p33 {scsPropEquV39 scs3T4 2} {scs3T4} {scs3T3, scs3M1, scs3T4}
            (pe_3T4_pad_p33 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) hisM)
            (SING_PAD_p33 scs3T4 _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
              hisM)
            hisM))
        hisM)
  refine FZIOTEF_TRANS _ _ _ (SCS_4M4_ARROW_SCS_4M7_STAB_4M4_p33) ?_
  refine FZIOTEF_TRANS _ _ _
    (FZIOTEF_UNION _ _ _ _ (REFL_SING_p33 scs4M7 is_scs_4M7_p33) hstab) ?_
  exact FZIOTEF_SUBSET_p33 _ _
    (by intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at ht ⊢
        tauto)
    hisT

/-- HOL `BB_4M5_IMP_BB_4M8` (AUEAHEH.hl:2712).  DISCHARGED 2026-09-20:
pointwise class comparison of the `4M5'`/`4M8` tables (the `cstab` diag
slots of `4M8` come from `hdiag`; b-tables agree class-by-class). -/
theorem BB_4M5_IMP_BB_4M8_p33 (v : ℕ → V3) (hbb : BBsV39 scs4M5' v)
    (hdiag : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) :
    BBsV39 scs4M8 v := by
  have hdiag' : ∀ i j, scsDiag 4 i j → cstab ≤ dist (v i) (v j) :=
    fun i j hd => le_of_lt (hdiag i j hd)
  refine BB_mono_p33 _ _ v hbb rfl ?_ ?_
  · intro i j
    have hbnd := (hbb.2.2.1 i j).1
    simp only [scs4M8, scs4M5', mkUnadornedV39, funlistV39, psort] at hbnd ⊢
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hi4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hj4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hi4 with hi | hi | hi | hi <;> rcases hj4 with hj | hj | hj | hj <;>
      simp only [hi, hj] at hbnd ⊢ <;> simp [assocdV39] at hbnd ⊢ <;>
      first | exact hbnd |
        exact hdiag' i j (by rw [EXPAND_DIAG_4V_p33]; omega) | exact le_refl _
  · intro i j
    simp only [scs4M8, scs4M5', mkUnadornedV39, funlistV39, psort]
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;> simp [assocdV39, h, h']

/-- HOL `MM_4M5_IMP_4M8` (AUEAHEH.hl:2729). Proved modulo
`BB_4M5_IMP_BB_4M8_p33`. -/
theorem MM_4M5_IMP_4M8_p33 {v : ℕ → V3} (hv : v ∈ MMsV39 scs4M5')
    (hdiag : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) :
    MMsV39 scs4M8 ≠ ∅ :=
  XWNHLMD_MM_p33 scs4M5' scs4M8 v is_scs_4M5_p33 is_scs_4M8_p33
    SCS_4M5_BASIC_p33 SCS_4M8_BASIC_p33 rfl hv
    (BB_4M5_IMP_BB_4M8_p33 v (MMs_imp_BBs_p33 hv) hdiag)
    (by norm_num [scs4M5', scs4M8, mkUnadornedV39])

/-- HOL `BB_4M5_IMP_BB_STAN_4M5` (AUEAHEH.hl:2745). -/
theorem BB_4M5_IMP_BB_STAN_4M5_p33 (v : ℕ → V3) (i j : ℕ) (hbb : BBsV39 scs4M5' v)
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    BBsV39 (scsStabDiagV39 scs4M5' i j) v :=
  BB_STAN_p33 scs4M5' is_scs_4M5_p33 v i j hbb hc

/-- HOL `MM_4M5_IMP_STAB_4M5` (AUEAHEH.hl:2808). -/
theorem MM_4M5_IMP_STAB_4M5_p33 {v : ℕ → V3} (i j : ℕ) (hv : v ∈ MMsV39 scs4M5')
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    MMsV39 (scsStabDiagV39 scs4M5' i j) ≠ ∅ :=
  MM_STAN_p33 scs4M5' is_scs_4M5_p33 SCS_4M5_BASIC_p33 i j
    (show scsDiag scs4M5'.k i j from hd) (STAB_4M5_SCS_p33 i j hd) hv hc

/-- HOL `SCS_4M5_ARROW_SCS_4M8_STAB_4M5` (AUEAHEH.hl:2365). Proved modulo
`BB_4M5_IMP_BB_4M8_p33`. -/
theorem SCS_4M5_ARROW_SCS_4M8_STAB_4M5_p33 :
    scsArrowV39 {scs4M5'}
      ({scs4M8} ∪ {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M5' i j}) :=
  ARROW_SPLIT_p33 scs4M5' scs4M8 _ is_scs_4M8_p33
    (by intro t ht
        obtain ⟨i, j, hd, rfl⟩ := ht
        exact (STAB_4M5_SCS_p33 i j hd).1)
    (fun v hv hall => MM_4M5_IMP_4M8_p33 hv hall)
    (by intro v hv hdiag
        obtain ⟨i, j, hd, hc⟩ := hdiag
        exact ⟨scsStabDiagV39 scs4M5' i j, ⟨i, j, hd, rfl⟩,
          MM_4M5_IMP_STAB_4M5_p33 i j hv hd hc⟩)

/-- HOL `SET_STAB_4M5` (AUEAHEH.hl:2436). -/
theorem SET_STAB_4M5_p33 :
    {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M5' i j} =
      {x | ∃ i j, scsDiag 4 (i % 4) (j % 4) ∧
        x = scsStabDiagV39 scs4M5' (i % 4) (j % 4)} :=
  SET_STAB_GEN4_p33 scs4M5' is_scs_4M5_p33 K_SCS_4M5_p33

/-- HOL `EXPAND_STAB_DIAG_4M5` (AUEAHEH.hl:2440). -/
theorem EXPAND_STAB_DIAG_4M5_p33 :
    {x | ∃ i j, j % 4 = (i % 4 + 2) % 4 ∧ x = scsStabDiagV39 scs4M5' (i % 4) (j % 4)} =
      {x | ∃ i, i < 4 ∧ x = scsStabDiagV39 scs4M5' (i + 2) i} :=
  EXPAND_STAB_DIAG_4_p33 scs4M5' is_scs_4M5_p33 K_SCS_4M5_p33

/-- HOL `SET_EQ_DIAG_STAB_4M5` (AUEAHEH.hl:2447). -/
theorem SET_EQ_DIAG_STAB_4M5_p33 :
    scsArrowV39 {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M5' i j}
      {scsStabDiagV39 scs4M5' 0 2, scsStabDiagV39 scs4M5' 1 3} :=
  SET_EQ_DIAG_STAB_GEN4_p33 scs4M5' is_scs_4M5_p33 SCS_4M5_BASIC_p33 K_SCS_4M5_p33
    (fun i j hd => by rw [a_diag_4M5_p33 i j hd]; exact two_h0_le_cstab_p20)

/-- HOL `PROP_OPP_DIAG_4M5_13` (AUEAHEH.hl:2533).  DISCHARGED 2026-09-20:
`PROP_OPP_DIAG_GEN4_p33` + `funlist_T_p33` reflection sweeps over the `4M5'`
tables. -/
theorem PROP_OPP_DIAG_4M5_13_p33 :
    scsStabDiagV39 scs4M5' 1 3 =
      scsPropEquV39 (scsOppV39 (scsStabDiagV39 scs4M5' 0 2)) 2 :=
  PROP_OPP_DIAG_GEN4_p33 scs4M5' K_SCS_4M5_p33
    (fun i j => by
      have h1 : (4 - ((2 + i) % 4 + 1)) % 4 = 4 - ((2 + i) % 4 + 1) := by omega
      have h2 : (4 - ((2 + j) % 4 + 1)) % 4 = 4 - ((2 + j) % 4 + 1) := by omega
      have h3 : (2 + i) % 4 = (i % 4 + 2) % 4 := by omega
      have h4 : (2 + j) % 4 = (j % 4 + 2) % 4 := by omega
      show funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4 i j =
        funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4 (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1))
      rw [← funlist_mod_p20 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4 i j (by omega),
        ← funlist_mod_p20 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4 (4 - ((2 + i) % 4 + 1))
          (4 - ((2 + j) % 4 + 1)) (by omega), h1, h2, h3, h4]
      have h5 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h6 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;>
        simp [funlistV39, psort, assocdV39])

    (fun i j => by
      have h1 : (4 - ((2 + i) % 4 + 1)) % 4 = 4 - ((2 + i) % 4 + 1) := by omega
      have h2 : (4 - ((2 + j) % 4 + 1)) % 4 = 4 - ((2 + j) % 4 + 1) := by omega
      have h3 : (2 + i) % 4 = (i % 4 + 2) % 4 := by omega
      have h4 : (2 + j) % 4 = (j % 4 + 2) % 4 := by omega
      show funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i j =
        funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1))
      rw [← funlist_mod_p20 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i j (by omega),
        ← funlist_mod_p20 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 (4 - ((2 + i) % 4 + 1))
          (4 - ((2 + j) % 4 + 1)) (by omega), h1, h2, h3, h4]
      have h5 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h6 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;>
        simp [funlistV39, psort, assocdV39])


/-- HOL `STAB_4M5_02_ARROW_4M5_13` (AUEAHEH.hl:2550). Proved modulo
`PROP_OPP_DIAG_4M5_13_p33`. -/
theorem STAB_4M5_02_ARROW_4M5_13_p33 :
    scsArrowV39 {scsStabDiagV39 scs4M5' 0 2} {scsStabDiagV39 scs4M5' 1 3} := by
  rw [PROP_OPP_DIAG_4M5_13_p33]
  have h1 := (STAB_4M5_SCS_p33 0 2 SCS_DIAG_SCS_4M5_02_p33).1
  refine FZIOTEF_TRANS _ {scsOppV39 (scsStabDiagV39 scs4M5' 0 2)} _ ?_ ?_
  · exact YXIONXL2_p33 _ h1 (by decide)
  · exact YXIONXL3_p33 _ 2 (OPP_IS_SCS_p33 _ h1)

/-- HOL `SCS_4M5_SLICE_13` (AUEAHEH.hl:2831).  The half-slice table identity of
`stab 4M5' 1 3` against `scs_3T4`.  DISCHARGED 2026-10-28 (la33-slice-w1):
`LKGRQUI_p27` instance over the `la33slice_half_4M5_13_lo/_hi` record
identities (both halves of the `(1, 3)` slice fold to `scs_3T4`; sorryAx
standing via `LKGRQUI_p27`'s in-ledger roots). -/
theorem SCS_4M5_SLICE_13_p33 :
    scsArrowV39 {scsStabDiagV39 scs4M5' 1 3} {scs3T4} := by
  have mkjF : scs3T4.J 0 (scs3T4.k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs4M5' 1 3)
      scs3T4 scs3T4 1 3 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la33slice_half_4M5_13_lo.symm, la33slice_half_4M5_13_hi.symm⟩
    · show (0.2759 : ℝ) < 0.9
      norm_num
    · show (0.2759 : ℝ) < 0.9
      norm_num
    · show (0.513 : ℝ) ≤ 0.2759 + 0.2759
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · left
      rfl
    · rw [mkjF]
      exact fun hc => False.elim hc
  have har := LKGRQUI_p27 (scsStabDiagV39 scs4M5' 1 3) scs3T4 scs3T4 1 3 0 0 True
    (STAB_4M5_SCS_p33 1 3 SCS_DIAG_SCS_4M5_13_p33).1 SCS_DIAG_SCS_4M5_13_p33 hsl
  rwa [show ({scs3T4, scs3T4} : Set ScsV39) = {scs3T4} from by ext t; simp] at har
  -- DISCHARGES: NEEDS AUEAHEH.hl SCS_4M5_SLICE_13 (LKGRQUI slice identity).

/-- HOL `RYPDIXT` (AUEAHEH.hl:2845). Proved modulo the `4M5'` BB strut and
the slice/opp twins. -/
theorem RYPDIXT_p33 : scsArrowV39 {scs4M5'} {scs4M8, scs3T4} := by
  have hisT : ∀ t ∈ ({scs4M8, scs3T4} : Set ScsV39), isScsV39 t := by
    intro t ht
    rcases ht with h | h
    · subst h; exact is_scs_4M8_p33
    · subst h; exact is_scs_3T4_p33
  have hstab : scsArrowV39
      {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M5' i j} {scs3T4} :=
    FZIOTEF_TRANS _ _ _ (SET_EQ_DIAG_STAB_4M5_p33)
      (FZIOTEF_BOTH_p33 {scsStabDiagV39 scs4M5' 0 2} {scsStabDiagV39 scs4M5' 1 3}
        {scs3T4}
        (FZIOTEF_TRANS _ _ _ (STAB_4M5_02_ARROW_4M5_13_p33)
          (FZIOTEF_TRANS _ _ _ (SCS_4M5_SLICE_13_p33)
            (SING_PAD_p33 scs3T4 _ rfl
              (fun t ht => by
                have h2 := Set.mem_singleton_iff.mp ht
                subst h2
                exact is_scs_3T4_p33))))
        (FZIOTEF_TRANS _ _ _ (SCS_4M5_SLICE_13_p33)
          (SING_PAD_p33 scs3T4 _ rfl
            (fun t ht => by
              have h2 := Set.mem_singleton_iff.mp ht
              subst h2
              exact is_scs_3T4_p33)))
        (fun t ht => by
          have h2 := Set.mem_singleton_iff.mp ht
          subst h2
          exact is_scs_3T4_p33))
  refine FZIOTEF_TRANS _ _ _ (SCS_4M5_ARROW_SCS_4M8_STAB_4M5_p33) ?_
  refine FZIOTEF_TRANS _ _ _
    (FZIOTEF_UNION _ _ _ _ (REFL_SING_p33 scs4M8 is_scs_4M8_p33) hstab) ?_
  exact FZIOTEF_SUBSET_p33 _ _
    (by intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at ht ⊢
        tauto)
    hisT

/-- HOL `BB_4M6_IMP_4T5` (AUEAHEH.hl:2894).  DISCHARGED 2026-09-20: the
`4T5` a-table equals the `4M6'` one verbatim and its b-table is dominated by
the `stab 4M6' 1 3` b-table class-by-class (the `(1,3)` override supplies
the `cstab` slot). -/
theorem BB_4M6_IMP_4T5_p33 (v : ℕ → V3)
    (hbb : BBsV39 (scsStabDiagV39 scs4M6' 1 3) v) : BBsV39 scs4T5 v := by
  refine BB_mono_p33 _ _ v hbb rfl ?_ ?_
  · intro i j
    show funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i j ≤
      dist (v i) (v j)
    exact (hbb.2.2.1 i j).1
  · intro i j
    simp only [scsStabDiagV39, scs4M6', scs4T5, mkUnadornedV39, funlistV39, psort]
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;> simp [assocdV39, h, h']

/-- HOL `MM_4M6_IMP_4T5` (AUEAHEH.hl:2729). Proved modulo
`BB_4M6_IMP_4T5_p33`. -/
theorem MM_4M6_IMP_4T5_p33 {v : ℕ → V3}
    (hv : v ∈ MMsV39 (scsStabDiagV39 scs4M6' 1 3)) : MMsV39 scs4T5 ≠ ∅ := by
  obtain ⟨h1, h2⟩ := STAB_4M6_SCS_p33 1 3 SCS_DIAG_SCS_4M6_13_p33
  refine XWNHLMD_MM_p33 _ scs4T5 v h1 SCS_4T5_IS_SCS_p33 h2 SCS_4T5_BASIC_p33 rfl hv
    (BB_4M6_IMP_4T5_p33 v (MMs_imp_BBs_p33 hv)) ?_
  rw [stab_d_eq_p33]; exact le_refl _

/-- HOL `STAB_4M6_13_ARROW_4T5` (AUEAHEH.hl:2745). Proved modulo
`BB_4M6_IMP_4T5_p33`. -/
theorem STAB_4M6_13_ARROW_4T5_p33 :
    scsArrowV39 {scsStabDiagV39 scs4M6' 1 3} {scs4T5} :=
  ARROW_SING_p33 _ _ SCS_4T5_IS_SCS_p33 (fun v hv => MM_4M6_IMP_4T5_p33 hv)

/-- HOL `PROP_OPP_DIAG_4M6_13` (AUEAHEH.hl:2835).  DISCHARGED 2026-09-20:
`PROP_OPP_DIAG_GEN4_p33` + `funlist_T_p33` reflection sweeps over the `4M6'`
tables. -/
theorem PROP_OPP_DIAG_4M6_13_p33 :
    scsStabDiagV39 scs4M6' 1 3 =
      scsPropEquV39 (scsOppV39 (scsStabDiagV39 scs4M6' 0 2)) 2 :=
  PROP_OPP_DIAG_GEN4_p33 scs4M6' K_SCS_4M6
    (fun i j => by
      have h1 : (4 - ((2 + i) % 4 + 1)) % 4 = 4 - ((2 + i) % 4 + 1) := by omega
      have h2 : (4 - ((2 + j) % 4 + 1)) % 4 = 4 - ((2 + j) % 4 + 1) := by omega
      have h3 : (2 + i) % 4 = (i % 4 + 2) % 4 := by omega
      have h4 : (2 + j) % 4 = (j % 4 + 2) % 4 := by omega
      show funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i j =
        funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1))
      rw [← funlist_mod_p20 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i j (by omega),
        ← funlist_mod_p20 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 (4 - ((2 + i) % 4 + 1))
          (4 - ((2 + j) % 4 + 1)) (by omega), h1, h2, h3, h4]
      have h5 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h6 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;>
        simp [funlistV39, psort, assocdV39])

    (fun i j => by
      have h1 : (4 - ((2 + i) % 4 + 1)) % 4 = 4 - ((2 + i) % 4 + 1) := by omega
      have h2 : (4 - ((2 + j) % 4 + 1)) % 4 = 4 - ((2 + j) % 4 + 1) := by omega
      have h3 : (2 + i) % 4 = (i % 4 + 2) % 4 := by omega
      have h4 : (2 + j) % 4 = (j % 4 + 2) % 4 := by omega
      show funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i j =
        funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4
          (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1))
      rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)]
          (2 * h0) 4 i j (by omega),
        ← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)]
          (2 * h0) 4 (4 - ((2 + i) % 4 + 1)) (4 - ((2 + j) % 4 + 1)) (by omega),
        h1, h2, h3, h4]
      have h5 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h6 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;>
        simp [funlistV39, psort, assocdV39])


/-- HOL `STAB_4M6_02_ARROW_4M6_13` (AUEAHEH.hl:2808). Proved modulo
`PROP_OPP_DIAG_4M6_13_p33`. -/
theorem STAB_4M6_02_ARROW_4M6_13_p33 :
    scsArrowV39 {scsStabDiagV39 scs4M6' 0 2} {scsStabDiagV39 scs4M6' 1 3} := by
  rw [PROP_OPP_DIAG_4M6_13_p33]
  have h1 := (STAB_4M6_SCS_p33 0 2 SCS_DIAG_SCS_4M6_02_p33).1
  refine FZIOTEF_TRANS _ {scsOppV39 (scsStabDiagV39 scs4M6' 0 2)} _ ?_ ?_
  · exact YXIONXL2_p33 _ h1 (by decide)
  · exact YXIONXL3_p33 _ 2 (OPP_IS_SCS_p33 _ h1)

/-- HOL `STAB_4M6_02_ARROW_4T5` (AUEAHEH.hl:2831 region). -/
theorem STAB_4M6_02_ARROW_4T5_p33 :
    scsArrowV39 {scsStabDiagV39 scs4M6' 0 2} {scs4T5} :=
  FZIOTEF_TRANS _ _ _ (STAB_4M6_02_ARROW_4M6_13_p33) (STAB_4M6_13_ARROW_4T5_p33)

/-- HOL `SET_STAB_4M6` (AUEAHEH.hl:2831). -/
theorem SET_STAB_4M6_p33 :
    {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M6' i j} =
      {x | ∃ i j, scsDiag 4 (i % 4) (j % 4) ∧
        x = scsStabDiagV39 scs4M6' (i % 4) (j % 4)} :=
  SET_STAB_GEN4_p33 scs4M6' is_scs_4M6_p33 K_SCS_4M6

/-- HOL `EXPAND_STAB_DIAG_4M6` (AUEAHEH.hl:2835). -/
theorem EXPAND_STAB_DIAG_4M6_p33 :
    {x | ∃ i j, j % 4 = (i % 4 + 2) % 4 ∧ x = scsStabDiagV39 scs4M6' (i % 4) (j % 4)} =
      {x | ∃ i, i < 4 ∧ x = scsStabDiagV39 scs4M6' (i + 2) i} :=
  EXPAND_STAB_DIAG_4_p33 scs4M6' is_scs_4M6_p33 K_SCS_4M6

/-- HOL `SET_EQ_DIAG_STAB_4M6` (AUEAHEH.hl:2842). -/
theorem SET_EQ_DIAG_STAB_4M6_p33 :
    scsArrowV39 {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M6' i j}
      {scsStabDiagV39 scs4M6' 0 2, scsStabDiagV39 scs4M6' 1 3} :=
  SET_EQ_DIAG_STAB_GEN4_p33 scs4M6' is_scs_4M6_p33 SCS_4M6_BASIC K_SCS_4M6
    (fun i j hd => by rw [a_diag_4M6_p33 i j hd])

/-- HOL `SET_STAB_4M6_ARROW_4T5` (AUEAHEH.hl:2894). -/
theorem SET_STAB_4M6_ARROW_4T5_p33 :
    scsArrowV39 {x | ∃ i j, scsDiag 4 i j ∧ x = scsStabDiagV39 scs4M6' i j}
      {scs4T5} :=
  FZIOTEF_TRANS _ _ _ (SET_EQ_DIAG_STAB_4M6_p33)
    (FZIOTEF_BOTH_p33 {scsStabDiagV39 scs4M6' 0 2} {scsStabDiagV39 scs4M6' 1 3}
      {scs4T5} (STAB_4M6_02_ARROW_4T5_p33) (STAB_4M6_13_ARROW_4T5_p33)
      (fun t ht => by
        have h2 := Set.mem_singleton_iff.mp ht
        subst h2
        exact SCS_4T5_IS_SCS_p33))

/-- HOL `BB_4M6_IMP_BB_STAN_4M6` (AUEAHEH.hl:2906). -/
theorem BB_4M6_IMP_BB_STAN_4M6_p33 (v : ℕ → V3) (i j : ℕ) (hbb : BBsV39 scs4M6' v)
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    BBsV39 (scsStabDiagV39 scs4M6' i j) v :=
  BB_STAN_p33 scs4M6' is_scs_4M6_p33 v i j hbb hc

/-- HOL `MM_4M6_IMP_STAB_4M6` (AUEAHEH.hl:2930). -/
theorem MM_4M6_IMP_STAB_4M6_p33 {v : ℕ → V3} (i j : ℕ) (hv : v ∈ MMsV39 scs4M6')
    (hd : scsDiag 4 i j) (hc : dist (v i) (v j) ≤ cstab) :
    MMsV39 (scsStabDiagV39 scs4M6' i j) ≠ ∅ :=
  MM_STAN_p33 scs4M6' is_scs_4M6_p33 SCS_4M6_BASIC i j
    (show scsDiag scs4M6'.k i j from hd) (STAB_4M6_SCS_p33 i j hd) hv hc

end Kepler.Text
