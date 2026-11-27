/-
PackingAuto25: port of `scripts/packing/OXLZLEZ3.hl` (Flyspeck chapter
"packing / OXLZLEZ", T. Hales, 9038 lines; 6 `new_definition`s + 129-theorem
statement surface re-derived here — the file actually carries ~208
declarations: 6 defs + ~202 `prove_by_refinement` theorems + 2 tactic
helpers absorbed into proofs).

FILE MAP (the FINAL packing capstone)
  This is the last file of the packing chain: it proves `OXLZLEZ`,
  `!V. pack_nonlinear_non_ox3q1h /\ ox3q1h /\ packing V /\ saturated V ==>
  cell_cluster_inequality V`, i.e. the cell-cluster inequality, from the
  cc_v11 compressed-model case analysis (PackingAuto3/4: `CcV11`,
  `cc_bool_model_v11`, `cc_real_model_v11`, `GRHIDFA`).  Payload:
  (a) the leaf-ranking gadget: `s_leaf` (the set of leaves on a stem),
      `leaf_rank` (a cyclic azim-increasing parametrization of `s_leaf` by
      `0..n-1`), `gg_mcell`/`azim_mcell` (the gamma-weight and dihedral sums
      over the Marchal cells in one wedge), `cc_4` (wedge has a 4-cell);
  (b) `cc_data_v8`: the compression `cc_v11` of the geometric data of an
      edge `(u0,u1)` — the bridge object between geometry and the
      combinatorial cc_v11 model (PackingAuto3);
  (c) the wedge bookkeeping (CC_4_PROPS, CC_3_PROPS, CC_2_PROPS,
      MCELL{2,3,4}_*, EDGE_IMP_K23), the certified `real_model_*` inequality
      bank per wedge type (quarter, fhbv2, quqy, ztg4, azim1, gaz4/6/9,
      gamma_qx/8/8b/10/11, gamma10/11, pema/pemb, txq, tew, 008, cell23,
      3a/3b, gr, ox3q1h_merge), the three merged numeric inequalities
      IXPOTPA/TXQTPVC/TEWNSCJ, and the endgame: `cc_real_model_data` →
      `CELL_CLUSTER_ESTIMATE_PROPS` → `OXLZLEZ` →
      `PACKING_CHAPTER_MAIN_CONCLUSION` (via `RDWKARC` + `TSKAJXY`).

ENCODING NOTES
  - HOL `real^3` <-> `V3` (Kepler.Geom); `packing` <-> `Packing`;
    `saturated V` <-> `saturated V` (Kepler.Statement); `sum S f` <->
    `setSum` (PackingAuto2:124); `CARD` <-> `Nat.card`/`Set.ncard`.
  - `HAS_SIZE n` <-> `HasSizeP25 s n := s.Finite ∧ s.ncard = n`;
    `IMAGE f (:num) = s_leaf V ul` <-> `f '' Set.univ = s_leaf V ul`.
  - `EL i ul` <-> `elV ul i` (PackingAuto2:131, junk `0`); `SUC i` <-> `i + 1`.
  - `leaf`/`cc_ke`/`cc_cell`/`cc_uh`/`chi_msb` <-> PackingAuto18
    `leaf`/`ccKe`/`ccCell`/`ccUh`/`chiMsb`; `mcell*`, `mcell_set`, `edgeX`,
    `wedge_ge`, `gammaX`, `lmfun`, `critical_weight`, `critical_edgeX`,
    `critical_edge_y`, `beta_bump_v1`, `dihX`, `bump`, `wtcount*_y`, `radV`,
    `mxi`, `hl`, `barV`, `truncate_simplex`, `initial_sublist`, `setSum`,
    `NULLSET` <-> PackingAuto2 kit.
  - cc_v11 model: `CcV11`, `cc_*_v11`, `periodic` <-> PackingAuto3
    (`GRHIDFA_concl` is the interface consumed by `OXLZLEZ`).
  - `pack_nonlinear_non_ox3q1h`, `tsk_hyp` <-> PackingAuto21 (opaque);
    `TSKAJXY` <-> PackingAuto21:1114; `RDWKARC_concl`/`OXLZLEZ_concl` <->>
    PackingAuto2 `*_concl` (sorried conclusions).
  - real toolkit: `dih_x/dih_y/eta_y/gamma3f/delta_x/h0cut` <-> SphereKit +
    PackingAuto21 (`dihXf/dihY/eta_y/gamma3f/deltaX/h0cut`; the sphere.hl kit
    is single-sourced in `Kepler.Text.SphereKit`, atn2-merge plan §5.4 —
    the hub's duplicate defs are gone, and this file imports that module
    explicitly).  `vol4f`/`gamma4fgcy` remain as local `_p25` copies here
    (kept per plan §3; PA20's unsuffixed versions are not re-exported).
  - `_p25` opaque stand-ins (NEEDS upstream bodies):
    `ox3q1hP25` (Oxl_def.hl `ox3q1h`: the certified 4-cardinality gg-sum
      inequality of the cc_v11 real model — inside `cc_real_model_v11`'s
      `n = 4` conjunct; PackagingAuto3 has it only inline; DEF-FIX
      2026-11-06 made the body explicit — see `ox3q1hP25` below),
    2026-10-13 wave: `rad2XP25`/`rad2YP25` left this list — `rad2XP25` is
      re-pointed to the verbatim `IneqClosureDefs.rad2X` (sphere.hl:271-273),
    `beta_bumpA_yP25` (Merge_ineq.hl `beta_bumpA_y`, the y-space bump),
    `c2089/c1946` need certified interval bounds (`Flyspeck_constants.calc`).
  - `MOD_INJ1_ALT` is `MOD_INJ1_ALT_p25` here (name taken by
    PackingAuto3:445 with an equivalent statement).
-/

import Kepler.Text.Polytope
import Kepler.Text.PackingAuto2
import Kepler.Text.PackingAuto3
import Kepler.Text.PackingAuto4
import Kepler.Text.PackingAuto18
import Kepler.Text.PackingAuto21
import Kepler.Text.PackingAuto24
import Kepler.Text.SphereKit
import Kepler.Statement
import Mathlib
import Kepler.Text.PackingAuto25.Part01
import Kepler.Text.PackingAuto25.Part02
import Kepler.Text.PackingAuto25.Part03

set_option maxHeartbeats 5000000

