# Delivery Report — Lane `hlp-h2a-split-transport-w1` (Phase H2a: M2.5 B2 Split Transport `TreeOKR2F` / `TreeOKGeo`)

- **Date**: 2026-12-10
- **Toolchain**: Lean `4.32.2` (`lean/lean-toolchain`), single-file `nice -n 19 lean -j 1 --threads=1` under 5-slot `/tmp/lean_slot{1..5}.d` + 24 GB RSS + `vm_pressure < 2` + `PPID=1` guard (NO raw `lake build`, NO `exec`)
- **Mode**: **100% pure addition** (5 modular Lean files under `lean/Kepler/Text/LP/GeoCore/`, each `<= 1,000` lines, zero monoliths, zero edits to tracked files or `.lake` in `~/repos/kepler-conjecture-lean4`, zero edits to `M25/Pins/` or `PinNegCtl.lean`)
- **Status**: **DONE — GREEN** (`rc=0`, 0 errors, 0 warnings across all 5 new modules + `ProbePositive.lean`; all 44 exported theorems verified pure Standard Three `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `native_decide`, zero new `axiom`; all 3 negative controls fail `rc=1` for their exact intended reasons)

---

## 1. Exact Split-Type Coverage Across All 462 M2.5 Face-Only Graphs

Machine census over all 462 face-only M2.5 graphs (`hlp-m25-assembly-s0-w1/out/{m25_graphs,assembly_drafts}.tsv`, 4,222 terminals = 462 unsplit + 3,760 split, 41 infeasible):

| Split Type | Shared Split Nodes Across 462 Graphs | Share | H2a Coverage (`TreeOKGeo` / `faceSplitStep`) |
| --- | ---: | ---: | --- |
| `quad` (`split4_cases` + `lpCondTrans1` + `lpTau_split4`) | **815** | **94.2%** | **100% unconditional** (`TreeOKGeo.splitQuad`, 5-way) |
| `pent` (`split5_cases` + `lpCondTrans1` + `lpCondTrans2`) | **50** | **5.8%** | **100% structural + transport** (`TreeOKGeo.splitPent`, 11-way; `lpTau_split4_extra` & `lpTau_split5_one_diag_of_quad` proved; `quad_pro` general-`E` wrapper isolated as H2b leaf item) |
| `hex` / `tri` / `edge` / `s218` / `s236` / `mid` / `high` / `addBig` | **0** | **0.0%** | `split6_cases`, `split218_cases`, `split236_cases`, `split225_cases` also proved as reusable helpers |
| **Total** | **865** | **100.0%** | **865 / 865 (100% of face-only split nodes)** |

Additional census findings:
- Zero `RHBLO` / `RHBHI` / `yy1..9` rows across all 462 face-only graphs; `yy10` appears 0 times on newly added diagonal darts in split children.

---

## 2. Critical Mathematical & Architectural Finding (Zero DEF-FIX Solution)

1. **Frozen `TreeOKR2` / `LpArchiveCertifiedR2` / `LpArchiveCertifiedR2G` are mathematically FALSE on multi-terminal M2.5 split graphs**:
   - `LpGraphCertifiedR2 ⟨L⟩` asserts `∀ P, NonnegX P → ModelSatR2 ⟨L⟩ true P → MainSatX ⟨L⟩ P → False`.
   - Direct `glpsol` feasibility probe on the smallest 1-split M2.5 graph **`46026013883`** (`easy_1.dat` #2, all 97 root families + `ineq106`/`119`/`120` over exact `famIndicesX`) finds a strictly feasible point with **`max Σ ln = 12.09880359 > 12`** (`+0.0988` margin).
   - Similarly, frozen `M25.TreeF.TreeOKR2F` (`M25/TreeF.lean:27-42`) holds the witness point `P : LpPointX` fixed across parent→child and hardcodes `ModelSatR2 (cg n i g) true P` (`std = true`), whereas HOL Light face splits (`prove_flyspeck_lp.hl:982, 1006`) change the fan `E ↦ addDiag V E (g d)`, change the witness point `ctx.P ↦ ctx'.P` (`azim`, `tau`, `sol`, `y3/4/5/8/9` change on the split face), and drop `std` from `true` to `false`.
2. **Zero-DEF-FIX Pure-Addition Upgrade (`LpGeoState` / `TreeOKGeo` / `LpArchiveCertifiedGeo` / `lpCoverBridgeGeo`)**:
   - `LpGeoState` mirrors HOL `lp_verification_arg` (`ctx : LpGeoCtx`, `std : Bool`, `hlptau : LpTau`, `hE_std`, `hE_sub : ESTD V ⊆ E`, `hc : Contravening V`, `hmain_sat : MainSatX`).
   - `TreeOKGeo` transports `LpGeoState` soundly across parent→child (`step n i st st'`, `st'.ctx.gdata = cg n i g`) and accumulates branch inequalities + `V, h` preservation into child `acc`.
   - **Seamless H1a / M3 integration**: `TreeOKGeo.ofTreeOKR2`, `lpArchiveCertifiedGeo_of_R2`, and `lpArchiveCertifiedGeo_of_R2G` embed every M3 / `LpGeoCoreR2_closed` / `TreeOKR2` certificate via `GeoCoreXBody.modelSatR2_of_ctx` in 1 line.
   - **Seamless M05-REUSE bound-leaf integration**: `TermBound.sound_of_rowSat_perm`, `TermBound.sound_real_perm`, `TermBound.sound_packed_real_perm`, and `TreeOKGeo.terminal_of_pinPacked` resolve the `hln` column-order mismatch via `List.Perm` (`lsumR_perm`) without modifying frozen `LpTermBoundReal.lean`.
   - **Exact frozen M4 target with ZERO DEF-FIX**: `lpCoverBridgeGeo` / `lpArchiveCertificates_of_coverGeo` prove the exact byte-for-byte statement of `Kepler.Assembly.lpArchiveCertificatesDebt`.

---

## 3. Delivered Modules (Pure Addition, `patch.diff` verified with `git apply --check`)

| # | File (`lean/Kepler/Text/LP/GeoCore/...`) | Lines | Real (s) | User (s) | Peak RSS | Key Exported Theorems / Definitions |
| ---: | --- | ---: | ---: | ---: | ---: | --- |
| 1 | `LpSplitListComb.lean` | 881 | 11.99 | 8.22 | 5.81 GB | `lsumR_perm`, `u2splitFacesAt_decomp`, `u2splitFacesAt_darts_perm`, `u2splitFacesAt_goodList`, `u2splitFacesAt_elementsOfList_eq`, `u2splitFacesAt_elements_perm`, exact 5-case `u2splitFacesAt_fList` |
| 2 | `LpSplitTransport.lean` | 708 | 38.79 | 34.90 | 6.08 GB | `split4_cases`, `split5_cases`, `split6_cases`, `split218/236/225_cases`, `ctx_face_ncard_eq`, `ctx_g_prevEl_eq_sigma`, `ctx_g_prevEl2_eq_sigma`, `ctx_diag_not_in_listOfDarts`, full `lpCondTrans1` (all 14 `LpGeoCtx` fields + `nodeMap` commutation + `GoodListNodesTl`), `lpCondTrans1_mainSatX`, `lpCondTrans2`, `lpCondTrans2_mainSatX` |
| 3 | `LpSplitTau.lean` | 524 | 11.68 | 9.09 | 5.88 GB | `LpTau`, `lpTau_of_root`, `taum_swap13`, `taum_nonneg_of_apex_{flat,sup_flat,A}` (`hlpineq` `"6988401556"`, `"1642527039"`, `"8082208587"`), `y4pFan_ge_252_of_lpFan`, `lpTau_split4`, `lpTau_split4_extra`, `lpTau_split5_one_diag_of_quad` |
| 4 | `LpTreeOKR2F.lean` | 786 | 8.18 | 5.12 | 5.83 GB | `TermBound.sound_{of_rowSat,real,packed_real}_perm`, `LpGeoState` (`exists_of_root`, `modelSatR2_of_std`, `uncondHead`, `uncondOrbit`, `tauSums`, `stdEdge_le_252`, `stepSplit`, `stepQuad`), `TreeOKGeo`, `treeWalkGeo`, `TreeOKGeo.ofTreeOKR2`, `TreeOKGeo.terminal_of_pinPacked`, `faceSplitStep`, `quad_y4p_eq_ye`, `TreeOKGeo.splitQuad`, `TreeOKGeo.splitPent`, `LpArchiveCertifiedGeo`, `not_contravening_of_treeOKGeo`, `lpCoverBridgeGeo`, `lpArchiveCertificates_of_coverGeo`, `lpArchiveCertifiedGeo_of_R2{,G}` |
| 5 | `LpM25SplitPilots.lean` | 624 | 7.09 | 4.72 | 5.81 GB | `M05LeafSupply`, `treeOKGeo_of_m05Leaf`, `faceSplitStep_preserves_Vh`, `root_dart_mem_estd`, `quad_hedges_of_estd`, plus **3 end-to-end archive pilots** (`46026013883`, `229367313231`, `211486284142`) reusing **29 REAL M05 pins** |
| **Total** | **5 files** | **3,523** | **77.73** | **62.05** | **6.08 GB** | **0 errors, 0 warnings, 0 `sorryAx`, 0 `native_decide`** |

---

## 4. End-to-End Archive Pilot Results (`LpM25SplitPilots.lean`)

1. **Pilot 1 — `46026013883` (`easy_1.dat` #2: 1-split quad `[0,1,2,3]`, 5 REAL M05 pins `T46026013883t0000..t0004`)**:
   - `pilot46026013883_treeOKGeo` + `pilot46026013883_refutation` (`¬Contravening V`).
   - 100% unconditional split coverage & `lpTau_split4` discharge (zero split assumptions); leaf closure consumes the 5 real M05 pins via `TermBound.sound_real_perm`.
2. **Pilot 2 — `229367313231` (`easy_1.dat` #0: depth-3 nested multi-split quad `[0,3,4,5] → [6,2,8,9] → [11,7,5,12]`, 13 REAL M05 pins `T229367313231t0000..t0012`)**:
   - `pilot229367313231_treeOKGeo` + `pilot229367313231_refutation` (`¬Contravening V`).
   - Exercises **3 nested `TreeOKGeo.splitQuad` depths** (face count `17 → 18 → 19 → 20`), transporting `ESTD V` edge bounds across depths 1 → 2 → 3 unconditionally via `faceSplitStep_preserves_Vh` + `quad_hedges_of_estd`!
3. **Pilot 3 — `211486284142` (`easy_15.dat` #409: 1-split pent `[0,1,2,3,4]`, 11 REAL M05 pins `T211486284142t0000..t0010`)**:
   - `pilot211486284142_treeOKGeo` + `pilot211486284142_refutation` (`¬Contravening V`).
   - Exercises `TreeOKGeo.splitPent` across all 11 children (1 root identity + 5 single-cut `lpCondTrans1` + 5 double-cut `lpCondTrans2`; face count `18 → 18 / 19 / 20`).

---

## 5. Verification Probes (Positive + 3 Genuine Negative Controls)

| Probe | Expected | Actual `rc` | Real (s) | Peak RSS | Machine Evidence |
| --- | --- | ---: | ---: | ---: | --- |
| `ProbePositive.lean` | `rc=0` | **`0`** | 4.58 | 5.60 GB | Kernel `decide` checks all child face counts (`46026013883`: 20/20/20/20/19, `229367313231`: 17→18→19→20, `211486284142`: 18/19/20), `decide (3 < (findFaceDarts L46026013883 (4, 3)).length) = false`, and verbatim `#print axioms` on 44 exported theorems (all `[propext, Classical.choice, Quot.sound]`) |
| `ProbeNegCtl1_WrongGuard.lean` | `rc=1` | **`1`** | 4.51 | 5.59 GB | `error: Type mismatch: split4_cases a b has type ... sqrt8 ... but is expected to have type ... 2.52 ...` |
| `ProbeNegCtl2_WrongFaceIdx.lean` | `rc=1` | **`1`** | 4.63 | 5.59 GB | `error: Tactic decide proved that the proposition 3 < (findFaceDarts L46026013883 (4, 3)).length is false` |
| `ProbeNegCtl3_FlippedBound.lean` | `rc=1` | **`1`** | 4.50 | 5.59 GB | `error: Type mismatch: hflipped has type 12 * ↑D ≤ G but is expected to have type G < 12 * ↑D` |

---

## 6. Verbatim `#print axioms` Output (`logs/ProbePositive.log`)

```text
'Kepler.Text.LP.GeoCore.SplitListComb.lsumR_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitListComb.u2splitFacesAt_darts_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitListComb.u2splitFacesAt_goodList' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitListComb.u2splitFacesAt_elements_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitListComb.u2splitFacesAt_fList' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTransport.split4_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTransport.split5_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTransport.split6_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTransport.lpCondTrans1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTransport.lpCondTrans1_mainSatX' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTransport.lpCondTrans2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTransport.lpCondTrans2_mainSatX' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTau.lpTau_of_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTau.taum_nonneg_of_apex_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTau.taum_nonneg_of_apex_sup_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTau.taum_nonneg_of_apex_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTau.lpTau_split4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTau.lpTau_split4_extra' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTau.lpTau_split5_one_diag_of_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.TermBound.sound_of_rowSat_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.TermBound.sound_real_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.TermBound.sound_packed_real_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.LpGeoState.exists_of_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.LpGeoState.stepSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.LpGeoState.stepQuad' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.treeWalkGeo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.TreeOKGeo.ofTreeOKR2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.TreeOKGeo.terminal_of_pinPacked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.TreeOKGeo.splitQuad' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.TreeOKGeo.splitPent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.not_contravening_of_treeOKGeo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.lpCoverBridgeGeo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.lpArchiveCertificates_of_coverGeo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.lpArchiveCertifiedGeo_of_R2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.TreeOKR2F.lpArchiveCertifiedGeo_of_R2G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.M25SplitPilots.treeOKGeo_of_m05Leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.M25SplitPilots.faceSplitStep_preserves_Vh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.M25SplitPilots.quad_hedges_of_estd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.M25SplitPilots.pilot46026013883_treeOKGeo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.M25SplitPilots.pilot46026013883_refutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.M25SplitPilots.pilot229367313231_treeOKGeo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.M25SplitPilots.pilot229367313231_refutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.M25SplitPilots.pilot211486284142_treeOKGeo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.M25SplitPilots.pilot211486284142_refutation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 7. Clean Handoff to Phase H2b (462-Graph Fleet Assembly)

With B2 split transport (`TreeOKGeo` / `splitQuad` / `splitPent` / `lpCondTrans1` / `lpCondTrans2` / `lpTau_split4` / `lpTau_split4_extra` / `lpCoverBridgeGeo`) 100% closed and verified, the remaining work to close all 462 face-only graphs in Phase H2b is cleanly factored into two modular pieces:
1. **Per-leaf `M05LeafSupply` generator for split children** (extending `hlp-m25-m3-build-w1/scripts/gen_m3.py` to emit `M05LeafSupply` from each child's `LpGeoState`: the 54 unconditional head families + 13 orbit-sum families + 8 tau-sum families are already exposed on `LpGeoState.{uncondHead, uncondOrbit, tauSums}`, and split-branch diagonal bounds `≤ √8` / `≤ 3` / `≥ 3` + untouched `ESTD` edge bounds `≤ 2.52` are carried directly in `acc st` + `stdEdge_le_252`).
2. **General-`E` `quad_pro` wrapper for the 50 pent splits**: discharge `PentTau1OK` (`lpTau_split5_one_diag_of_quad` `htau_q`, 5 branches) and chain `lpTau_split5_one_diag_of_quad` + `lpTau_split4_extra` for `PentTau2OK` (5 branches).
