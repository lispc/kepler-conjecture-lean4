# Delivery Report — Lane `hlp-h2b-m25-close-w1` (Phase H2b: `LpSplitTauPent` + Unconditional 462-Graph M2.5 Fleet)

- **Date**: 2026-12-10
- **Toolchain**: Lean 4.32.2 (`--threads=1`, `nice -n 19`, 5-slot guarded, strictly single-lane `<= 1` `lean` process)
- **Trust Boundary**: **PURE STANDARD THREE** (`[propext, Classical.choice, Quot.sound]`), **0 `sorryAx`**, **0 `admit`**, **0 `axiom`**, **0 `native_decide`** across all 298 official `.lean` files (`32,612` lines).
- **Main Repo Isolation**: Zero modifications to main repo tracked files or `.lake`; `Kepler/Text/LP/M25/Pins/` and `PinNegCtl.lean` untouched; 0 symlinks across isolated pools and snapshot.

---

## Part 1 — General-`E` `quad_pro` Face-Tau Wrapper & Unconditional Pent Splits (`LpSplitTauPent.lean`)

- **File**: `src/Kepler/Text/LP/GeoCore/LpSplitTauPent.lean` (`925` lines, `1.38 MB` `.olean`, `rc = 0`, `7.48 s`, `5.97 GB` RSS)
- **Key Theorems (all pure Standard Three)**:
  - `ineq_tau4_pro_tauVEF_gen`: General-`E` (non-`ESTD`) `quad_pro` face-tau nonnegativity wrapper (`tauVEF_p2 ≥ 0`) for any 4-cycle face produced after cutting one diagonal of a pentagon, via `ncard_vPrime_eq_face_gen` + `tauFun_ePrime_eq_tauVEF_gen` + `tauB4h` / `ineq_tau4_pro_tauVEF`.
  - `lpTau_split5_one_diag_ctx` & `lpTau_split5_two_diags_ctx`: General-`E` `LpTau` preservation across single-diagonal (`lpCondTrans1`) and double-diagonal (`lpCondTrans2`) pentagon cuts.
  - `TreeOKGeo.splitPentUncond`: Unconditional upgrade of `TreeOKGeo.splitPent` discharging all `htau1`/`htau2` hypotheses internally — closing **50 / 50 pent splits** (joining **815 / 815 quad splits** = **865 / 865 = 100.0% of all M2.5 split nodes unconditionally**).
  - `pilot211486284142_treeOKGeo_uncond` & `pilot211486284142_refutation_uncond`: Real pent-split pilot `211486284142` re-verified with **ZERO** remaining face-tau hypotheses.
- **Part 1 Negative Control**: `probes/ProbeNegCtl_Part1.lean` (`rc = 1`, `4.65 s`) — fake pentagon `[0, 1, 2, 3, 5]` on `g211486284142` cleanly rejected by `decide`.

---

## Part 2 — Full 462-Graph M2.5 Face-Only Unconditional Fleet (`Kepler.Text.LP.M25.Fleet.*`)

### Architecture
1. **Zero-Mathlib Kernel Checker (`M25CheckCore.lean`, `821` lines, `forbid_heavy_imports=True`)**:
   - Extends `M3CheckCore` with a general-`E` `PathState` tracker (quad/pent `u2splitFacesAt`, `oldFace` / `diag3` / `diagS8` / `stdEdge` edge-class maps), `GraphCache2` (O(log n) balanced `LTree` dart & face maps), 100 M3 families + 50 M2 families (`M2Fam`), `checkM25GeoLeaf` (both bound `infeas = false` and Farkas `infeas = true`), and `checkM25Tree` (verifying every split precondition + every leaf via `by decide +kernel`).
2. **One-Time General-`E` Soundness Bridge (`10` modules, `~12.5k` lines, `53.39 MB` `.olean` incl. Part 1 & `M25CheckCore`)**:
   - `M25PathStateSound.lean`: `buildGraphCache2_sound` + `PathStateValid` invariant across `root` / `stepQuad` / `stepPent`.
   - `M25CheckSoundM3A.lean`, `M25CheckSoundM3B.lean`, `M25CheckSoundM3Geo.lean`: All 100 `M3Fam` row alignments + general-`E` geometric supplies (`m3Row_sound_geo`).
   - `M25CheckSoundM2d3.lean`, `M25CheckSoundM2AlignA.lean`, `M25CheckSoundM2AlignB.lean`, `M25CheckSoundM2Geo.lean`, `M25CheckSoundM2Disp.lean`: All 50 `M2Fam` row alignments + general-`E` geometric supplies (35 `dart3` + 15 non-`dart3`: `yy11..15`, `ineq104/73/74/105`, `ineq118`, `tauB4h`, `tau5h`, `perimZ`, `crossdiag`, `yapex_sup_flat`) -> `m2Row_sound_geo`.
   - `M25CheckSound.lean`: `checkM25GeoLeaf_sound` (bound + infeasible) and master **`treeOKGeo_of_checkM25Tree`** connecting zero-Mathlib `checkM25Tree L cert = true` + 1-line `certMatchesTree cert t = true` directly to unconditional `TreeOKGeo faceSplitStep cgU2 ⟨L⟩ (fun st => st.std = true) t`.
3. **Full 462-Graph Generated Fleet (`gen/gen_m25_fleet.py` + `gen/run_fleet.py`, ADR-10 compliant)**:
   - **275 zero-Mathlib Core files** (`Kepler/Text/LP/M25/Fleet/Core/B{000..230}Core.lean`, plus `C{0..3}Core` chunks for the 16 graphs with `>25` leaves; max `25` leaves/file, max `73` lines/file, `forbid_heavy_imports=True`, `noncomputable def`, per-leaf `by decide +kernel`).
   - **10 thin Sound waves** (`Kepler/Text/LP/M25/Fleet/Waves/W{00..09}Sound.lean`, 39–47 graphs each).
   - **Master module** (`Kepler/Text/LP/M25/Fleet/M25All462.lean`): exports `m25FaceOnlyLists` (`length = 462`, every graph verified verbatim in `ArchiveData`: `186 Quad + 263 Pent + 13 Hex`), `m25All462_treeOKGeo`, `m25All462_lpGraphCertifiedGeo`, and `m25All462_refutation`.

### Coverage & Measured Compile Metrics
| Component | Files | Graphs | Terminals | Splits | CPU Time | Wall Time | Peak RSS | Avg RSS | `.olean` Size |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Zero-Mathlib Core Fleet | 275 | 462 / 462 | 4,222 (4,181 bound + 41 infeas) | 865 (815 quad + 50 pent) | **2.790 CPU·h** (10,044.1 s, **2.379 s/leaf**) | 10,081.8 s | **3.26 GB** | 2.19 GB | **109.18 MB** |
| Thin Sound Waves (`W00..W09`) | 10 | 462 / 462 | — | — | **0.014 CPU·h** (50.5 s) | 52.6 s | 5.93 GB | 5.93 GB | **3.71 MB** |
| Master `M25All462.lean` | 1 | 462 / 462 | — | — | 4.5 s | 4.6 s | 6.02 GB | 6.02 GB | **0.08 MB** |
| Engine + Part 1 (`12` modules) | 12 | — | — | — | ~2.7 min | ~2.7 min | 6.02 GB | — | **53.39 MB** |
| **Grand Total** | **298** | **462 / 462 (100%)** | **4,222 / 4,222 (100%)** | **865 / 865 (100%)** | **2.805 CPU·h** (fleet) | **~2.82 h** | **3.26 GB** (Core) / **6.02 GB** (Sound) | — | **166.36 MB** |

### Part 2 Negative Controls (`probes/ProbeNegCtl_Part2.lean`)
- `negctl_2a_rejects_empty`: empty-row leaf on real graph `46026013883` evaluates `checkM25Tree ... = false` (proved by `decide +kernel`).
- `negctl_2b_rejects_swapped_split`: swapped quad split vertices `[0,2,1,3]` evaluate `certMatchesTree ... t46026013883 = false` (proved by `decide`).
- `negctl_2c_must_fail`: claiming `checkM25Tree L46026013883 badCert_empty = true := by decide +kernel` fails cleanly with `rc = 1` (`Tactic decide proved that the proposition ... is false`).

---

## Verbatim Standalone `#print axioms` (`probes/ProbeAxioms_Final.lean`, `rc = 0`, `4.13 s`)

```text
'Kepler.Text.LP.GeoCore.SplitTauPent.ineq_tau4_pro_tauVEF_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTauPent.lpTau_split5_one_diag_ctx' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTauPent.lpTau_split5_two_diags_ctx' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTauPent.TreeOKGeo.splitPentUncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTauPent.pilot211486284142_treeOKGeo_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.GeoCore.SplitTauPent.pilot211486284142_refutation_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M25.Fleet.Sound.checkM25GeoLeaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M25.Fleet.Sound.treeOKGeo_of_checkM25Tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M25.Fleet.M25All462.m25FaceOnlyLists_length' does not depend on any axioms
'Kepler.Text.LP.M25.Fleet.M25All462.m25All462_treeOKGeo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M25.Fleet.M25All462.m25All462_lpGraphCertifiedGeo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M25.Fleet.M25All462.m25All462_refutation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## ADR-10 Landing Guide
- **Tracked in git (`<= 20` handwritten/engine files)**:
  - `lean/Kepler/Text/LP/GeoCore/LpSplitTauPent.lean`
  - `lean/Kepler/Text/LP/M25/Fleet/{M25CheckCore,M25PathStateSound,M25CheckSoundM3A,M25CheckSoundM3B,M25CheckSoundM3Geo,M25CheckSoundM2d3,M25CheckSoundM2AlignA,M25CheckSoundM2AlignB,M25CheckSoundM2Geo,M25CheckSoundM2Disp,M25CheckSound,M25All462}.lean`
  - Generator scripts (`codegen/m25_fleet/` from `gen/`) + `manifest_m25_462.sha256`
- **`.gitignore` + Generator + `manifest_m25_462.sha256` (`> 20` generated files)**:
  - `lean/Kepler/Text/LP/M25/Fleet/Core/` (`275` zero-Mathlib Core files)
  - `lean/Kepler/Text/LP/M25/Fleet/Waves/` (`10` thin Sound wave files)
- **Pre-compiled `.olean`s**: Included in `olean/` (`166.36 MB`, 0 symlinks) for immediate verification or landing without recompiling.
