# DELIVERY — ox-atan2-bridge-w1

Lane `ox-atan2-bridge-w1`, 2026-12-03. Base HEAD `0d9a03f94`
(`~/repos/kepler-conjecture-lean4`). Work dir
`/tmp/ox-atan2-bridge-w1`; snapshot `~/c17_backup/lane_snapshots/ox-atan2-bridge-w1`
(0 symlink). Main repo **tracked zero changes** and **zero untracked files**
(`git status --porcelain` empty at delivery; staged modules and their pool
oleans removed).

## 0. Headline

1. **Bridge kit landed** (`Kepler.Text.TaylorCert.OxAtanBridge`, 24 theorems,
   335 lines): the (★) `atan2 → arctan` bridge in the tag-11 `mul`/`inv`
   shape, both sign arms, the three `Δ ≤ 0` clamped-`sqrt` constants
   (`0 / π / 3π/2`) plus `dihXf ≥ 0`, the `lmfun(2.52)` linear branch and
   `lmfun = 0` cutoff, the `h0cut` two-cell cover, `bump ∈ [0, 0.005]` on
   `[h0, hplus]`, the tag-8 arm-1 identity `u·matan(u²) = arctan u`, both
   reciprocal (`|t|>1`) arms, and `Δ ≥ 50` on the rational inner box
   `[2.4627328,2.6508]×[2,2.463509]^5` (via landed `dX_box_ge_wide`).
   **`#print axioms` = standard three for all 24, zero `sorryAx`.**
   (`atn2_eq_arctan` / `dihRadicand_pos` were already landed in
   `Kepler.Nli.Gamma23.Atn2Kit`; the 4.32-pool copy of the former is
   `T11Pilot.Common.atn2_eq_arctan`, which this module imports.)
2. **Pilot cell end-to-end, checker side**: a genuine **413-node**
   `gamma4fgcy` cell certificate for the open debt
   `nliRestBIXPCGW9455898160` on
   `C0 = [2.60,2.6508]×[2.40,2.463509]^5`:
   * 14 `atn2` nodes encoded as tag-11 wide `atan` (`AtanN.dAtanWide`, no
     side condition), `mm1`/`mm2` recomputed from `sol0`/`pi`, `lmfun(y/2)`
     in its linear branch, exact `sqrt` brackets;
   * `checkNLI6 preC cert = true` (kernel `decide`): `[propext]`,
     105.72 s / 11.15 GB;
   * `nliCheckWithX L.tab ⟨cert,hints⟩ = true` (tag 11 + per-cert `Lit7`):
     standard three, 216.29 s / 15.62 GB (file with 5 negatives);
   * `nliValidAWithX` instantiated: `cellValidA` gives
     `ValidA r.f (nliBox nliCert.kit) (nliData nliCert.kit root)` for the
     `sStepX` fold root (kernel fold, standard three, 23.43 s / 7.99 GB);
   * **5 kernel negative controls** all `= false`: landed `nliCheck`
     (no tag 11), wrong `π` `Lit7`, reversed `sqrt` bracket, swapped
     `lo`/`hi`, non-exact `Cover6` split.
3. **Remaining step to the literal cell inequality** (UNRESOLVED in the
   current representation, mechanical, no new math): the function-level
   alignment `(sRoot ...).f = fun y => gamma4fgcy y lmfun`, i.e. the generated
   `f0..f413` chain + `FoldPS fStepPS pshapes` template +
   `Fcert_eq_target` (the landed T11 recipe
   `T11Pilot.AlignKit.sRoot_f_eq_shape` / `leaf_ff_pos`).  The full debt then
   needs a finite cell cover (whole-box Taylor slack is negative:
   centre slack `-0.188`, Hessian up to `|e|≈81` near the low corner).

## 1. Patch

`patch.diff` (58,560 B, `git apply --check` PASS against `0d9a03f94`;
headers `a/lean/... b/lean/...`; pure addition, no existing file touched):

| file | lines | bytes | content |
|---|---:|---:|---|
| `lean/Kepler/Text/TaylorCert/OxAtanBridge.lean` | 335 | 15,177 | 24 bridge lemmas |
| `lean/Kepler/Text/TaylorCert/OxGamma4Cell0Data.lean` | 409 | 30,319 | cell box + 413-node DAG + `cellCheck` |
| `lean/Kepler/Text/TaylorCert/OxGamma4Cell0Check.lean` | 213 | 8,798 | `Lit7`, `nliCheckWithX` pass, 5 negatives |
| `lean/Kepler/Text/TaylorCert/OxGamma4Cell0Valid.lean` | 103 | 4,143 | fold + `ValidA` (`nliValidAWithX`) |

(Generation is whole-file: `scripts/emit_cert.py`, `scripts/emit_check.py`;
the bridge module is hand-written.)

## 2. Reproduction (all numbers measured, logs in `logs/`)

See `Evidence.md` §3 for the exact command sequence.  Island rule: one lean at
a time (`nice -n 19 lake env lean -o /tmp/ox-atan2-bridge-w1/build/...`), the
new oleans copied into the default 4.32 pool for downstream imports
(`cp`, no symlink).

Costs (wall / max RSS / olean):

| stage | wall | RSS | olean |
|---|---:|---:|---:|
| bridge module | 7.00 s | 5.64 GB | 861,840 B |
| DAG + `checkNLI6` | 105.72 s | 11.15 GB | 2,441,368 B |
| `nliCheckWithX` + 5 negatives | 216.29 s | 15.62 GB | 184,344 B |
| `sStepX` fold + `ValidA` | 23.43 s | 7.99 GB | 94,080 B |
| Python emitter (build + exact slack) | 0.32 s | 20 MB | — |

## 3. Per-debt gap table (42 rows)

`gap_table.tsv` (machine-readable; derived from `ox-atan2-encoding-w1`'s
`atan2_map.tsv`).  Summary:

| gap class | count | what is already landed / what is missing |
|---|---:|---|
| tag-11 encoding + `lmfun` linear branch | **36** | bridge lemmas landed; each debt needs its own DAG emit (14/23/9/5/1 `atn2` nodes) + `f`-chain alignment + cell cover |
| tag-11 + `h0cut(2.52)` split cover | **5** (IXPOTPA, PEMKWU, TEWNSCJ, TXQTPVC, QITNPEAv24003532128) | `h0cut_eq_one` / `h0cut_eq_zero` landed; same DAG/alignment/cover gap |
| tag-11 + `bump` range cover | **1** (GLFVCVK4a8328676778, also `h0cut`) | `bump_range` landed; same DAG/alignment/cover gap |
| `Δ ≤ 0` extra constant branches | **7** (FHBVYXZb, IXPOTPA, PEMKWU, QITNPEA5400790175b, QITNPEAv24003532128, TEWNSCJ, TXQTPVC) | three constant-branch lemmas + `dihXf_nonneg` landed; cells with `Δ ≤ 0` still need the sign split in the cover |
| `|t| > 1` (tag-10 impossible) | 24 | tag 11 covers; reciprocal arms landed for any narrow-cell attempt |

None of the 42 is BLOCKED: `unified_status` is 35 `OK` + 7
`OK+DELTA_CASE` (map).  The common missing pieces are (a) per-debt DAG emission
(mechanical, the `C0` template is 413 nodes for the 14-`atn2`/y-box group),
(b) the generated `f`-chain/`FoldPS` alignment (the same mechanical recipe as
`T11Pilot/AlignP.lean`), (c) the cell cover (finite, not built here).

## 4. Honest scope statement

* `cellCheck`, `cellNliCheck`, `cellValidA`, all 24 bridge lemmas and the 5
  negatives are **measured** (`#print axioms` in `logs/`).
* The literal `bank_BIXPCGW9455898160` cell inequality
  (`gamma4fgcy y lmfun > -0.00569` on `C0`) is **not** claimed: the missing
  link is the function alignment named in §0.3.  Whether it is worth
  generating the O(N²) alignment template for one cell (≈2 MB source) is an
  orchestrator call; the checker/`ValidA` side and the semantic bridge lemmas
  are ready for it.
* No `axiom` / `sorry` / `admit` / `native_decide` was added; no statement or
  definition was changed; no `lake build`, no `auto_gate.sh`, no map
  instruments; one lean at a time.
