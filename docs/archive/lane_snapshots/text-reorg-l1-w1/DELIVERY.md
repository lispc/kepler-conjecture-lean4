# DELIVERY — `text-reorg-l1-w1` (Text Layer 1 Reorganization)

- **Base HEAD**: `6388e29d0`
- **Toolchain**: Lean `4.32.2` (default pool)
- **Status**: **COMPLETE / ALL GATES GREEN**
- **Main repo tracked files edited**: **0** (all work performed in isolated APFS clone `/tmp/text-reorg-l1-w1/repo`)

## 1. Summary of Moves (261 root-level T0 files)

Per approved adjustment (strictly honoring Hard Rule 5: zero edits to `Kepler.Text.TameCorrNode` or `lean/Kepler/Text/LP/**`), 3 upstream ancestors of `TameCorrNode` (`TameCorrCard`, `TameCorrList`, `TameCorrFloor`) were excluded alongside `TameCorrNode` so `TameCorrNode.lean`, `TameCorrNode.olean`, and `LP/GeoCore/LpGeoIneq106` remain 100% untouched:

| Target Subdirectory | Count | Scope |
|---|---:|---|
| `Kepler/Text/Tame/Reduction/` | 215 | All 213 `Reduction*.lean` + `T4TheoryA.lean` + `T4TheoryB.lean` |
| `Kepler/Text/Tame/Corr/` | 12 | All `TameCorr*.lean` except `TameCorrNode`, `TameCorrCard`, `TameCorrList`, `TameCorrFloor` |
| `Kepler/Text/Tame/Chain/` | 8 | All 8 `Chain*.lean` |
| `Kepler/Text/Tame/MoreLemma2/` | 9 | All 9 `MoreLemma2*.lean` |
| `Kepler/Text/Tame/Pwssrat/` | 6 | All 6 `Pwssrat*.lean` |
| `Kepler/Text/Local/` | 8 | `LocalAuto13`→`Yxionxl2`, `LocalAuto23Vas`→`JotswixVas`, `LocalAuto30`→`Uaghhbm`, `LocalAuto32`→`Miqmcsn`, `Vas{Arc,Master,Tua}Kit` + `YebwjngKit`→`Vasyyau/` |
| `Kepler/Text/Packing/` | 3 | `PackingAuto16`→`QzyzmjcKizhltl`, `PackingAuto19`→`Upfzbzm`, `PackingConcl`→`PackConcl` |
| **Total** | **261** | **Full table in `moves_261.tsv`** |

## 2. Diff Accounting (`git diff -M HEAD`)

- **316 files changed** (`+1657 / -1653`):
  - **261** `git mv` renames (`23` pure renames + `238` renames with import/compat updates)
  - **53** non-moved `.lean` files (pure `import` line updates across `TameSpine/`, `LocalConcl*`, `TextCapstone`, `Nli.Assembly.Nli`, `Assembly`, `legacy/`, `scripts/`)
  - **2** refreshed index docs (`docs/text-hol-index.md`, `docs/text-hol-index.tsv`, `+281 / -287`)
- **Lean line delta (`+1376 / -1366`)**:
  - **1,343** mechanical `import Kepler.Text.*` line updates (`+1343 / -1343`)
  - **+31 / -21** across the **6 approved dual-toolchain (4.32.2 + 4.36.0) proof-body fixes** (pre-existing Nov-27 4.36-only edits hidden by stale 4.32 `.olean`s):
    1. `Tame/Reduction/Reduction4.lean` (`59c4167e3`, 3 sites, lines 142/174/209): `simp only [..., Bool.false_eq_true, ite_false]` → `simp [...]` (and `exact ih hpz` at line 209) so both 4.32 `bif`/`cond_false` and 4.36 `ite`/`ite_false` reduce cleanly.
    2. `Tame/Reduction/Reduction4Idx.lean` (`6400002d2`, 4 sites, lines 108/125/141/146): same `simp [hbeq*]` dual-compat fix for `List.idxOf_cons`.
    3. `Tame/Reduction/Reduction3Thm5C.lean` (`6400002d2`, 1 site, lines 121–122): `induction N using Nat.strong_induction_on with | ind N ih =>` → `refine Nat.strong_induction_on N (fun N ih => ?_); · intro ...` (case-name-independent across 4.32 `h` and 4.36 `ind`).
    4. `Tame/Reduction/Reduction5Kbwpbhq.lean` (`81919b44b`, 2 sites, lines 65–68, 87–90): pure term proof via `Bool.eq_iff_iff.mpr` + `beq_iff_eq` for `beqProdDerivedEq`, and pure term `calc` proof for `iterateInstEq` (independent of BEq instance defeq across 4.32/4.36).
    5. `Tame/Reduction/Reduction5J5InstBridges.lean` (`aa4271ff1`, 1 site, line 51): pure term `congr (congrArg ...)` proof for `splitAtRecInstEq` (independent of BEq instance defeq).
    6. `Tame/Reduction/Reduction5J5BetweenInst.lean` (`77d72bd65`, 1 site, line 46): `rw [splitAtInstEq a r] <;> cases ...` (closes 0 remaining goals in 4.36 and the 1 remaining goal in 4.32).
  - **+2 / -2** across **2 latent Refactor B3 (`d3c952dfa`) namespace-disambiguation lines** (`Kepler.Text.ListKit.getElem_congr_idx` shadowed Core `_root_.getElem_congr_idx` inside `namespace Kepler.Text.Reduction5`, hidden by stale pre-B3 `.olean`s):
    7. `Tame/Reduction/Reduction5Ml1W2bU.lean:54`: `getElem_congr_idx` → `_root_.getElem_congr_idx`
    8. `Tame/Reduction/Reduction5Ml1W3a.lean:67`: `getElem_congr_idx` → `_root_.getElem_congr_idx`
- **Zero statement / definition / namespace changes**.
- **Zero added `axiom` / `sorry` / `admit` / `native_decide`**.
- **Zero edits to `Kepler/Text/TameCorrNode.lean` or any file under `lean/Kepler/Text/LP/`**.

## 3. Compilation & Verification Gates

- **Dirty modules compiled (topological order, single-file `--threads=1`, slot-guarded)**: **440 / 440 PASS** (`261` moved + `160` `TameSpine` + `4` `LocalConcl*` [`Part01..03` + `LocalConcl`] + `TextCapstone` + `9` thin `LP` shells strictly above `TextCapstone` [0 source edits] + `BatchAPBridge` + `NliKcblrqcSplit` + `Nli` + `Assembly` + `Final`).
  - Total Lean CPU/wall sum: **5,543.7 s (92.4 min)** across 440 modules; median **5.02 s/module**; peak RSS **12,396 MB** (`Kepler.Nli.Assembly.Nli`).
  - `LocalConcl.Part01..03` + `LocalConcl`: all 4 compiled cleanly in 4.32.2 (`64.4s / 37.4s / 37.0s / 4.8s`).
  - `Kepler.TextCapstone`: `25.0s` (6,280 MB); `Kepler.Nli.Assembly.Nli`: `337.9s` (12,397 MB); `Kepler.Final`: `8.9s` (11,116 MB).
  - Stale old-path build artifacts deleted before compilation: **288** files.
- **Axiom probes**:
  - `#print axioms Kepler.Assembly.textCapstone`: `[propext, Classical.choice, Quot.sound]` (**byte-identical** to baseline, 0 `sorryAx`).
  - `#print axioms Kepler.the_kepler_conjecture_e2e`: **589 lines**, MD5 `d97f95f284f8102a61b9d1e59903db03` (**byte-identical** to baseline).
- **Acceptance check**: `python3 scripts/check_acceptance_targets.py` → **`CHECK PASS（0 条 FAIL）`** (`default closure = 886, Final closure = 8666`).
- **Index refresh**: `python3 scripts/gen_text_hol_index.py` → `798 rows (T0=537, T1=150, T2=18, T3=93, HOL-mapped=645/798)`.

## 4. Deliverables & Landing Notes

- **Patch**: `~/c17_backup/lane_snapshots/text-reorg-l1-w1/patch.diff` (and `/tmp/text-reorg-l1-w1/patch.diff`, 427 KB, `git diff -M HEAD`)
- **Compiled `.olean` mirror (440 files, 172 MB, 0 symlinks)**: `/tmp/text-reorg-l1-w1/oleans_out/` (SHA-256 manifest in `oleans_manifest.txt`)
- **Backup snapshot (0 symlinks, no `.lake/`)**: `~/c17_backup/lane_snapshots/text-reorg-l1-w1/` (`patch.diff`, `DELIVERY.md`, `oleans_manifest.txt`, `moves_261.tsv`, `compile_order.txt`, `apply_moves.py`, `compile_all.py`, `run_lean.sh`, `logs/`)
- **Orchestrator landing note**: Remember to delete the 261 old-path `.olean` files from the main pool (`lean/.lake/build/lib/lean/Kepler/Text/<old>.olean` per `moves_261.tsv`) when syncing the 440 new `.olean` files from `/tmp/text-reorg-l1-w1/oleans_out/` (copy-only `rsync -a --update`, 0 symlinks). Also note `Nli.lean` in the main repo may have newer debt-closing commits since `6388e29d0`, so `Nli.lean`'s 3 moved-import lines (`TameCorrMain`, `Reduction5J5JcajyduFinal`, `PackingConcl`) will apply cleanly or trivial-rebase and `Nli`/`Assembly`/`Final` should be recompiled against main HEAD as usual.
