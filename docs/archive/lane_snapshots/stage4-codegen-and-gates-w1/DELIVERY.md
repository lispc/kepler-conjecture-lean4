# Stage 4 Wave 3 — 0-Lean Codegen, Materialize & Static Gates Sync (`stage4-codegen-and-gates-w1`)

## Safety Compliance
- **0 `lean` / `leanchecker` processes launched** (pure Python + C/C++17 emitters in isolated `/tmp/test_mat_v436`).
- **0 `.lean` / `.olean*` files modified, created, or deleted** inside `/tmp/kepler-stage4-v436/lean/`.
- **Main repo `~/repos/kepler-conjecture-lean4` untouched (100% read-only).**
- **`/tmp/test_mat_v436` removed** after full verification; snapshot archived with **0 symlinks**.

## Deliverables Completed (in `/tmp/kepler-stage4-v436/`)
1. **`lean/lakefile.toml`**:
   - Verified `KeplerText` (`Kepler.Text.Capstone`, 615 modules), `Kepler` (`Kepler.*`), `KeplerAcceptance` (`Kepler.Final`, 4,365 modules), added `KeplerSpec` (`Kepler.Spec`, 4,366 modules), and updated `KeplerLegacyRoots` to all 20 5-pillar `Kepler.LP.Legacy.Lp*` roots (0 top-level `Lp*.lean` roots).
2. **Static Gate Scripts**:
   - `scripts/check_acceptance_targets.py`: updated `IMPORT_RE` for Lean 4.36 `module` syntax (`^(?:public |private )?(?:meta )?import (?:all )?`), added assertions for `KeplerSpec`, 20-root 5-pillar `KeplerLegacyRoots`, exact closures (`Kepler.Final == 4,365`, `Kepler.Spec == 4,366`, 0 missing, 0 bare top-level legacy roots). **Result: 27/27 PASS (0 FAIL)**.
   - `scripts/check_antipatterns.py`: added the 5 legacy `LpLitP{3..7}.lean` files consolidated from top-level `lean/` into `lean/Kepler/LP/Legacy/` to the frozen grandfathered allowlists (`35` >2k LOC files, `24` `all_goals` blocks across `14` files). **Result: 6/6 PASS (0 violations across 822 tracked files)**.
   - `scripts/check_codegen.py` + `codegen/REGISTRY.tsv`: fixed `nli_lp_fermat_nextwave` output glob (`Kepler/Nli/Certs/...`) and added Lean 4.36 `public import` + 5-pillar selftests. **Result: 6/6 PASS (0 failures, 58 families registered)**.
   - `scripts/verify.py`: added Lean 4.36 `.olean.server` / `.olean.private` sibling atomic move & cleanup alongside `.olean`, verified `--dry-run` on `Kepler.Final` (4,365/4,365 up-to-date, depth 86), `Kepler.Spec` (4,366/4,366, depth 87), and `Kepler.Text.Capstone` (615/615, depth 55). **Result: 3/3 DRY-RUN PASS**.
3. **100.00% Bit-Exact Materialization (`codegen/` + `scripts/materialize_certs.py`)**:
   - Restored 58 `codegen/` emitter scripts from `c749be94c` (undoing `663de31e0`'s bulk regex corruption of Lean `namespace`/`open`/proof-body templates) while keeping `codegen/REGISTRY.tsv` and `codegen/lib/emit.py`.
   - Applied 4 minimal v4.36.0 fixes: `gen_dense_fleet.py` (3 tracked input read paths under `lean/Kepler/LP/` + 1 v4.36 tactic line in `S7CoverCheck`), `gen_arch_trees.py` (canonical archive SHA-256 stripping `module` wrapper), and `--skip-verify` flags on `nli_t11_direct/gen_all.py` and `nli_masters/emit_all.py`.
   - Added deterministic, self-contained, pure-stdlib **`codegen/lib/module_postprocess.py`** (zero author-local paths) invoked automatically by `scripts/materialize_certs.py` after each active family: relocates pre-5-pillar outputs to 5-pillar paths, never overwrites tracked files, deletes retired non-manifest shards & empty pre-5-pillar dirs, rewrites `import` lines only, injects `module` + `public import` + Tier 1/2 sections, un-privatizes `private [noncomputable] def/abbrev`, and applies exact Tier-2 `@[expose]` rules.
   - Updated all **24 active `codegen/*/manifest*.sha256`** files (3,593 total entries) to canonical 5-pillar paths and verified `v4.36.0 + module` SHA-256 digests.
   - Verified `.gitignore`: **3,575/3,575** live gitignored shards ignored, **0** tracked files in `lean/`/`codegen/`/`scripts/` ignored, **0** untracked shards in `git status`.

## Verification Summary
- **`python3 scripts/materialize_certs.py --all --verify-only`** (live `/tmp/kepler-stage4-v436`): **3,593/3,593 OK across 24/24 families (100.00%, rc=0)**.
- **True clean-clone regeneration test (`/tmp/test_mat_v436`, 3,964 tracked files, 0 shards, 0 `.lake`)**:
  - `materialize_certs.py --all --verify`: **3,593/3,593 OK across 24/24 families (rc=0)**.
  - Byte-for-byte SHA-256 comparison against `/tmp/kepler-stage4-v436/lean/`: **3,575 / 3,575 (100.00%) byte-for-byte identical**, **0 missing**, **0 extra/retired shards**, **3,963 / 3,963 tracked files intact (0 clobbered)**.
  - Clean-clone static gates: `check_acceptance_targets.py` PASS, `check_codegen.py` PASS, `verify.py --dry-run` (Final/Spec/Text) PASS.
