# DELIVERY.md — `t11-bfarm-pilot-w1` (T11 B-Farm Direct Calibration Pilot)

Date: 2026-11-30  
User approval: 「先 1 条 B-farm 直发标定 pilot：发」(2026-11-30)  
Toolchain: Lean **4.32.2** (`leanprover--lean4---v4.32.2`, `f3b06c705e6c85f5314019d5d3baab0fec5b580c`) + Mathlib `905b95818eb3`  
Main repo HEAD: `8a713f796f74d86b5eae54b96f5c9bef4299a1b2`  
Workspace: `/tmp/t11-bfarm-pilot-w1/` (copy-only APFS clone of `lean/.lake-432/build/lib/lean`, 0 symlinks)  
Snapshot: `~/c17_backup/lane_snapshots/t11-bfarm-pilot-w1/` (0 symlinks)  
**Main repo tracked changes**: **ZERO** (`git status --porcelain` empty at start & finish). No `lake build`, no `auto_gate.sh`, no reachability map tools, **`certtm` untouched (remains hold)**, `≤1` Lean process in lane with `orch_guard` before every compile.

---

## 0. Executive Verdict

| Item | Result | Evidence |
|---|---|---|
| **Primary goal — Calibration** | **COMPLETE (PASS)** | `CALIBRATION.md`: full 110/110 leaf distribution (`37.23 s` mean / `38.02 s` med CPU, `7.07 GiB` med RSS, `1.1633 CPU·h` total = **54.0× HOL azure**), 48-entry B-farm projection (`2.3k–4.7k CPU·h`, fast-win 28 entries ≈ `205 CPU·h`), 35-template extrapolation (`99k–179k CPU·h` → `BUDGET_EXHAUSTED` under unaccelerated single-host representation) |
| **Selected entry** | **`7881254908`** (`taum > 0.696 - 2*0.11`, `main_estimate_ineq.hl:1802`, `LocalAuto1.lean:1378`) | Median rank idx 20/48, 5 free dims (modal), `taum` operator (58.3% of B-farm & 100% of 35-template family), 110 leaves (0 unclosed, inv-guarded) |
| **End-to-end kernel proof** | **PASS (117/117 Lean 4.32.2 modules rc=0, 0 errors)** | `Kepler.Text.TaylorSecond.NLI6.T11Pilot.mainEstimate_7881254908_proved : Kepler.Text.mainEstimate_7881254908`; independent `Probe788.lean` rc=0, `[propext, Classical.choice, Quot.sound]`, **0 `sorryAx`**, **0 `native_decide`** |
| **Bonus — `Assembly/Nli.lean` wiring (`85→84`)** | **PROOF READY; CO-IMPORT BLOCKED ON UPSTREAM `Wt0MatanData` COLLISION** | `wiring_nli.diff` (`git apply --check` PASS, statement line frozen verbatim, `nliT11_*` sorry `85→84`), blocked on 4.32 island compile (`logs/07_Nli.out`) by pre-existing 17-FQN collision between `lean/Wt0MatanData.lean` (imported by `NLI6/Jet6.lean:25`) and `Wt0W/Wt0MatanData.lean` (imported by `Nli.lean` via `Wt0W.BankWt0W`). **Same blocker applies to C549 G5!** |
| **`patch.diff`** | **PASS (`git apply --check` rc=0)** | 117 purely additive files (`lean/Kepler/Text/TaylorSecond/NLI6/T11Pilot/*.lean`), `+27,251 / -0` lines, PR-71 `@@` hunk headers, `a/lean/... b/lean/...`, zero forbidden tokens |

---

## 1. Independent Axiom Verification (Verbatim from `logs/08_Probe788.out`)

```text
probe_nliT11_7881254908 : mainEstimate_7881254908
'probe_nliT11_7881254908' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.T11Pilot.mainEstimate_7881254908_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0.leafCheck' depends on axioms: [propext]
'Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf55.leafCheck' depends on axioms: [propext]
'Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf109.leafCheck' depends on axioms: [propext]
'Kepler.Text.TaylorSecond.NLI6.T11Pilot.coverTree_coversB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.T11Pilot.leaf_target_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.T11Pilot.bank_bridge_7881254908' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Additionally, every single leaf (`Leaf0..Leaf109`) was checked at compile time (`logs/fleet_stats.tsv`: `110/110` with `rc=0`, `errors=0`, `axioms_ok=1` verifying `[propext, Classical.choice, Quot.sound]` and absence of `sorryAx`/`Lean.ofReduceBool`).

---

## 2. Key Architectural Contributions (Reusable for All T11 B-Farm Entries)

1. **Dual-constant tag-7 NLI6 kernel (`T11Pilot/Common.lean`)**: Extends C549's single-constant `piLit` pattern to support both `Real.pi` (`a = 0`) and `Kepler.Text.const1` (`a = 1`, proved via `const1 = 1/2 - 3*arctan(1/√8)/π` and `AtanN.atanNLo/Hi` into `[175479/10^6, 175481/10^6]`) without modifying any library NLI6 file.
2. **Shape-generic positional fold (`T11Pilot/AlignKit.lean` + `AlignP.lean`)**: Projects every `NNode 6` to `Shape6 := (op, a, b, p0_if_rat)`, invariant across all 110 leaves. A single 149-node balanced `Eq.trans` fold in `AlignP.lean` (17.24 CPU·s once) serves all 110 leaves via one `by decide +kernel` shape check per leaf — eliminating per-leaf A4 alignment overhead completely.
3. **32-corner concave-quadratic `deltaX ≥ 200` bridge (`T11Pilot/StmtBridge.lean`)**: Exact rational embedding of `mainEstimate_7881254908` (including `(2.0 : ℝ)` and `Real.sqrt 8`) into `rootBox788` (`[4, 3969/625]^3 × {3969/625} × [8, 90601/10000]^2`).
4. **Chunked-array `CoverTree.lean` (110 leaves, `CHUNK = 16`)**: Reuses `Kepler.Text.TaylorSecond.NLI6.Cover6` (`PosTree6.covers_point`) and C549 V4 chunked `leafB` layout; whole-tree `coversB = true` reduces by `by rfl` in `6.61 s` at default `maxRecDepth`.

---

## 3. Critical Upstream Findings & UNRESOLVED / BLOCKED Items

1. **BLOCKED (wiring `Nli.lean` 85→84): `Wt0MatanData` vs `Wt0W.Wt0MatanData` 17-FQN collision** (`logs/07_Nli.out`):
   * Error: `import Wt0MatanData failed, environment already contains 'Kepler.Text.TaylorSecond.Wt0Jet.dSeventh' from Kepler.Text.TaylorSecond.Wt0W.Wt0MatanData`.
   * Root cause: `Kepler/Nli/Assembly/Nli.lean` imports `Wt0W.BankWt0W` → `Wt0W.Wt0MatanData`, while `Kepler/Text/TaylorSecond/NLI6/Jet6.lean:25` imports legacy top-level `Wt0MatanData` (`lean/Wt0MatanData.lean`). Both define 17 identical FQNs (`dFifth`, `dGM`, `dGMDD`, `dMatan`, `dMatanBoxes`, `dMatanOK`, `dNinth`, `dSeventh`, `dThird`, `dThree`, `toQI_dGM`, `toQI_dGMDD`, `toQ_dFifth`, `toQ_dNinth`, `toQ_dSeventh`, `toQ_dThird`, `toQ_dThree`) in `namespace Kepler.Text.TaylorSecond.Wt0Jet`.
   * **Impact**: Blocks co-importing ANY `NLI6` module into `Nli.lean` (affects both C549 G5 and all T11 NLI6 landings).
   * **Recommended fix (orchestrator / NLI6 maintenance lane)**: Move `lean/Wt0MatanData.lean`'s 17 colliding defs into a distinct namespace `Wt0Matan9` (or merge its 18 P9-only defs into `Wt0W.Wt0MatanData` and make `lean/Wt0MatanData.lean` a shim like `Wt0JetKit.lean`). Once fixed, applying `wiring_nli.diff` immediately closes `nliT11_7881254908` (`85 → 84`).
2. **`.lake-432` backfill gap**: Main `.lake-432/build/lib/lean/` contains `Kepler/Text/TaylorSecond/NLI6/*.olean`, which depend on top-level `Wt0MatanData.olean` and `CellSound.olean`, but those two top-level oleans were omitted from the `.lake-432` backfill. Our lane compiled both cleanly from tracked repo sources (`lean/Wt0MatanData.lean`, `lean/CellSound.lean`) into `/tmp/t11-bfarm-pilot-w1/pool432/`.
3. **`AtanN |t| > 1` prerequisite**: 28/33 `atan`-bearing open B-farm entries and 35/35 `7550003505` template entries have `max |atan arg| > 1.0` (`CALIBRATION.md` §4.1). Extending `AtanN.lean` with the reciprocal branch $\arctan(t) = \pm\pi/2 - \arctan(1/t)$ is the #1 prerequisite before scaling B-farm emission beyond the 5 currently compatible `taum`/`dih_y` entries.
4. **Recovery event**: During the serial 110-leaf run, `Leaf69` received `SIGTERM (rc=143)` at ~43 min (platform background command limit). Per AGENTS.md §3, the interrupted `Leaf69` entry was cleaned and the idempotent fleet script resumed cleanly from `Leaf69` to `Leaf109` (`110/110` PASS).

---

## 4. Artifact Inventory (`~/c17_backup/lane_snapshots/t11-bfarm-pilot-w1/`)

| Path | Description |
|---|---|
| `CALIBRATION.md` | Full calibration report, per-leaf distribution, dual-anchor HOL ratio, 48 B-farm + 35 template projections |
| `DELIVERY.md` | This delivery summary |
| `patch.diff` | Purely additive PR-71 patch (`+27,251 / -0`, 117 new `T11Pilot/*.lean` files; `git apply --check` PASS) |
| `wiring_nli.diff` | Separate 2-line `Assembly/Nli.lean` wiring patch (`85→84`, frozen statement line; `git apply --check` PASS; apply after `Wt0MatanData` dedup) |
| `src/Kepler/Text/TaylorSecond/NLI6/T11Pilot/` | All 117 generated/handwritten Lean source files (identical to `patch.diff` b-side) |
| `work/` | Reproducible scripts (`env432.sh`, `compile432.sh`, `search_7881254908.py`, `emit_7881254908.py`, `gen_t11_modules.py`, `gen_root.py`, `run_fleet_110.sh`, `Probe788.lean`, `Nli_patched.lean`) |
| `logs/` | `7881254908_leaves.json`, `emit_report.tsv`, `fleet_stats.tsv`, `fleet_progress.log`, `t11_48_inventory_stats.json`, all infra/Root/Nli/Probe logs & sample leaf logs |
| `SHA256SUMS` | SHA-256 manifest of all snapshot files (0 symlinks) |
