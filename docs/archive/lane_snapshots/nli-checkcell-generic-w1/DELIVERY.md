# DELIVERY — `nli-checkcell-generic-w1`

Lane: generic cell-checker soundness (`checkCell`) on Lean 4.36.0 + Mathlib
`fc4f59e577fe`.  2026-11-29.  Main repo tracked files: **zero changes**.
Snapshot: `~/c17_backup/lane_snapshots/nli-checkcell-generic-w1/`.

## 1. What is delivered

### Step 0 — 4.36 checker closure

* Closure computed mechanically (`tools/closure.py`): 13 Kepler modules,
  6 already in the pilot pool, **7 missing → all 7 built, RC=0, 0 errors**:
  `Kepler.Text.TaylorSecond.{Wt0HOL2Kit, Wt0RoundKit, Wt0JetKit}`,
  `Wt0MatanData`, `GenericSound`, `Wt0MatanSound`, plus the split migration
  pair `Wt0InstanceND` + `Wt0Check`.  Axioms: standard three, zero `sorryAx`.
* The required pre-existing modules `LeafKit`, `LeafGenKit`, `W1aFJet` were
  reused from `/tmp/wt1-cell-pilot-436-w1/olean` (4.36) and load-verified
  under 4.36; they were **not** rebuilt (per the island rule).
* **Shared pool published**: `/tmp/nli436-base/pool` — 138 oleans,
  copy-style, 0 symlinks, `MANIFEST.sha256` 138/138 OK, `READY` written last.
  Standalone verification from the published pool: `hcheck0`, `hstep0`,
  `checkNLI2_sound`, `checkCellN_sound`, `tinyCellPosCommon` = standard three.
* **One failure (UNRESOLVED)**: the 4.32 single-file `Wt0Instance` cannot be
  reproduced as one 4.36 file.  Two `rw` steps are fixed (`dsimp only [ctx0]`),
  the `hcheck0` `decide` is fixed (`+kernel` instead of plain `decide`), and
  both `hcheck0` and `hstep0` are green — but the final
  `wt0_generic_pass := checkNLI2_sound … ` application exceeds the default
  `maxRecDepth` at elaboration.  No `set_option` used (forbidden).  See
  `MIGRATION_MAP.md` §3 M7/M8.  Scope: wt0 end-to-end wrapper only; the
  checker base and the cell layer are unaffected.
* Two other 4.36 notes: `Wt0JetKit` must be the `wt0-jet-box-w1` version
  (1609 lines, has `mem_of_QR_le` / `sqrt2_mem_of_QR` needed by
  `Wt0Instance`; the `wt0-jet-checker-w1` copy is a 1350-line subset);
  Mathlib 4.36 `Set` is a structure, use `{x | …}`.

### Step 1 — generic cell checker + NLI instance + probe

| file | FQN | axioms |
|---|---|---|
| `CellSound.lean` | `CellSound.checkCell` / `checkCell_sound` | `[propext, Classical.choice, Quot.sound]` |
| | `CellSound.checkCell_sound_exists` | `[propext, Quot.sound]` |
| | `CellSound.checkCell_sound_glue` | `[propext, Classical.choice, Quot.sound]` |
| `NliCellSound.lean` | `Kepler.Text.TaylorSecond.NLI2.checkBoxN_sound` | standard three |
| | `NLI2.checkCellN_sound_exists` | standard three |
| | `NLI2.checkCellN_sound` | standard three |
| `Probe.lean` | `CheckCellProbe.{tinyCheck,tinyTop,tinyCellPass,tinyCellPos,tinyCellPosCommon}` | standard three |

`CellSound` is fully generic: box type `β : Type u`, ambient `E : Type v`,
`checkCell checkBox bs := bs.all checkBox`, no dimension/3 or channel count.
The two main shapes:

```
checkCell_sound (hbox : ∀ b ∈ bs, checkBox b = true → ∀ x ∈ cover b, 0 < f x)
  (hcover : ∀ x ∈ D, ∃ b ∈ bs, x ∈ cover b)
  (hcheck : checkCell checkBox bs = true) : ∀ x ∈ D, 0 < f x

checkCell_sound_exists … : ∀ x ∈ D, ∃ b ∈ bs, x ∈ cover b ∧ P b x
```

`NliCellSound` does **not** touch `checkNLI2`, `checkNLI2_sound`, `sRoot`,
`NLICert2` or `NNode2`.  `checkBoxN pre certOf b := checkNLI2 pre (certOf b)`;
`checkBoxN_sound` is a direct application of the unmodified
`checkNLI2_sound` (per-box `sStep`/`hstep` are parameters, exactly as in the
base theorem); `checkCellN_sound_exists` composes with the generic lemma;
`checkCellN_sound` adds the pointwise alignment `(sRoot …).f x = f x`.

`Probe.lean` carries a fully concrete 3-box cell (`cst 2`, `add 0 0`, box
`[0,1]^3`, `stdStep` soundness, `checkNLI2_sound` → `checkCellN_sound`) with
**one `decide +kernel` per box** (`tinyBox0/1/2`) and a linear assembly
(`tinyCellPass`, `simp` + `rfl`, no cell-level decision), plus all axiom
prints.  Zero `sorryAx`.

### Step 1 — measurements / `CellPacking.md`

* Real wt0 264-node box: **24.0 s / 7.0 GB / 251 G instr** per `decide +kernel`
  (`Wt0Check.hcheck0`).
* Fold-only 264 real nodes: 11.5 s; terminal `dSlackOk` dominates (+13 s).
* 3-box cell of the *same* real cert: 23.84 s (term sharing ⇒ 1×, not 3×).
* Synthetic certs: 1,200 nodes / 6 `matan` decide in 6.6 s — no node-count
  ceiling below 1,200; the 4.36 wall is the per-cert **soundness application**
  elaboration, not the fold.
* Recommendations: one `decide` per box, cell assembled from named per-box
  theorems via `checkCell_sound`; wt0 80 boxes ≈ 32 min serial (2 lanes
  ≈ 16 min); wt1 221 boxes ≈ 50–82 min serial (2–3 lanes); 2 concurrent is
  the memory-safe choice (per-box 6–7.5 GB vs the 24 GB cap).

## 2. Acceptance

* Every delivered theorem: standard three, zero `sorryAx` (`GATE.md` §1).
* Zero `axiom` / `sorry` / `admit` / `native_decide`, zero
  `set_option maxRecDepth` / `maxHeartbeats` in the delivered sources.
* Main repo untouched; pool is copy-style with manifest + READY.

## 3. UNRESOLVED / limits (stated with scope)

1. `Wt0Instance.wt0_generic_pass` (wt0 4.32 end-to-end wrapper) **UNRESOLVED
   at 4.36 default limits** — elaboration `maxRecDepth` of the concrete
   `checkNLI2_sound` application.  Not a mathematical NO-GO; the checker base
   and both component facts are green.  Consumer workaround: use
   `Wt0Check.hcheck0` + `Wt0InstanceND.hstep0`, or keep the 4.32 artifact for
   that one wrapper.
2. wt1 per-box soundness was **not** instantiated here (no wt1 cert data in
   this lane).  The 152/154-node boxes were exercised only synthetically;
   whether the per-box `checkNLI2_sound` application hits the same elaboration
   wall must be measured by the wt1 lane before committing 221 boxes.
3. `checkCell_sound` is a cell *composition* theorem; it does not prove that a
   particular cover family covers `D`.  The wt1 cover
   (`Wt1Glue.cover_all_flat`) is unchanged and was not touched.

## 4. Reproduction

```
bash tools/build.sh <Module> <tag>        # island compile + time/RSS log
python3 -I tools/closure.py               # closure gap report
# published pool:
cd /tmp/nli436-base && shasum -a 256 -c MANIFEST.sha256
```
