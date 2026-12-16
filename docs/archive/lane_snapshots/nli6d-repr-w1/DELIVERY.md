# DELIVERY — `nli6d-repr-w1` (6D 表示层 DEF-FIX, 章程 `docs/def-fix-charters/nli6d-repr/CHARTER.md`)

Lane `nli6d-repr-w1`. Lean **4.36.0** + Mathlib `fc4f59e577fe`. Work dir
`/tmp/nli6d-repr-w1`; this snapshot. Main repo HEAD `0c3f5699` — **this lane
changed zero tracked files** (one dirty file in `git status` belongs to a
concurrent ox3q1h lane; see GATE.md). Patch relative to **`c1b0210d`**,
`git apply --check` clean. Date: 2026-11-30.

**Verdict — GATE PASS, and the charter's premise was revised by the probes.**

The charter assumed a per-op wall (`dSqrt`/`dInv`/sum `dAdd` each over
budget) and authorized three representation levers (tag-7 literal hand-off /
division-free unary data / balanced terminal).  Phase 0 decomposition found
**no per-op wall at all** — the Step-5 failures were (E1) a wrong
`invFirst`/`invSecond` in the Step-4 simulator (an ERRATA with landed-code
consequences) and (E2) the compressed head chain folding over `Nat.sub`-
truncated (wrong) operands for tail links.  The actual wall is the
**accumulator representation**: full compares re-verify every cell every
segment (O(k²) forcing, ≈60–89 cells/decide), the compressed chain cannot
address tail cells.  The delivered fix — **full literal accumulators +
top-cell-only compares** — verifies every cell exactly once, keeps the full
trust class (every cell recomputed and compared in the kernel; nothing
handed off on trust), and needs **none of the three levers**.  All gates
closed at the **default limits** (no `set_option` anywhere).

---

## 1. Deliverables (patch: 7 new files under `lean/Nli6d/`)

| file | bytes | role | axioms |
|---|---:|---|---|
| `AccDataCommon.lean` | 1,302 | grid literal helpers (`Acc.denB/qrB/qiB`, namespaced to avoid the Step-5 `ChainData264` names) | — |
| `AccKit.lean` | 11,290 | `fold_drop_eq`, `foldTopIsB`(+sound), `accChainFold`(+sound), `checkNLI6Acc`(+sound), `checkNLI6AccRoot`(+sound), `checkBoxAcc_sound`, `checkCellAcc_sound_exists` | 7 × std three |
| `AccData264.lean` | 1,433,614 | 17 segments + top-cell literals of `big264Cert` (cuts 0,45,90,130,135,141,151,164,174,184,194,199,210,221,232,243,254,264) | — |
| `AccData229.lean` | ~560 KB | 16 segments + top-cell literals of `anchorCert` | — |
| `AccCheck264.lean` | 5,286 | 17 link decides + composed `check264Acc` + `check264AccRoot` | 19 × `[propext]` |
| `AccCheck229.lean` | 4,870 | 16 link decides + composed `check229Acc` + `check229AccRoot` | 18 × `[propext]` |
| `AccLeaf6.lean` | 4,634 | `leaf264acc`, `leaf229acc`, `cell6FirstCheck`, `cell6AccFirstCheck`, `cell6AccFirstLeaf` | std three / `[propext]` |

Generated files (`AccData*`, `AccCheck*`) were emitted by `gen/acc6.py` (in
this snapshot, not in the patch); hand-written Lean ≈ 500 lines
(`AccKit.lean` 339 + `AccLeaf6.lean` 121 + `AccDataCommon.lean` 37) — no
stop-clause trigger (0 structural stalls).

Untouched: the whole Step-4 set, `SegKit`/`SegChain`/`ChainCheck264`/
`ChainLeaf264` (pool, byte-identical reuse), `Cell6.lean`, `CellSound`,
everything 3D.  No landed declaration is modified.

## 2. Phase 0 — the per-op budget table (charter §Phase 0)

All single ops decide standalone at default limits (probe files
`probes/p0a..p0f`, logs `logs/p0*.out`, every theorem `[propext]`):

| probe | op | result |
|---|---|---|
| D6 | `dInv w B` (B = cell 134) | ✓ |
| D7 | `dSqrt w ⟨1/2,2⟩ ⟨1/2,2⟩ B` | ✓ |
| D8/D9/D10 | `dMatan` / `dSub` / sum-`dAdd` | ✓ |
| D0–D5 | `QI.inv`, `dVB`, `invFirst/Second (dVB)`, one `roundQI` channel, `sqSecond` | ✓ (ms each) |
| links | 6 matan / 10 sqrt / 13 inv / 10 sub / 1+8+11 sum adds, one top-cell link each | ✓ |

The two real defects behind the Step-5 record:

* **E1 (simulator ERRATA — fixed in `gen/cert6.py`)**: the Step-4 exact
  simulator had `invFirst I = −(I·I)` / `invSecond I = 2·(I·I)·I`; Lean's
  landed semantics is `−(I.inv·I.inv)` / `2·((I.inv·I.inv)·I.inv)`.  At
  |I| ≈ 1 the values are close (the slack terminal still passed), but every
  emitted literal over an inv node was **wrong in every g/e channel** —
  Step-5's `h2` (cell 159), the sum heads, and the `h13` root included.
  First kernel cross-check (probe D6) exposed it; the probe **proved the
  emitted equality false**, which is the checker working as designed.  The
  ERRATA must ride along when the Step-4/5 sets land.
* **E2 (compressed-chain shape)**: `idxGetG` reads cell `i` at position
  `len − 1 − i` with truncated `Nat.sub`, so in the compressed `h :: base`
  accumulator every read of a cell ≥ `len` returns the **head** — tail links
  (sqrt/inv reading B = cell 134, sum links reading term cells 134..198)
  folded over wrong operands.  Shape failure, not budget failure.

With E1 fixed and the full-accumulator layout, there is no per-op and no
per-segment wall left: 45-cell prefix segments, 13-cell inv segments and
11-add sum segments all decide standalone with margin.

## 3. Phases 1–3 — what was proven

* **Phase 1** (`AccKit.lean`): the accumulator-chain checker and its
  soundness; the conclusion of `checkNLI6Acc_sound` is exactly
  `checkNLI_sound`'s.  The `sRoot`-free existential variants
  (`checkNLI6AccRoot_sound`, `checkBoxAcc_sound`, `checkCellAcc_sound_exists`)
  bypass the documented Step-4 elaboration wall for concrete leaves.
* **Phase 2**: `big264Cert` fully decided — 17 links each a standalone
  `decide +kernel` theorem, **plus the composed checker Bool
  (`checkNLI6Acc pre6 big264Cert segs264 outs264`) decided in ONE
  `decide`** (`check264Acc`, `[propext]`).  This closes the object whose
  one-shot decide has been blocked since Step 4 (`Measure264Blocked`).
* **Phase 3**: `leaf264acc` (264-node leaf: `∃ r, r.X = root264 ∧ ∀ x ∈ box,
  0 < r.f x`), `leaf229acc` (229-node anchor leaf), the one-shot cell decide
  `cell6FirstCheck` (the 15.81 s anchor decide reproduced in this lane), the
  acc-route cell decide `cell6AccFirstCheck`, and the cell-form leaf
  `cell6AccFirstLeaf` through the unchanged `CellSound.checkCell_sound_exists`.

## 4. Cost table (all measured this lane, `/usr/bin/time -l`, incl. import floor ≈3.5 s)

| module | content | wall s | RSS GB |
|---|---|---:|---:|
| `AccKit` | 7 soundness theorems | 3.8 | 5.9 |
| `AccData264` / `AccData229` | 1.4 MB / ~0.6 MB literals | 7.9 / 7.3 | ~6 |
| `AccCheck264` | 17 links + 2 composed decides | 133.9 | 13.7 |
| `AccCheck229` | 16 links + 2 composed decides | 97.1 | 11.5 |
| `m_acc264` (probe) | composed 264 decide only | 43.7 | 13.5 |
| `m_acc229` (probe) | composed 229 decide only | 33.1 | 11.4 |
| `AccLeaf6` | 2 leaves + 2 cell decides | 47.8 | 11.4 |
| (ref) Step-4 one-shot 229 | `anchorCheck` | 15.81 | 8.27 |
| (ref) Step-4 one-shot 264 | — | **blocked** | — |

The acc route's composed 229 decide is ≈ 2.1× the one-shot (WITHIN-BAND;
monotonicity: nothing regressed — the one-shot remains available and passes).
The route's value is coverage: 264 closes at all, and every cell is
kernel-verified exactly once.

## 5. Trust and discipline

* Axioms: `logs/AccKit.out` (7 × std three), `logs/AccCheck264.out` (19 ×
  `[propext]`), `logs/AccCheck229.out` (18 × `[propext]`), `logs/AccLeaf6.out`
  (2 leaves + cell leaf std three, 2 decides `[propext]`), probes `logs/p0*.out`,
  `logs/m_acc*.out` (all `[propext]`).  **Zero `sorryAx` anywhere.**
* No `axiom` / `sorry` / `admit` / `native_decide`; **no `set_option` except
  `autoImplicit false`**; no `maxRecDepth`/`maxHeartbeats` raising (grep 0).
* ≤1 Lean of this lane at a time (`GUARD_LEAN_MAX=1`, `guard_wait` before
  every compile); island builds only (`lean -o` into the lane pool);
  no `lake build`, no `auto_gate.sh`, no `exec`-spawned lean, PPID-orphan
  self-check in every build script; pool copy-only, 0 symlinks.
* Main repo tracked files: **zero changes from this lane**; not landed, not
  pushed.  (`git status` shows one file dirty from a concurrent ox3q1h lane,
  mtime 10:22:35 — outside this lane's scope, untouched.)
* Patch: pure additions, `git apply --check` clean against `c1b0210d`
  (verified in a fresh clone), headers `a/lean/... b/lean/...`.

## 6. Landing prerequisites

1. Land Step-4 `Nli6d/*` (16 modules) and Step-5's nine modules first.
2. Carry the `gen/cert6.py` ERRATA (invFirst/invSecond) with them — otherwise
   any future emission over inv nodes reproduces wrong literals.
3. Land this patch as one commit; move `lean/Nli6d/ →
   Kepler/Text/TaylorSecond/NLI6/` in the same landing commit (imports are
   module-name based; the rename touches import lines tree-wide, per charter).
4. The charter's "unlock the 41 6D debts" now routes through
   `checkNLI6Acc`/`checkNLI6AccRoot`: emit per-cell segmentation data
   (`gen/acc6.py` parameterizes on certificate), decide per link or composed.

## 7. Snapshot contents

`patch.diff`, `DELIVERY.md`, `GATE.md`, `PLAN.md`, `SHA256SUMS`, `env.sh`,
`buildkit.sh`, `buildprobe.sh`, `src/Nli6d/` (Step-4/5 sets + this lane's 8
files incl. probe-only `BudgetData264.lean`), `pool/Nli6d/` (45 oleans,
0 symlinks), `gen/` (incl. the ERRATA-patched `cert6.py`, `budget6.py`,
`acc6.py`), `probes/`, `logs/` (all compile/axiom outputs + times),
`patch-scratch/` and `patch-check/` removed before checksum.
`SHA256SUMS` covers every file in this snapshot; `shasum -c` clean.
