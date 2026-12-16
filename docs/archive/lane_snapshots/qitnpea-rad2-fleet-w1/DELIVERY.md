# DELIVERY — qitnpea-rad2-fleet-w1

Lane `qitnpea-rad2-fleet-w1`, 2026-12-03. Work dir `/tmp/qitnpea-rad2-fleet-w1`;
snapshot `~/c17_backup/lane_snapshots/qitnpea-rad2-fleet-w1` (**0 symlink**).
Lean **4.32.2**; lane runs **≤1 lean at a time**; main repo **tracked zero
changes** by this lane (the working-tree modification present at start,
`docs/priority-queue.md`, belongs to the orchestrator).
Base HEAD `6bf2690b7`.

Scope (per work order): emit and kernel-verify the **3,757 rad2 leaves** of the
exact QITNPEA cover (`cover_single_float.json` filter `branch == 'rad2'`,
exact-corrected), using the **rad2−2 DAG (92 nodes, tags ≤ 5)** + packed
`pCheckX`; complete the 4,220-leaf cover together with the tag-10 g4 fleet.
**Not** in scope: `sRoot` alignment / 8-case assembly; no statement or
definition changes.

## 0. Headline (measured)

| item | measured | note |
|---|---|---|
| exact rad2 leaves | **3,757** = 3,736 float + 21 refined | reproduce + byte-for-box crosscheck vs tag-10 |
| float rad2 exact check | **3,736/3,736 pass** (slack > 0), 0 fail | zero-Lean exact mirror |
| g4 side crosscheck | 452 float pass + 16 fail → 32 children (21 rad2 + 11 g4); **463 total** | 16 parents + 32 children identical to tag-10 |
| emitted rad2 leaves | **3,757** in 235 modules (16/module; last 13) + Common + Ctrl | 92 nodes/leaf, **no sqrt/atan** |
| kernel `pCheckX` (**rule layer only**) | **3,757/3,757 rc=0, 0 error lines, 0 failures** | `decide +kernel`, per leaf; 235 modules + Ctrl |
| exact audit | **3,757/3,757** slack > 0; min slack **1.8356150884185922e-05** (leaf 317) | exact rational |
| inv guard | denominator = literal `4`, value box `[4,4]`, inflated `[4,4]`; **margin 4.0**, 0/3,757 failures | only guard in the DAG |
| merged cover | **4,220 boxes** = 3,757 rad2 + 463 g4; volume sum == box volume, pairwise disjoint, 0 problems | exact tiling |
| final cover after tag-10 slack splits | **4,270 leaves** = 3,757 rad2 + 513 g4-side (413 unsplit + 100 children) | 4,320 emitted/kernel-checked leaves total |
| determinism | **237/237 files sha256-identical** across two generations | Common + 235 modules + manifest |
| axioms (`pCheckX` leaves) | **3,759 probes = `[propext]`, 0 `sorryAx`** | 3,757 leaf `Check` + 2 controls |
| fleet cost | **6,396.0 s = 1.7767 h wall**; 7,757.6 s = 2.1549 h CPU; max RSS **7.38 GB** | 235 modules, serial |
| terminal semantics | `pCheckX` = **rule layer only**; one rad2 leaf measured with the sound **`checkNLI6M`** terminal: **13.17 s / 7.15 GB**, axioms `[propext, Classical.choice, Quot.sound]` | §0.1, §5.1 |

### 0.1 Terminal semantics (ERRATA from `qitnpea-align-assembly-w1`, source-checked)

`pCheckX` / `pCheckNodesX` (`PackedRuleX.lean:80-87`) and `nliCheckWith`
(`NliKit.lean:149-155`) are **rule-layer** checkers: they check the per-node
rule/enclosure computation and the trace, but they carry **no root slack /
term condition**.  Hence **`pCheckX = true` does not by itself prove a leaf's
positivity** (`rad2 - 2 > 0`); it is *not* an end-to-end leaf certificate.
This lane's per-leaf `Check` theorems are therefore labelled **rule-layer**.
The sound leaf terminal is `checkNLI6M` (exact fold + rational root-margin,
`checkNLI6M_sound`: `m < sRoot.f` on the box; `QitnpeaAlignKit`, landed
2026-12-03); the exact-slack audit (§2) supplies the margin facts for all
3,757 leaves, and one rad2 leaf is measured end-to-end with the `checkNLI6M`
terminal in §5.1.  The packed terminal
`pCheckXTerm := pCheckNodesX && dSlackOk wp (pFoldXWith ... root)`
(rational root margin on the packed fold) is **designed but not implemented**
(est. 150–250 lines of bridge); it is dispatched as the follow-up lane
`qitnpea-packed-terminal-w1` (`7458413ab`), which would let a passing packed
check imply leaf positivity directly.

## 1. Exact rad2 leaf set

`scripts/reproduce_rad2.py` (`logs/reproduce_rad2.log`, sha256 of
`work/exact_rad2_leaves.json` = `aef2091b94c43b0a3c4dfc2eaa1a6d9d02ec9f3f82ffb6da310e75d0dcd40a98`):

* 468 float `γ4` leaves of `cover_single_float.json` exact-classified with the
  tag-11 DAG (`slack > 57/5000`): **452 pass, 16 fail**;
* each failing box re-searched with the exact backend (`cover2.search`, pilot
  parameters) → exactly **2 sub-leaves** each, 0 fails: **21 rad2 + 11 g4**;
* the 3,736 float rad2 leaves exact-check with the rad2−2 DAG (`slack > 0`):
  **all pass**;
* ⇒ exact rad2 set = **3,736 + 21 = 3,757** (deterministic order: float cover
  order, then refine box order).
* `scripts/crosscheck_refine.py` (`logs/crosscheck_refine.log`): the 16 refined
  parents and **all 32 children reproduce byte-for-box** against the accepted
  `qitnpea-tag10-fleet-w1` run (g4-list index → cover-index map verified).

## 2. Zero-Lean audit

`scripts/audit_rad2.py` (`logs/audit_rad2.log`, `work/audit_rad2.{json,tsv}`):

* all 3,757 leaves: exact `rad2 − 2` slack **> 0**, 0 bad;
* min slack **212549706123529672575251601850963188465378323475769063724997382660151705262304431914787 /
  11579208923731619542357098500868790785326998466564056403945758400791312963993600000000000000
  = 1.8356150884185922e-05** at leaf 317 (float guide min 1.835615088344178e-05);
* the only guard of the DAG is `dInvOK` at the single `inv` node; its child is
  the **literal `4`** (zero gradient/error channels), so the guard box is
  `[4,4]` in both the exact and inflated readings for every leaf: worst-case
  margin **4.0**, **0/3,757** guard failures.

`scripts/cover_check_rad2.py` (`logs/cover_check_rad2.log`,
`work/cover_check_rad2.json`):

* 16 refined parents, 32 children: containment + exact 6-dim volume tiling +
  pairwise disjoint, 0 problems;
* float rad2 set of the cover == the 3,736 rad2 leaves (exact equality);
* merged 4,220 boxes (3,757 rad2 + 463 exact g4): all inside the statement box,
  pairwise disjoint (sweep), **volume sum == statement-box volume**, 0
  problems.

`scripts/semantic_ctrl.py` (`logs/semantic_ctrl.log`,
`work/semantic_ctrl.json`): corrupted leaf-0 box (y1,y3,y4 shifted by 0.01)
has exact slack **−0.009356961343022926 < 0** → the audit rejects it
(bad-slack control; the checker's own rejection control is `Rad2Ctrl` below).

## 3. Emission

`scripts/emit_rad2_fleet.py` (`logs/emit_gen1.log`): namespace
`Kepler.Text.QitnpeaRad2Fleet`; **Common.lean** = packed prelude
(`packQRup`, `packQRup_le`, `lit7P`); **FleetR2_000..234** = 16 leaves each
(last 13); per leaf `Lo/Hi/Cq/Wq/Cert/W/W_le/W_nonneg/Check`
(`Check : pCheckX lit7P W Cert = true := by decide +kernel`).
Fleet sources: **451,313 lines / 28,765,766 bytes**.  Every leaf block has
exactly **92 nodes** (1 zero literal + 91 DAG nodes; ops: 6 var, 42 mul,
26 add, 13 neg, 2 rat, 1 sub, 1 inv; **no sqrt, no atan**).
Token scan (`verify_all_rad2.py`): **0** `sorry` / `admit` / `axiom` /
`native_decide` tokens; 3,757/3,757 `Check` theorems present.

`scripts/emit_ctrl_rad2.py` → `Rad2Ctrl.lean` (compiled rc=0, 4.74 s):
* **negative (module-level rejection)**: `neg_inv_zero :
  pCheckX lit7P wp0C (invAt dZero) = false` — the `inv` denominator box
  `[0,0]` fails `dInvOK`;
* **positive boundary**: `pos_inv_four : pCheckX lit7P wp0C (invAt 4) = true`.

## 4. Kernel build (serial, `nice -n 19`, island `lean -o`)

235 fleet modules + Ctrl, one lean at a time; guard (`lean ≤3` global incl.
other lanes, RSS < 24 GB, pressure < 2) passed on every start
(`[guard] go` lines in `logs/fleet_progress_main.log`; FleetR2_000 was built
just before the loop).  Pool = `rsync -a --update` copy of the
`qitnpea-tag10-fleet-w1` pool (14 GB, 13,794 oleans, 0 symlink), freshness
anchor in `logs/freshness_anchor.log`; deep-consumer leaf probes
(`ProbeR2_1` 1 leaf 6.41 s, `ProbeR2_8` 8 leaves 18.59 s) compiled rc=0 before
the fleet.

| block | modules | leaves | wall | CPU (user+sys) | max RSS |
|---|---:|---:|---:|---:|---:|
| fleet | 235 | 3,757 | **6,396.0 s = 1.7767 h** (serial-loop wall 6,506 s = 1.807 h) | **7,757.6 s = 2.1549 h** | **7.38 GB** |
| control | 1 | 2 theorems | 4.74 s | 4.79 s | 5.73 GB |
| terminal probe | 1 | 1 leaf | 13.17 s | 13.36 s | 7.15 GB |

Module wall (234 sixteen-leaf modules): mean **27.25 s** (median 27.30, min
20.29, max 33.45), CPU mean 33.05 s; last 13-leaf module 20.30 s.
All 235 rc=0, 0 error lines, olean present, one `Check` theorem per leaf
(`work/verify_all_rad2.json`: `3,757/3,757`, `problems: 0`).

Marginal estimates (same estimator as the pilot: 16-leaf module mean minus the
1-leaf probe 6.41 s): **1.389 s/leaf wall, 1.769 s/leaf CPU**.  Per-leaf
average including the module fixed cost: 6,396.0/3,757 = **1.702 s/leaf wall**,
7,757.6/3,757 = 2.065 s/leaf CPU.

### 4.1 Against the pilot's 1.17 s/leaf and the 1.22 h projection

| quantity | projection | measured | delta |
|---|---:|---:|---:|
| marginal rad2 wall | 1.17 s/leaf (pilot probe) | **1.389 s/leaf** | **+18.7 %** |
| per-leaf average incl. module fixed | — | **1.702 s/leaf** | — |
| 3,757-leaf wall, leaves only | 1.2210 h (3,757·1.17) | **1.4496 h** (3,757·1.389) | +18.7 % |
| 3,757-leaf fleet wall with 235 module fixed costs | 1.6395 h (leaves + 235·6.41 s) | **1.7767 h** | **+8.4 %** |
| merged route cost (tag-10 g4 1.2474 h + pilot rad2 1.2210 h) | 2.4684 h | **3.0241 h** | **+22.5 %** |

The module fixed cost is the dominant deviation: 235 modules × 6.41 s =
0.418 h is 23.5 % of the measured rad2 wall.  The marginal itself is 18.7 %
above the pilot probe (same leaf set, same pool; machine was shared with other
lanes throughout).

## 5. Axioms

**Single all-module audit** `src/audit/FleetAudit.lean` (imports all 235 fleet
modules + `Rad2Ctrl`; 3,759 `#print axioms` probes), one lean run, rc=0 in
**7.65 s / 5.92 GB** (`logs/FleetAudit_all.out`):

* **3,759/3,759 = `[propext]`** (3,757 leaf `Check` + `neg_inv_zero` +
  `pos_inv_four`); **0 with `sorryAx`**; nothing else.

Representative raw lines:

```
'Kepler.Text.QitnpeaRad2Fleet.L0000Check' depends on axioms: [propext]
'Kepler.Text.QitnpeaRad2Fleet.L0001Check' depends on axioms: [propext]
'Kepler.Text.QitnpeaRad2Fleet.neg_inv_zero' depends on axioms: [propext]
'Kepler.Text.QitnpeaRad2Fleet.pos_inv_four' depends on axioms: [propext]
```

### 5.1 Exact terminal probe (one rad2 leaf, `checkNLI6M`)

`ProbeR2Term.lean` (evidence only, not a fleet product; imports `FleetR2_000`
and the landed `QitnpeaAlignKit`): `L0000hlo/hhi/hwlo/hwhi` (context box facts,
`fin_cases i <;> decide +kernel`), `L0000Ctx := mkCtx …`,
**`L0000CheckM : checkNLI6M preC L0000Cert 0 = true`** (exact `evalStep` fold +
`dSlackOk` + root margin `0`) and **`L0000LeafPos : ∀ x ∈ ctx.D, 0 <
(sRoot …).f x`** via `checkNLI6M_sound`.

| module | wall | CPU | max RSS | rc | axioms |
|---|---:|---:|---:|---:|---|
| `ProbeR2Term.lean` | **13.17 s** | 13.36 s | **7.15 GB** | 0 | `[propext, Classical.choice, Quot.sound]` |

So the sound exact terminal costs ≈ **13.2 s / 7.2 GB per rad2 leaf** at
1 leaf/module (the g4 exact terminal anchor is 461 s / 11.18 GB; the rad2 DAG is
35× cheaper).  Mass production was **not** done (per the coordinator's
instruction); scaling the measured ≈6.5 s/leaf `checkM` marginal inside 16-leaf
modules would be ≈7.2 h for all 3,757 leaves (estimate, unmeasured).

## 6. Determinism

Two independent generations (same `work/exact_rad2_leaves.json`, same code):
`src/Kepler/Text/QitnpeaRad2Fleet/` vs `work/gen2/` — **237/237 files
sha256-identical** (Common, 235 fleet modules, manifest);
`logs/determinism_check.log`.

## 7. Cover completeness

See §2: exact tiling of the 4,220 boxes and the 16-parent/32-child refinement.
The **final certified cover** (rad2 + tag-10 final cover) is
**3,757 + 513 = 4,270 leaves**; the total kernel-checked leaf count is
**3,757 + 563 = 4,320** (tag-10 emitted 463 exact + 100 repair children; the
50 split parents stay kernel-checked).

Total cost of the merged route: tag-10 g4 fleet **1.2474 h** (measured there)
+ rad2 fleet **1.7767 h** = **3.0241 h wall** (CPU 1.3944 h + 2.1549 h =
3.549 h), plus the 13.17 s terminal probe.

## 8. Caveats / not done

1. **Terminal semantics**: `pCheckX = true` is rule-layer only (§0.1).  The
   leaf positivity for all 3,757 leaves is established by the **zero-Lean exact
   audit** (§2), not by the kernel `Check` theorems; one rad2 leaf is measured
   with the sound `checkNLI6M` terminal (§5.1).  The packed terminal
   `pCheckXTerm` (root slack inside the packed check) is designed but not
   implemented — that is the missing asset for a per-leaf kernel-positivity
   fleet at packed cost.
2. **`sRoot` alignment + 8-case assembly** are not built (per work order).
3. The terminal probe adds `QitnpeaAlignKit.olean` to the lane pool only
   (copied from the main `.lake`, 2026-12-03 12:40; its four direct dependency
   oleans are byte-identical between pool and main `.lake` — `logs` note).
4. `FleetR2_000` was built by hand before the serial loop (rc=0, 30.02 s); the
   remaining 234 modules ran in the serial loop (`logs/fleet_progress_main.log`).
5. The lane base HEAD is `6bf2690b7`; HEAD moved to `761a2fba9` during the
   lane (other lanes' landings, incl. `QitnpeaAlignKit`).  The two fleet
   imports (`PackedRuleX`, `T11Pilot/Common`) are byte-unchanged between those
   commits, so the 08:30 pool is consistent with the built sources.
6. **UNRESOLVED**: none inside the ordered scope.  The only open item is the
   fleet-scale sound terminal (exact `checkNLI6M` ≈13.2 s/leaf module-level, or
   the unimplemented packed terminal); deliberately not mass-produced.
