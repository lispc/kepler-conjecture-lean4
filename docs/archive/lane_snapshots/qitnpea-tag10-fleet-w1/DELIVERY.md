# DELIVERY — qitnpea-tag10-fleet-w1

Lane `qitnpea-tag10-fleet-w1`, 2026-12-03. Work dir `/tmp/qitnpea-tag10-fleet-w1`;
snapshot `~/c17_backup/lane_snapshots/qitnpea-tag10-fleet-w1` (**0 symlink**).
Lean **4.32.2**; lane runs **≤1 lean at a time**; main repo **tracked zero
changes** by this lane (the working-tree modifications present at start belong
to other lanes: `Wt1LitCheck.lean`, `Wt1SharedDag.lean`, `docs/priority-queue.md`).
Base HEAD `a56891387`.

Scope (per work order): **cost/feasibility of switching all 463 exact `γ4` cover
leaves from tag 11 (`atnw`) to tag 10 (`atn`)**, kernel `pCheckX` per leaf;
**not** the end-to-end QITNPEA closure (413-step `sRoot` alignment + 8-case
assembly are out of scope).

## 0. Headline (measured)

| item | measured | note |
|---|---|---|
| exact `γ4` leaves | **463** = 452 float-exact + 11 refined sub-leaves | reproduced exactly as the pilot |
| tag-10 certs emitted | **563 leaves** = 463 + 100 repair children | 29 + 7 modules + 1 control module |
| kernel `pCheckX` | **563/563 rc=0, 0 error lines, 0 failures** | `decide +kernel`, per leaf |
| final certified cover | **513 leaves** = 413 unsplit + 50×2 split | exact volume tiling of the 463 boxes, 0 problems |
| tag-10 pre-audit guards | **0/6,482 guard failures** | worst value \|t\| 0.89476123, worst inflated \|t\| **0.96230601** (leaf 104) |
| tag-10 slack | min **5.9905e-3** (positive); **50/463 leaves ≤ 57/5000** | one longest-edge split fixes all 50 (100 children, min slack 0.025398) |
| determinism | **47/47 files sha256-identical** across two generations | modules, Ctrl, repair, audit, manifest |
| axioms | **all `[propext]`, zero `sorryAx`** | 563 leaf + 4 control probes |
| negative controls | **2 rejected / 2 accepted** | `|t|=2` false, `1001/1000` false, `|t|=1` true, tag-11 same child true |

`pCheckX` kernel results are **per-leaf** (each module contains one
`theorem L####Check : pCheckX lit7P L####W L####Cert = true := by decide +kernel`
per leaf; a single false leaves an unproved goal and rc≠0).

## 1. Exact leaf reproduction (zero-Lean, pilot rule)

`scripts/reproduce_exact.py` (`logs/reproduce_exact.log`):

* 468 float `γ4` leaves of `work/cover_single_float.json`;
* exact tag-11 check (`slack > 57/5000`): **452 pass, 16 fail**;
* each failing box re-searched with the exact backend (`cover2.search`, the
  pilot's parameters): each gives **2 sub-leaves** = **21 rad2 + 11 g4**, 0 fails;
* **exact g4 set = 452 + 11 = 463** (sha256 `a587a34fe26423116831eaf82698cfbe5cda633a5e919419d4299e5e99e8ae7c`).

## 2. Tag-10 audit of the 463 exact leaves (zero-Lean)

`scripts/audit_tag10.py` (`logs/audit_tag10.log`, `work/audit_tag10.{json,tsv}`):
every leaf's 14 `atnw` nodes switched to `atn`, exact rational mirror of
`dAtanVOK`/`dAtanFOK` (sign-definite value box, \|t\| ≤ 1 on the value box and
on the inflated box `dVB`).

* **0 guard failures** (6,482 checks);
* worst `|t|` value box **0.89476123** (leaf 104); worst `|t|` inflated box
  **0.96230601** (leaf 104); closest approach to 0 **3.8554916e-4** (leaf 406);
* min tag-10 slack **5.9905e-3** (leaf 424); **50/463 leaves have slack10 ≤
  57/5000** (min margin −5.409e-3), i.e. the narrow `atan` enclosure loses
  9.3e-4 … 9.3e-3 of slack against tag 11 on those boxes;
* min slack10 among the 413 leaves that stay unsplit = **0.011489**
  (margin +8.9e-5 over the threshold, leaf 311).

**Consequence**: with the same boxes, the tag-10 cert still passes `pCheckX` on
all 463, but 50 of them no longer certify `γ4 > 2·0.0057` with the tag-10
enclosure. The work order's failure protocol (longest-edge bisection, ≤2 rounds)
applies to these boxes; a **single** bisection per box fixes every one
(`scripts/slack_repair.py`, `work/slack_repair.json`: 100 children, 0 still-bad,
min child slack **0.025398**, child guards 0 bad, worst child \|t\| 0.8551 /
0.9294, closest to 0 7.29e-5). The repair children were emitted and
kernel-checked as well.

## 3. Fleet emission

`scripts/emit_fleet.py` (463 leaves, 16/module → `FleetT10_00..28` + `_Ctrl`) and
`scripts/emit_repair.py` (100 children → `RepT10_00..06`); namespace
`Kepler.Text.QitnpeaTag10Fleet`; common prelude = the probe's (packed ruleX,
`lit7P`, `packQRup`); per leaf `Lo/Hi/Cq/Wq/Cert/W/W_le/W_nonneg/Check`.

* per leaf: 413 program nodes (1 zero + 412), **14 tag-10**, 9 sqrt, 9 inv;
* sources: 204,885 lines (fleet) + 44,266 lines (repair) = 249,151 lines;
* no `sorry` / `admit` / `native_decide` / `axiom` anywhere (token scan).

`FleetAudit.lean`: imports all 36 data modules + Ctrl and `#print axioms` on
each of the 563 `#Check` theorems and the 4 controls.

## 4. Kernel build (serial, `nice -n 19`, island `lean -o`)

37 modules, one lean at a time; guard (`lean ≤3` global incl. other lanes,
RSS < 24 GB, pressure < 2) passed on every start (`[guard] go` lines in
`logs/fleet_progress_main.log` / `_rest.log`).

| block | modules | leaves | wall | CPU (user+sys) | max RSS |
|---|---:|---:|---:|---:|---:|
| fleet (463) | 29 | 463 | **3,660.6 s = 1.0168 h** | **4,097.0 s = 1.1380 h** | **8.63 GB** |
| repair (100) | 7 | 100 | **830.0 s = 0.2305 h** | **922.8 s = 0.2563 h** | 8.49 GB |
| **all emitted** | **36** | **563** | **4,490.5 s = 1.2474 h** | **5,019.7 s = 1.3944 h** | **8.63 GB** |

Module wall: fleet mean **126.23 s** (min 116.76, max 134.57); repair mean
118.56 s (last module 4 leaves = 37.05 s). Control module 5.18 s.

Marginal estimates (same estimator as the probe: 16-leaf module minus the
1–2-leaf calibration): **7.489 s/leaf real, 8.365 s/leaf user** on the fleet;
7.925 s/leaf real on the repair block. Per-leaf average including the module
fixed cost: 3,660.6/463 = **7.91 s/leaf real**, 4,097.0/463 = 8.85 s/leaf CPU.

All 29 + 7 module builds rc=0, 0 error lines, olean present, one theorem per
leaf (`work/verify_all.json`: `563/563`, `problems: 0`).

Note: the first runner process was killed by the platform mid-`FleetT10_28`
(recovery event, no math implication); the resumed runner built
`FleetT10_28` + 7 repair modules rc=0 (`logs/fleet_progress_rest.log`).
`FleetT10_28` was never double-counted (its killed attempt has a 0-byte
`.time`; the successful attempt is 119 s).

### 4.1 Against the probe's 7.64 s/leaf and the 2.29 h projection

| quantity | projection | measured | delta |
|---|---:|---:|---:|
| marginal `γ4` real (probe estimator: 16-leaf vs 1–2-leaf) | 7.64 s/leaf | **7.489 s/leaf** | **−2.0 %** |
| marginal `γ4` user CPU | 8.20 s/leaf (probe 4-leaf vs 1-leaf) | 8.365 s/leaf | +2.0 % |
| 463-leaf `γ4` fleet wall | 0.982 h (463·7.64) | **1.0168 h** (+module fixed) | **+3.8 %** |
| `γ4` side with the required 50 slack-repair splits (100 children) | 0.982 h (+repair not projected) | **1.2474 h** | +27 % |
| full route (tag-10 `γ4` + pilot rad2 1.22 h + rad2 module overhead ≈0.04 h) | 2.29 h | **≈2.51 h** | **+9.6 %** (0.94× the 2.66 h 3× band) |

The fleet itself reproduces the probe's marginal (slightly better in wall,
slightly worse in user CPU); the only new cost is the 50 mandatory slack-repair
splits (+0.23 h), which the probe's single-leaf sample did not reveal.

## 5. Axioms

Because every fleet module defines its own common prelude (`lit7P`,
`packQRup`, …) in the same namespace, the modules cannot be imported into one
Lean file (a single audit failed with `environment already contains
'...lit7P'` — the per-module proof assets themselves are unaffected). The audit
is therefore **one lean run per module** (37 runs, rc=0 each), concatenated in
`logs/FleetAudit_all.out`:

* **567 probes** (`#print axioms` on 563 `#Check` theorems + the 4 controls);
* **all 567 = `[propext]`**; **0 with `sorryAx`**; nothing else.

Representative raw lines:

```
'Kepler.Text.QitnpeaTag10Fleet.L0000Check' depends on axioms: [propext]
'Kepler.Text.QitnpeaTag10Fleet.L0462Check' depends on axioms: [propext]
'Kepler.Text.QitnpeaTag10Fleet.R0099Check' depends on axioms: [propext]
'Kepler.Text.QitnpeaTag10Fleet.neg_range10_two' depends on axioms: [propext]
'Kepler.Text.QitnpeaTag10Fleet.neg_range10_1001' depends on axioms: [propext]
'Kepler.Text.QitnpeaTag10Fleet.pos_range10_one' depends on axioms: [propext]
'Kepler.Text.QitnpeaTag10Fleet.pos_range11_two' depends on axioms: [propext]
```

## 6. Determinism

Two independent generations (same `work/exact_g4_leaves.json`, same code):
`src/Kepler/Text/QitnpeaTag10Fleet/` vs `work/gen2/` — **47/47 files
sha256-identical** (29 fleet modules, Ctrl, 7 repair modules, `FleetAudit.lean`,
`manifest.json`, `repair_leaves.json`); `logs/determinism_check.log`.

## 7. Cover completeness

`scripts/cover_check.py` on the final cover (413 unsplit + 100 children) against
the 463 exact boxes: **containment one-owner OK, exact rational 6-dim volume
tiling OK for all 463 boxes, pairwise disjoint OK, 0 problems**
(`work/cover_check.json`). Splits are subdivisions of the original boxes only.

## 8. Caveats / not done

1. **rad2 leaves are not in this lane** (3,757 packed rad2 leaves at 1.17 s/leaf,
   pilot projection 1.22 h): the 2.29 h projection comparison therefore uses the
   pilot's rad2 number unchanged.
2. **`sRoot` alignment + 8-case assembly** are not built (per work order).
3. The 50 slack-repair splits are a *pre-kernel* finding (tag-10 enclosure loss),
   not `pCheckX` failures; they are reported separately so the 463-leaf
   `pCheckX` measurement stays comparable to the probe's 7.64 s/leaf.
