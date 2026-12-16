# DELIVERY — lane `nli-dih-t2-w1` (universal T2 dih kit + RQWUDDU)

**Status: GO.**  `nliRestRQWUDDU` closed (`bank_RQWUDDU` proven, statement text
unchanged); the T2 dih certificate is now a **parameterised kit** with a single
scalar input (`T0 ≥ tan c`) instead of a per-bank `c²` stack.  Everything
below is standard three (`[propext, Classical.choice, Quot.sound]`), zero
`sorryAx`, zero `axiom`/`admit`/`native_decide`.

Lean 4.36.0 + Mathlib `fc4f59e577fe`; workdir `/tmp/nli-dih-t2-w1`; main repo
tracked files **zero changes** (`git status --porcelain` empty, HEAD
`ad3d3034`); `patch.diff` passes `git apply --check`.

## 1. What is landed (4 new modules, 1,519 lines incl. generated tables)

| module | lines | content |
|---|---:|---|
| `lean/Kepler/Nli/DihT2/Kit.lean` | 536 | **the universal kit**: `dihPd` (unclipped) / `dihP` (clipped at `Δ4 = 0`) certificates, `dihP_ge_dihPd`, concavity in `x2,x3,x5,x6,x4` (all parameterised by `T2 = T0² ≥ 0`), `dihXf_eq_of_nonneg_le` (the `c > π/4` mid branch), `dihXf_gt_of_dihP` (**the T2 terminal**), `tan076_lt` |
| `lean/Kepler/Nli/DihT2/RqwudduVerts.lean` | 508 | 32 exact-rational vertex lines for the RQWUDDU corner box (31 on `dihPd` + 1 clipped) |
| `lean/Kepler/Nli/Rqwuddu/EtaBranch.lean` | 179 | reused **verbatim** from `6d-rqwuddu-w1` (eta cylinder, disjuncts 2/3) |
| `lean/Kepler/Nli/Rqwuddu/Close.lean` | 296 | `etaY_comm`, `dihP_pos_corner` (5-fold concavity chain over the 32 vertices), `dihY_gt_corner`, **`rqwudduClosed : bank_RQWUDDU`** |

`patch.diff` = those four files + `lean/Kepler/Nli/Assembly/Nli.lean`
(one import line + `theorem nliRestRQWUDDU : bank_RQWUDDU :=
Kepler.Nli.Rqwuddu.rqwudduClosed`, replacing `:= sorry`; the statement text is
untouched).

## 2. The kit in one paragraph

`dihXf = π/2 + atn2 (√(4·x1·Δ)) (−Δ4)`.  For `0 < c < π/2` and `tan c < T0`,

```
c < dihXf  ⟸  0 < Δ  ∧  0 < 4·x1·Δ − T0²·(max Δ4 0)²         (dihXf_gt_of_dihP)
```

Proof: `Δ4 < 0 ⇒ dih > π/2`; `0 ≤ Δ4 ≤ X ⇒ dih = π/2 − arctan(Δ4/X)` and
`Δ4/X < 1/T0 < 1/tan c`; `X < Δ4 ⇒ dih = arctan(X/Δ4) > c` since
`X/Δ4 > T0 > tan c`.  The clipping `(max Δ4 0)²` is the design key: it is
`≥ P` (so a `dihP > 0` vertex table is *weaker* than the plain one) and it is
**concave in each of `x2,x3,x5,x6,x4`** (composition of the convex
nondecreasing `t ↦ (max t 0)²` with a multi-affine `Δ4`), so 32 vertex lines
close the whole 6-D box.  Without the clip the RQWUDDU corner box needs a
6-cell split (the obtuse vertex has `P = −676` at `x1hi`); with it, **one
cell**.

`c` enters only through `tan c < T0`.  For RQWUDDU, `tan 0.76 = 0.9504515` and
`T0 = 0.953` (`tan076_lt`, quadruple angle at `0.19` with
`tan 0.19 ≤ 0.19236`, clone of the landed `tan0606_lt` shape).

## 3. The cover — and an ERRATA on the `6d` design

`bank_RQWUDDU` = `dihY > 0.76 ∨ eta_y y1 y2 y6 ² > 2 ∨ eta_y y1 y3 y5 ² > 2`
on `[2hminus,2hplus]×[2,√8]⁵`.  Minimal cover = 5 cells (a 3-cell cover is
mathematically false, `6d-rqwuddu-w1` §Q3) — but the `6d` statement of it has
a **gap** and is corrected here:

> **ERRATA (cover).**  `6d-rqwuddu-w1` §Q3 wrote “four cylinders `y ≥ 2.726`
> plus the corner box `y ∈ [2, 2.725]`”.  That leaves the open band
> `(2.725, 2.726)` uncovered.  Correct cover: cylinders at `y ≥ 2.726` and the
> corner box `y ∈ [2, 2.726]` (closed, overlapping at `2.726`), i.e.
> `x ∈ [4, 7.431076]` with `2.726² = 7.431076` — exactly the `EtaBranch`
> corner.  Consequence: the corner box is slightly **larger** than the `6d`
> plan costed (`7.431076` vs `7.425625`), the vertex-table margin drops from
> `+50.1` to `+29.5` (still positive), and `EtaBranch` is reused with **no
> edit**.

The landed cover:

| cell | hypothesis order | disjunct |
|---|---|---|
| A | `2.726 ≤ y6` | `Or.inr (Or.inl _)` — `etaY y1 y2 y6 ² > 2` |
| B | `y6 < 2.726 ∧ 2.726 ≤ y2` | same, via `etaY_comm` |
| C | `… ∧ 2.726 ≤ y5` | `Or.inr (Or.inr _)` — `etaY y1 y3 y5 ² > 2` |
| D | `… ∧ 2.726 ≤ y3` | same, via `etaY_comm` |
| E | all `< 2.726` | `Or.inl` — `dihY > 0.76` via the kit |

Cell E: `y1 ∈ [2.4635, 2.6508]` (`2·hminus ≥ 2.4635` from
`Kepler.NliBanks7.hminus_ge_123175`; `2·hplus = 2.6508` by `rfl`),
`y2,y3,y5,y6 ∈ [2,2.726]`, `y4 ∈ [2,√8]`; `dihY` min there is
**0.7632444** (seam vertex) versus the 0.76 threshold.

## 4. Costs (measured, `/usr/bin/time -l`, 1 lean at a time, `nice -n 19`)

| compile | wall | peak RSS |
|---|---:|---:|
| `NliBanks8` (island, needed for `dihXf_gt_pi_div_two` / `dihXf_eq_arctan`) | 5.8 s | 5.9 GB |
| `DihT2.Kit` | 7.0 s | 6.2 GB |
| `DihT2.RqwudduVerts` (32 quartic vertex lines) | 10.8 s | 6.4 GB |
| `Rqwuddu.EtaBranch` (reused) | 4.5 s | 5.9 GB |
| `Rqwuddu.Close` (chain + bank) | 5.9 s | 5.9 GB |
| **total** | **34 s** | ≤ 6.4 GB |

Replay cost is trivial because everything is a *certificate* (exact rationals
+ `nlinarith`), not a cell enumeration: the whole bank is 32 univariate
quartics plus 5 concavity lemmas.  Parity view (`AGENTS` §7.3): HOL solves the
same object with **37,890 Taylor cells / 3,055 ms** (`qed_log_2012.txt:1130/
1092`); this lane uses **1 box, 32 vertex lines, 0 cells** — the comparison is
structural (interval engine vs polynomial certificate), not like-for-like.

## 5. Phase 3 — reuse assessment (measured, not asserted)

The kit is reusable exactly where a bank carries a bare `dih > c` with
`c ∈ (0, π/2)` on a box.  Measured over each bank's own box (mpmath 40 dps,
`gen/banks6.py`):

| bank | `dih` range on its box | its dih branch | verdict |
|---|---|---|---|
| `RQWUDDU` | `[0.6064, 2.4704]` | `dih > 0.76` | **closed here** |
| `PEMKWU` | `[0.8567, 2.4704]` | `dih > 1.074` | **not dih-only**: the failure set `{dih ≤ 1.074}` spans the whole `y2,y6` range and `y4 ∈ [2, 2.33]` (measured over 4 064 corner+random samples: 308 fail) — not a box, so ≥ 3 extra cells, and the neighbouring branches need `gamma23Keep135X`, `rad2X`, and **three** eta thresholds (`> 2`, `< 1.34²`, `> 1.34²`) |
| `TEWNSCJ` | `[0.9757, 2.4704]` | **none** (`a + b·dih` only) | kit **cannot** close it: needs `gamma23Full8X` (a 9-`matan` channel) |
| `TXQTPVC` | `[0.9757, 2.4704]` | `dih > 2.089 ∨ dih < 1.946` | both thresholds are `> π/2`; `dih < 1.946` is *free* for `Δ4 ≥ 0` (`dih ≤ π/2`), and the residual set `dih ∈ [1.946, 2.089]` is **narrow and box-shaped** (measured: 28/4 064 samples, `y1 ≥ 2.504`, `y4 ≥ 2.686`, all other dims full range) ⇒ a 2-cell split on `y4` at ≈2.68 + a **mirror** of the kit for `c > π/2` (`Δ4 < −tan(c−π/2)·X`, a max-at-vertices/convex direction, ~150 new lines). **Best next target.** |
| `IXPOTPA` | `ΔY < 0` on 62 % of samples | none | `dih` is unreal there; needed branches are `deltaY < 0`/`delta4Y > 0`/`x1Δ vs δ4²` — pure algebra, no kit content |
| `QITNPEAv24003532128` | `[0.9757, 2.4704]` | none (`a + b·dih`) | same as TEWNSCJ |

Kit-general facts established by the two distinct instantiations inside this
lane: `c = 0.76 > π/4` (so the landed `dihXf_ge_pi_div_four` π/4 middle case
is **not** sufficient and the new `dihXf_eq_of_nonneg_le` is load-bearing), and
`T0` is free in `[tan c, 0.9591]` (the upper limit is the seam score
`√(3891/4230)`), i.e. a bank only needs to supply `tan c < T0`.

## 6. Files

| path | what |
|---|---|
| `PLAN.md` | Phase-0 four answers (thresholds/boxes/branches for all 6 debts, parameterisation verdict, cover, GO) |
| `GATE.md` | every `#print axioms`, per-module costs, main-repo `git status`, `git apply --check` |
| `patch.diff` | 4 new modules + the `Nli.lean:1581` sorry swap (import + 1-line proof), `a/lean/… b/lean/…` |
| `lean/Kepler/Nli/DihT2/{Kit,RqwudduVerts}.lean`, `lean/Kepler/Nli/Rqwuddu/{EtaBranch,Close}.lean` | the modules (byte-identical to the patch payload) |
| `gen/` | `core.py` (faithful numeric mirror), `banks6.py` (six-bank table), `corner.py`, `scanP.py`, `vtab.py`, `vcert.py`, `mono.py` (Phase-0 numerics), `emit_verts.py`, `emit_chain.py` (the two Lean generators, exact `Fraction` arithmetic) |
| `logs/` | `gate_*` (authoritative clean rebuild: 0 errors, 0 `sorryAx`), `probe*`, and the iteration logs |
| `env.sh`, `build.sh` | lane harness (island `lean -o`, guard, no `exec`, no `lake`) |
