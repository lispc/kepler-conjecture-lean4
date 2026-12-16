# DELIVERY — lane `wt1-litcheck-pilot-w1`

**Base HEAD** `18d98dc2a` (main repo `kepler-conjecture-lean4`, observed clean for
tracked paths except a pre-existing `docs/priority-queue.md` edit). **Lean 4.32.2**,
lane pool `/tmp/wt1-litcheck-pilot-w1/pool` (hardlink copy of the completed
`wt1-full-reemission-w1` pool, **0 symlinks**), one Lean at a time.
**Main repo tracked zero changes** (the only new artifact is the pure-new module,
delivered as `patch.diff`).

## Verdict: **GO** (A layer, with one coverage gap)

The generic literal checker compresses the pilot leaf from **3,506 to 1,289
lines (0.368×)**, olean **3,597,304 -> 1,927,152 B (0.536×)**, at a 3-run mean
of **39.45 s wall (1.076× the same-session landed leaf; 1.227× the task-quoted
32.16 s baseline)** — below the user's **1.5× kill line (48.2 s)** — and
**8.74 GB RSS** (1.28× same-session / 1.19× historical).  `Top_pos` is the landed statement
(byte-identical `D` / `fTop` / `Top_pos` / `fTop_eq_w1F3Z` types) and depends on
`[propext, Classical.choice, Quot.sound]` only.

The new tracked module `lean/Kepler/Text/TaylorCert/Wt1LitCheck.lean` (1,053
lines) proves, per literal kind, `check = true -> JetMem`:

| kind | checker | soundness | axioms |
|---|---|---|---|
| `dSqrt` literal | `sqrtCheck` | `sqrtCheck_sound` | std three |
| constants (13) | `constCheck` | `constCheck_sound` / `constCheck_sound'` | std three |
| `matan` arm (d9/wp/u9/mir) | `armCheck` | `armCheck_sound` | std three |
| `matan` node (endpoints+hulls) | `matanCheck` | `matanCheck_sound` | std three |
| `Dlt` corner | `dltCheck` | `dltCheck_sound` | std three |
| T2 prefix-fold extraction | — | `jetMem_of_run` | std three |

Design note: instead of one tagged sum `LitData` + a single `litCheck`, the
module has one data type and one `check : Data -> Bool` per literal kind
(`ConstData`/`constCheck`, `DltData`/`dltCheck`, `ArmData`/`armCheck` for the
four `Matan9/Wp/U9/Mir` kinds, plus the shared `SqrtData` and the node-level
`MatanData`/`matanCheck`).  This is the same six-kind surface, but avoids
`match`-reduction defeq blowups in the soundness proofs (a single match on a
structure-literal scrutinee made the generic proofs unfold `dLoGt`/`Int.log2`
bodies, measured at >4M heartbeats; the per-kind unfolding lemmas are `rfl`).

All checks are pure `Bool` functions on integer/rational data: no `Nat.sqrt`
ever reaches the kernel (the `DCSqrtLit.dSqrt_val` square-bracket repair is
wrapped), and the `matan` arms are replayed with the *declared* sqrt output
substituted for `dSqrt`, so the kernel can evaluate them.  No `axiom`, `sorry`,
`admit` or `native_decide`.

## What the pilot replaced

The landed leaf's 1,357-line per-literal proof block (13 constants + `DltCorner`
+ 12 `matan` endpoint arms) becomes **~200 lines of `LitData` + one-line
`decide +kernel` checks**: 13 constant entries (each a `ConstData`, a
`constCheck = true` decide and a `JetMem` by soundness), one `DltData` (lo/hi
grid + bracket) with `dltCheck`, and 12 `MatanData` per node (`ArmData` pairs
with `SqrtData` declarations) with `matanCheck`.  The rest of the leaf (box
data, 152 slot functions, T2 node lists, terminal) is unchanged from the
full-reemission pilot.

## Cost (same pool/toolchain/host, one Lean at a time, 3 runs)

| metric | landed leaf | this pilot |
|---|---|---|
| lines | 3,506 | **1,289 (0.368×)** |
| olean | 3,597,304 B (same-session) | **1,927,152 B (0.536×)** |
| wall (3-run mean, same session) | 36.65 s | **39.45 s (1.076×)** |
| wall vs task baseline 32.16 s | 32.16 s | **39.45 s (1.227× < 1.5× kill)** |
| RSS (3-run mean) | 6.81 GB (same session) / 7.36 GB (historical) | **8.74 GB (1.28× / 1.19×)** |

Reference from the previous lane (same host): T2 in-place re-emission 2,774
lines / 3,041,968 B / 39.10 s / 8.76 GB.

## Projection (221 leaves)

Using the measured per-leaf ratios (one representative leaf; the previous lane
verified 221/221 statement identity and compiled 10 leaves):

* lines 777,090 -> **~285 k (0.367×)**;
* olean 765.7 MB -> **~406 MiB / 426 MB (0.53×)**;
* wall 1.98 h -> **~2.42 h (1.22×)**, still below the 1.5× per-leaf kill.

**B layer (shared DAG) estimate**: after this layer the per-leaf bulk is box
data + slot functions (~290 lines), the T2 node lists/certificate (~470) and
the terminal (~60).  A shared DAG can compress the certificate part only;
realistic further gain is ~300-400 lines/leaf (to ~0.25× original), and it
would also need the shared per-pass data.  It is not attempted here.

## Coverage gaps (explicit)

1. **Negative-endpoint `matan` brackets** (`lkB_matan_neg_pt` artanh rationals)
   and the **zero endpoint** (`matan 0 = 1`) are NOT in `LitData`: the pilot
   leaf `W1DC_15871_LL_zero_0` has only positive endpoints.  The 8 D1
   cross-zero leaves (e.g. `15866`) need 2 more endpoint kinds before the full
   221 fleet can be re-emitted.
2. `DltData` hardcodes the `2^-200` grid and the wide-base thresholds
   (`2.4618`, `2`); all 221 boxes use that grid, but a different grid would
   need a new scaling lemma.
3. `ConstData` covers the 13 shared constants only (that is all the leaves use).

None of these blocks the pilot measured here; item 1 is the first task for a
221-leaf rollout.

## Reproduce

```bash
LEAN=~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean
POOL=/tmp/wt1-litcheck-pilot-w1/pool
# module
nice -n 19 env LEAN_PATH=$POOL $LEAN -R root/lean -o $POOL/Kepler/Text/TaylorCert/Wt1LitCheck.olean \
  root/lean/Kepler/Text/TaylorCert/Wt1LitCheck.lean
# pilot leaf
python3 -I gen/gen_litcheck.py --id W1DC_15871_LL_zero_0 --out /tmp/pilot.lean
nice -n 19 env LEAN_PATH=$POOL $LEAN -R root/lean -o /tmp/pilot.olean /tmp/pilot.lean
# negative controls (needs the pilot olean in the pool)
nice -n 19 env LEAN_PATH=$POOL $LEAN -R root/lean -o /tmp/neg.olean \
  root/lean/Kepler/Text/TaylorSecond/W1DC_15871_LL_zero_0_Neg.lean
```

## Files

```
patch.diff                                   # the tracked new module
new/lean/Kepler/Text/TaylorCert/Wt1LitCheck.lean   # same content
new/lean/Kepler/Text/TaylorSecond/W1DC_15871_LL_zero_0.lean  # the pilot leaf
gen/gen_litcheck.py                          # the re-emitter
nc/W1DC_15871_LL_zero_0_Neg.lean             # 6 negative controls
logs/                                        # compiles + 3x measurements
SHA256SUMS  DELIVERY.md  Evidence.md
```
