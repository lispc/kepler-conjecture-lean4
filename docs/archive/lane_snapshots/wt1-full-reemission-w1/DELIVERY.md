# DELIVERY — lane `wt1-full-reemission-w1`

**Base HEAD** `23133b226` (task dispatch) / observed at delivery `7da8ae4fe` (two
docs-only commits; no code drift: the only changed file since base is
`docs/priority-queue.md`). **Lean 4.32.2**, main repo **tracked zero changes**,
lane pool copy-style with 0 symlinks, one Lean at a time.

## Verdict (one paragraph)

**NO-GO for the in-place replacement as specified, with the FQN/statement half
proven and the cost half measured to be a regression.** The pilot's 428-line /
352-KB / 24.6-s figure is a **marginal** cost: `DcT2W1DC15873` *imports*
`W1DC15873` (6,139 lines, 5.4 MB olean) and only re-checks the DAG. A
self-contained in-place leaf must still carry the per-leaf `JetMem` proofs of
its 20 literals (13 constants + the `DltCorner` bracket + 6 `matan` arms), which
the landed `DcT2` (tags 0–5) cannot re-derive: measured on
`W1DC_15871_LL_zero_0`, the re-emission is **2,774 vs 3,506 lines (0.79×)**,
**3,042,000 vs 3,597,320 B olean (0.85×)**, **39.10 vs 32.16 s wall (1.22×)**
and **8.76 vs 7.36 GB RSS (1.19×)** — same statement, same trust class, but
**slower to compile**, which is the metric the re-emission was meant to improve
(221-leaf projection ≈ 2.46 h vs 1.97 h). The FQN surface is nevertheless
preserved and proven: all 221 generated leaves have byte-identical `D`,
`Top_pos` and `fTop_eq_w1F3Z/O` statement types, 10 representative leaves compile
`rc=0` with standard three axioms / zero `sorryAx`, and
`W1DCAssembly15871` compiles unchanged against its 5 re-emitted leaves.

## The structural finding (why the pilot ratio cannot be reached in place)

`gen_m9.py` emits, per leaf, three things that `DcT2` does **not** remove:

1. the box data (`I4..I6`, `c`, `w`, `wz*`, `D`, `c_mem`, `seg_mem`, `w_abs`) — ~210 lines;
2. the `Dlt` corner bracket and its monotonicity proof — ~250 lines;
3. the 6 `matan` hull literals per pass: endpoint arms (`dMatan9/Wp/U9/
   TightW+Mir`), `dSqrt` literal lemmas (9 kernel `decide`s each), endpoint
   `mem` facts, hull gates, `dMatanDHullPos/Neg/Cross` — **1,357 of the new
   leaf's 2,688 declaration lines (50%)**.

Items 1–2 are per-box data; item 3 is per-box data plus `rfl`/`decide`
obligations about literals. `DcT2`'s tags 0–5 can recompute the *value tree*
(457 lines of node list + runs replace ~1,100 lines of `def J…`/`_mem`/`ev_`/
`p_` theorems), but no rule can compute `dSqrt` (kernel `Nat.sqrt` does not
reduce on symbolic terms, per `DCJet.lean`), and `matan` membership is not a
computable predicate. A generic matan/Dlt checker would require a **new tracked
adapter module** (tags for `dSqrt`-literal and hull steps plus their soundness),
which is outside this lane's "do not touch `DcT2`" and "the leaves are ignored
files" remit.

Pilot numbers, restated with their real scope:
`428 lines / 352 KB / 24.6 s` are the **overlay** cost on top of the 6,139-line
landed leaf it imports; the in-place equivalent is
`2,774 lines / 3.04 MB / 39.1 s` for a 3,506-line leaf.

## FQN / consumer audit (221/221)

`~/.kimi-code/bin/rg` over `W1DCAssembly15866..15874`: the **only** leaf FQNs
consumed are

| FQN | refs | role |
|---|---|---|
| `<leaf>.D` | 221 | `Set (Fin 3 → ℝ)`, used to build `x ∈ D` from box-membership |
| `<leaf>.Top_pos` | 221 | `∀ x ∈ D, 0 < fTop x`, the positivity fact |
| `<leaf>.fTop_eq_w1F3Z` (156) / `fTop_eq_w1F3O` (65) | 221 | `fTop = w1F3Z/O`, the mode bridge |

Nothing else is referenced (no `Box.*`, `Pt.*`, `V`, `G`, `fTop` directly).
`W1DCAssemblyFinal`, `Wt1Glue`, `NliBanks21` do not mention `W1DC_*` at all.
All 221 leaves have the same tree topology (`140`/`142` `J`-defs per pass; the
only variation is the `mode=one` `Lf4·DihC` fan), and the generated tree's
`D` / `Top_pos` / `fTop_eq_*` declaration **types are byte-identical** to the
originals for all 221 (`logs/fqn_audit.tsv`, columns `*_identical` all true).

## What was built

1. `gen/gen_t2.py` — the re-emitter. It reuses the landed generator machinery
   (`lean/scripts/wt1emit/{gen_m9,dcrep,node_table}.py`, read-only) for the
   exact box data / slot functions / constant jets / `matanHull` / Dlt corner
   data, and emits:
   * the same `D`, `c`, `w`, `wz*`, `fTop`, `fTop_eq_w1F3Z/O`, `Top_pos` statements;
   * the two `T2Node` lists (13 shared-constant literals + the leaf's own tree
     in file order), staged so each `matan`/`Dlt` literal proof obtains its
     argument's `JetMem` from a **prefix fold** of the same list
     (`jetMem_of_run` + `by rfl` pinning), not from the original `_mem` chain;
   * the two `decide +kernel` root checks (`runB`, `runP`), the per-literal
     arm/hull proof blocks (kept verbatim in meaning), the integer slack, and
     `Top_pos` via `t2Terminal_sound`.
2. `new/lean/Kepler/Text/TaylorSecond/W1DC_*.lean` — **all 221 generated**
   (deterministic; mean 2,780 lines, min 2,239, max 2,953; 62 MB total).
3. **10 compiled** (all `rc=0`, zero `sorryAx`, standard three), covering:
   `W1DC_15871_LL/LR/RLL/RLR/RR_zero_0` (a full assembly case),
   `W1DC_15874_LLRR_one_0` (mode `one`), `W1DC_15866_LLLLL_zero_0`
   (cross-zero `matan` arms), `W1DC_15873_RRLR_one_0__b1` (the `__b` split form),
   `W1DC_15869_LLLLLLL_zero_0` and `W1DC_15872_LL_zero_0` (further cases).
4. **`W1DCAssembly15871` compiled `rc=0`** against the 5 re-emitted leaves
   (`case_pos : [propext, Classical.choice, Quot.sound]`) — the FQN surface is
   proven consumer-compatible.
5. **2 negative controls** (`nc/W1DC_Neg_15871.lean`, kernel-rejected, no
   `sorryAx`): `ncCoord` (coordinate axis 3 ⇒ fold `false`), `ncSlack` (forged
   `wz0·10^12` ⇒ terminal slack `¬ > 0`). The pilot's 6 controls remain in
   `TaylorCert/DcT2Neg.lean`.
6. `install.sh` (rsync `-a --update`, refuses on tracked modifications) and
   `run_full.sh` (the **not-run** full-fleet command).

## Cost (apples-to-apples, same pool/toolchain/host, one Lean at a time)

| metric | landed leaf | T2 re-emission | ratio |
|---|---|---|---|
| lines (`15871_LL`) | 3,506 | 2,774 | **0.79×** |
| bytes | 293,623 | 292,347 | 0.996× |
| olean | 3,597,320 B | 3,041,968 B | **0.85×** |
| wall | 32.16 s | 39.10 s | **1.22×** |
| RSS | 7.36 GB | 8.76 GB | 1.19× |

10-leaf sample: new wall 37.93–42.47 s (mean 39.98 s), RSS 8.44–8.82 GB, olean 0.844–0.849×.
Fleet projection: lines 777,090 → **614,538** (−20.9%); olean 765.7 MB (current
main pool) → **≈ 649 MB** (−15%); wall ≈ **2.46 h vs 1.97 h (+25%)**.
(The task brief quoted 1,197 MB olean from the 2026-11-28 batch; the current
4.32.2 main pool sums to 765.7 MB over the same 221 files.)

## Why the full 221 was not compiled

The replacement is a **compile-time regression** (+25% fleet wall, +19% RSS)
for a 15% olean / 21% line reduction; the acceptance target (`0.07×` lines,
`0.065×` olean) is missed by an order of magnitude because the pilot was
marginal. Per AGENTS.md §7 ("止损比硬凑好"), the lane stops after proving the
statement/API half and measuring the cost half. The full tree and the exact
command (`run_full.sh`) are delivered so the orchestrator can overrule this
decision; nothing is installed.

## Recommendation

1. **Do not install the tree.** Keep the leaves as-is.
2. If olean size matters more than wall, the tree is ready (`install.sh`,
   221 files); expect ~2.5 h for a full serial compile and ~650 MB oleans.
3. If the pilot's ratio is the goal, open a follow-up lane for a **generic
   matan/Dlt literal checker** (new tracked module in `TaylorCert/`, e.g.
   `DcT2M`): it would move the ~1,357-line per-leaf literal proofs into one
   reusable soundness development and is the only route to the 428-line form.
   It needs a DEF-FIX-style charter because it changes the adapter layer.

## Reproduce (lane pool + one leaf)

```bash
LEAN=~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean
# pool: copy-style mirror of the 4.32.2 closure (hardlinks, no symlinks)
cd ~/repos/kepler-conjecture-lean4/lean
for D in $(lake env printenv LEAN_PATH | tr ':' ' '); do
  rsync -a --include='*/' --include='*.olean' --include='*.olean.*' --include='*.ir' \
        --include='*.ilean' --exclude='*' --link-dest="$D" "$D/" /tmp/wt1-pool/
done
# drop the stale W1DC/DcT2 hardlinks before writing anything
find /tmp/wt1-pool -type l -delete
find /tmp/wt1-pool -path '*TaylorSecond/W1DC_*' -delete
find /tmp/wt1-pool -path '*TaylorCert/DcT2*' -delete
nice -n 19 env LEAN_PATH=/tmp/wt1-pool $LEAN -o /tmp/wt1-pool/Kepler/Text/TaylorCert/DcT2.olean \
  Kepler/Text/TaylorCert/DcT2.lean
python3 -I gen/gen_t2.py --id W1DC_15871_LL_zero_0 --out /tmp/x.lean
nice -n 19 env LEAN_PATH=/tmp/wt1-pool $LEAN -R new/lean -o /tmp/wt1-pool/Kepler/Text/TaylorSecond/W1DC_15871_LL_zero_0.olean \
  new/lean/Kepler/Text/TaylorSecond/W1DC_15871_LL_zero_0.lean
```

## Files

```
new/lean/Kepler/Text/TaylorSecond/W1DC_*.lean   # 221 generated leaves
install.sh  run_full.sh
gen/gen_t2.py  gen/analyze_leaf.py  gen/breakdown.py           # generator + audit
nc/W1DC_Neg_15871.lean                                          # 2 negative controls
logs/*.log  logs/fqn_audit.tsv  logs/leaf_inventory.txt         # evidence
SHA256SUMS  DELIVERY.md  Evidence.md
```
