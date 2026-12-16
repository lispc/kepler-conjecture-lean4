# DELIVERY — `6d-segmented-fold-w1` (6D Step 5, segmented fold)

Lane `6d-segmented-fold-w1` (user-approved "Step 5 分段 fold：做"). Lean
**4.36.0** (`~/.elan/toolchains/leanprover--lean4---v4.36.0`), Mathlib
`fc4f59e577fe`. Work dir `/tmp/6d-segmented-fold-w1`; this snapshot.
Main repo HEAD `a88dadbf` — **zero tracked changes** (not landed, not pushed).
Date: 2026-11-30.

**Verdict — partial, with the wall precisely characterised.**

* **Delivered and gated**: the segmented-fold kit (`SegKit`), the compressed
  head chain (`SegChain`), both soundness theorems **standard three, zero
  `sorryAx`**, at the **default** limits (no `set_option`, `maxRecDepth = 1000`).
* **Verified on `big264Cert`** (the 264-node certificate whose one-shot
  `decide` is blocked): the **entire 95-node product chain** now decides —
  `preCheck264_1` (nodes 0..76, 42 chain muls) and `preCheck264_2` (nodes
  77..129, 53 chain muls), plus the chain head link `firstLink264` (B + five
  `matan`) and three 10-node `sub` links.
* **Not closed**: the `sqrt` / `inv` / linear-sum tail links.  Measurement
  shows the residual wall is **per-op, not per-segment**: 10 `sub` nodes
  decide, while a 10-node segment containing `dSqrt`/`dInv`/`dAdd`-sum nodes
  hits the default limit.  The `qi_inv` (division) and `dVB`/`dPB`
  recomputation depth of those ops is itself at the budget, so no finer *fold*
  segmentation removes it.  The next step is representation-level (see §5).

---

## 1. What is delivered

| file | bytes | role | axioms |
|---|---:|---|---|
| `Nli6d/SegKit.lean` | 13,746 | `Fold_append`, Bool equality kit (`qrEqB`…`nodesEqB` + soundness), `foldIsB`/`foldHeadIsB`/`foldSegsB`, `checkNLI6Seg`, **`checkNLI6Seg_sound`** | standard three |
| `Nli6d/SegChain.lean` | 14,898 | `lastJet`, `foldFullB`/`foldFullIsB`, `foldLinksB` (**compressed head chain**), `checkNLI6Chain`, **`checkNLI6Chain_sound`** | standard three |
| `Nli6d/ChainData264.lean` | 1,111,604 | generated literals: prefix segments + hand-offs (`pre1`, `pre2` = the chain base), 14 head jets | — |
| `Nli6d/ChainCheck264.lean` | 5,545 | the **verified** decisions on `big264Cert` (§3) | `[propext]` |
| `Nli6d/ChainLeaf264.lean` | 11,731 | `ctx264c`/`sStep264c`/`hstep264c`, `chainRootEq264`, `leaf264Aux` (end-to-end, chain check as hypothesis) | standard three |
| `archive/SegData264.lean` (not in the patch) | 7,129,758 | the 8-segment full-compare layout, kept as evidence | — |
| `archive/SegCheck264.lean` (not in the patch) | 3,662 | the 8-segment decisions (only `seg1`/`seg2` close in the final layout) | partial |
| `archive/SegLeaf264.lean` (not in the patch) | 4,146 | the 8-segment instance (superseded by `ChainLeaf264`) | standard three |
| `Nli6d/SegAudit.lean`, `Nli6d/Audit.lean` | 729 / 1,180 | single-entry axiom audits | — |
| `Nli6d/MChainBase.lean`, `MChainPre1.lean` | ~1 KB | measurement floor / marginal | — |
| `gen/seg6.py`, `gen/chain6.py`, `gen/probe_sizes.py`, `gen/probe_seg3.py`, `gen/cert6.py` | — | exact `QR`/`QI` simulators + emitters | — |

The landed Step-4 modules (`Nli6d/Sound.lean` etc.) are **byte-identical** to
the `nli-6d-step4-w1` snapshot and were read from the pool, never modified.
`Sound.lean`/`checkNLI6`/`sRoot`/`fold_sound` are untouched; everything new is
additive.

## 2. The two soundness theorems (Phase 1)

**`checkNLI6Seg_sound`** (`SegKit`) — full-compare segment chain:

```
checkNLI6Seg pre cert segs outs root :=
  nodesEqB segs.flatten cert.nodes && segs.all (seg.all pre) && dBoxOK cert &&
  foldSegsB (evalStep cert) segs outs [] root && dSlackOk cert.wq root
⊢ ∀ x ∈ ctx.D, 0 < (sRoot cert ctx sStep).f x
```

The conclusion is **exactly `checkNLI_sound`'s**; the composition is
`Fold_append` per segment + one landed `fold_sound` at the end (the Step-4
`checkNLI_sound` body with a segmented start).

**`checkNLI6Chain_sound`** (`SegChain`) — compressed head chain:

```
checkNLI6Chain pre cert preSegs preOuts base firstSeg h0 restSegs restHeads
⊢ ∃ r : SJet …, r.X = lastJet h0 restHeads ∧ ∀ x ∈ ctx.D, 0 < r.f x
```

Each link is `foldHeadIsB step seg (h :: base) h'` over the **same fixed
literal base**; a link consumes one cell per node, so the compressed
accumulator preserves the certificate's own `idxGetG` arithmetic (the
out-of-range index is `Nat`-truncated to the head, which is exactly the linear
chain's predecessor).  Soundness is local: `fold_sound` per link from the
semantic accumulator `r :: baseSem` (`r.X = h`, `baseSem.map X = base`).  The
conclusion is existential because the chain never reconstructs the full
`sRoot` fold.

Both are `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`
(`logs/audit-01.out`, `logs/segaudit-01.out`).

## 3. The verified 264-node decisions (Phase 2, part 1)

`big264Cert` node map: cst 10 + coord 6 + O 6 + S 6 + T/N 10 = 38; **product
chain 35..129 (95 muls)**; Q/U/W/BB/B 130..134; matan 135..140; sqrt 141..150;
inv 151..163; D 164..198; **linear sum 199..263 (65 adds)**.

| theorem | nodes | content | result |
|---|---|---|---|
| `preCheck264_1` | 0..76 | 42 chain muls, full compare | **✓ `[propext]`** |
| `preCheck264_2` | 77..129 | 53 chain muls, full compare (= the chain base) | **✓ `[propext]`** |
| `firstLink264` | 130..139 | B + 5 `matan`, head link from the base | **✓ `[propext]`** |
| `link264_3` | 160..169 | 10 `sub` | **✓ `[propext]`** |
| `link264_4` | 170..179 | 10 `sub` | **✓ `[propext]`** |
| `link264_5` | 180..189 | 10 `sub` | **✓ `[propext]`** |

The one-shot block on these exact nodes is Step 4's `Measure264Blocked`
(`(kernel) deep recursion detected`, 7–8 s).  The 95-mul chain is the part the
Step-4 workorder named; it is now decided in two segments at the default limit.

## 4. The residual wall (Phase 2, part 2) — measured

**The fold is not the wall.** `probes/p7_fold_take.lean` decides
`(Fold (evalStep big264Cert) (nodes.take N) []).isSome` for
N = 200, 220, 229, 240, 250, 260, **264** — seven decisions, all pass, module
**13.68 s / 118.1 G** (no data forcing).  The wall is **forcing the jet data**
(`dVB`/`dPB`/`dErr` recomputation nested along the data chains).

**Full-compare segments** (`probes/p10_sizes.lean`, prefixes of `big264Cert`):
69 ✓, 89 ✓, **109 ✗** ⇒ ≈ **60 product-chain muls per decision max**.

**Linear-sum segments** (`probes/p12_sum.lean`, head-only, nodes `[130, 130+L)`):
20/50/70/80 ✓, **90 ✗**, **95 ✗** (heads at nodes 209/219/224; 11 adds pass,
21 fail) ⇒ ≈ **11 adds per decision max**, regardless of segment length.

**The ops are the residual wall** (`ChainCheck264` recurrence): 10-node `sub`
links decide, but

| link | nodes | content | result |
|---|---|---|---|
| `link264_1` | 140..149 | 1 `matan` + 9 `sqrt` | ✗ |
| `link264_2` | 150..159 | 1 `sqrt` + 9 `inv` | ✗ |
| `link264_6` | 190..199 | 9 `sub` + the first sum `add` | ✗ |
| `link264_7` … `link264_13` | 200..263 | sum adds | ✗ |

i.e. `dSqrt` (`sqSecond` → `qi_inv`), `dInv`, and the linear-sum `dAdd` chain
each sit at the default depth budget **by themselves** at these magnitudes
(the same certificate's `dMatan`, five in one segment, passes).  No finer fold
segmentation can lower a single op's forcing depth — the remaining lever is
the representation (§5).

**The 8-segment full-compare layout** (`SegData264`/`SegCheck264`) is kept as
the alternative measurement: `seg1` (77 nodes), `seg2` (53), `seg4`–`seg7`
(12-add full compares from 12/11-add spacing) decide; `seg3` (the arithmetic
segment over a base containing the 95-mul chain) and the composed check do
not — the same per-op wall plus the "no full compare may see the 95-mul chain
end" constraint.

## 5. What the next step must be (design, not implemented)

Ordered by expected payoff, all representation-level:

1. **Literal (tag-7) hand-offs for the unary outputs** — the certificate
   format already has tag `7` (a whole `Jet n` literal).  Replacing the
   `sqrt`/`inv`/`matan` outputs by tag-7 literals whose values are the emitted
   ones would make their forcing shallow; needs an emitter change and an
   extension of the equality kit (`nodeEqB` already compares `lit`).
2. **Division-free unary data** (`qi_inv`/`qr_inv` currently use `Int.ediv`
   on 256-bit numbers) — a `QR`-level change, `DEF-FIX` territory.
3. A **balanced** terminal sum in the *certificate* (the Step-4 generator has a
   `balanced=True` mode): removes the 65-add chain, but changes the object.
4. Keep the 8-segment/chain split for the product chain (already verified) and
   only rework the tail.

## 6. Cost measurements (all `/usr/bin/time -l`, `logs/*.time`)

| module | wall s | instr | RSS GB |
|---|---:|---:|---:|
| import floor (`MeasureBase`, Step 4) | 3.19 | 38.1 G | 5.46 |
| `SegKit` | 3.69 | 41.7 G | 5.91 |
| `SegChain` | 3.60 | 40.9 G | 5.91 |
| `MChainBase` (ChainData264 import floor) | 3.56 | 38.3 G | 5.87 |
| `ChainData264` (1.1 MB literals) | 6.48 | 103.8 G | 6.08 |
| `MChainPre1` = floor + `preCheck264_1` | 18.68 | 152.4 G | 8.99 |
| `ChainCheck264` (6 verified decisions incl. the 95-mul chain) | 40.47 | 335.4 G | 9.41 |
| `ChainLeaf264` | 3.89 | 42.7 G | 5.91 |
| `Audit` | 3.51 | 38.3 G | 5.87 |
| `p7` fold-only 200..264 (7 decisions) | 13.68 | 118.1 G | 6.37 |
| `p10` full compares 69/89/109 | 53.45 | 573.0 G | 10.16 |
| `p12` sum heads 150..224 | 22.21 | 324.4 G | 6.59 |
| (archived) `SegData264` 8-segment literals | 24.41 | 461.5 G | 6.95 |
| (archived) `SegCheck264` 8 decisions, 3 fail | 76.1 | 607.7 G | 13.06 |

**Marginals.** `preCheck264_1` (77 nodes, 42 chain muls, full compare) =
**15.12 s / 114.2 G** over the `ChainData264` import floor ⇒ **1.48 G/node**
for a full-compare hand-off (it forces each node's whole Hessian:
`dVB`/`dPB`/`dErr` recomputation), versus **0.42 G/node** for the Step-4
one-shot terminal.  The chain links are much cheaper (≈ 4 G per link:
`ChainCheck264` − `MChainBase` = 297.1 G for 77+53+10+30 = 170 nodes of which
123 are the two full compares).

Comparison to Step 4's one-shot 229-node anchor (**15.81 s / 134.0 G /
8.27 GB**): the segmented route decides the pieces the one-shot 264 cannot, at
≈ 3.5× the instructions per node.  This is the *cost* of making the 264-node
DAG decidable at all; the one-shot 264 remains blocked.

## 7. Trust and discipline

* Axioms: `logs/audit-01.out` — `checkNLI6Seg_sound`, `checkNLI6Chain_sound`,
  `hstep264c`, `chainRootEq264`, `leaf264ChainAux` standard three; every
  decision `[propext]`.  Zero `sorryAx` in every delivered module's log.
* No `axiom`/`sorry`/`admit`/`native_decide`; the only `set_option` is
  `autoImplicit false`.  **No `maxRecDepth`/`maxHeartbeats` raised anywhere**
  (`grep -n 'set_option maxRecDepth'` = 0 over the delivered sources).
* ≤1 Lean of this lane at a time (`GUARD_LEAN_MAX=1`, `guard_wait` before every
  compile); no `exec`, no `lake build`, no `auto_gate.sh`, no instrument.
* Main repo tracked files: **zero changes**; pool copy-only, 0 symlinks.

## 8. Pool and reproducibility

* Base pool `/tmp/nli436-base/pool` **read only**.
* Lane pool `/tmp/6d-segmented-fold-w1/pool/Nli6d/` (copy of the Step-4
  oleans + this lane's new oleans; 0 symlinks).
* `buildchain.sh` rebuilds the green modules sequentially
  (`SegKit SegChain ChainData264 ChainCheck264 ChainLeaf264 Audit MChainBase
  MChainPre1`); `SegCheck264`/`SegData264` are the alternative measurement and
  are built by `build.sh` on demand.
* `gen/cert6.py` is the Step-4 validated exact simulator; `gen/seg6.py` and
  `gen/chain6.py` re-use it (all emitted values are the simulator's integers,
  and every hand-off used in a delivered decision is kernel-checked).
* `SHA256SUMS` lists every file in this snapshot (154 files, 0 symlinks,
  `shasum -c` clean).

## 9. The patch

`patch.diff` (1,276 lines, **9 files**, all *new* files under `lean/Nli6d/`:
`SegKit`, `SegChain`, `ChainData264`, `ChainCheck264`, `ChainLeaf264`, `Audit`,
`SegAudit`, `MChainBase`, `MChainPre1`).  Headers are `a/lean/... b/lean/...`
(the diff was produced with `git add -N` in a scratch tree).

* `git apply --check` against the main repo at **`c1b0210d`** (the workorder's
  `a88dadbf` plus later landings): **clean**.  The patch is pure additions, so
  it applies to `a88dadbf` as well.
* Compiling the patched tree needs the **Step-4 `Nli6d/*` module set**, which
  is *not* in the repo (`nli-6d-step4-w1` snapshot: 16 delivered modules; the
  full buildable set is `/tmp/nli6d/src/Nli6d/`, 37 files).  Land Step 4 first
  (or copy those sources), then the 4.36 island build in `buildchain.sh`.
* The generators (`gen/*.py`) and the probes are in the snapshot only, not in
  the patch.
