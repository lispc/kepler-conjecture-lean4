# DELIVERY — lane `taylor-cert-packed-checker-w1` (packed dyadic Int checker)

Base HEAD at lane start: `b918c3e1a1e22e1bf6d856be1d5b7582760a79a9` (+ later docs-only
commits; patch is pure additions and `git apply --check` PASSes against the current
tree). Main repo: **zero tracked changes**, zero symlink; sources live in this
snapshot only, oleans were written to `lean/.lake/build/lib/lean/...` (build
artifacts).

## 1. What is delivered

| module | lines | content |
|---|---|---|
| `lean/Kepler/Text/TaylorCert/PackedArith.lean` | 369 | `PInt`/`PQI` (value `n/2^48`), exact `toQR` (`den = 2^48-1`), `pFloor`/`pCeil` grid rounding, **grid absorption** (`covers_roundQI_p`: a `2^-48`-grid interval containing the exact rational interval contains the kit's `roundQI` image — `2^48 ∣ 2^256`) |
| `PackedOps.lean` | 456 | outward `mul`/`inv`-free interval ops (`add`/`neg`/`sub`/`mul`), `mulUp`/`halfUp`/`iabsUp`, `min4`/`max4` + monotonicity, containment lemmas (`covers_add/neg/sub/mul`) |
| `PackedJet.lean` | 636 | `PJet`, `packJet`, `eL`, `wfP`/`pjWfB`, packed `dSum2`/`dErr`/`dInfl`/`dVB`/`dPB` and **containment of the kit's inflation** (`pSum2_le`, `pPSum_le`, `pErr_le`, `pInfl_le`, `covers_pVB`, `covers_pPB`), validity of `dVB`/`dPB` |
| `PackedRule.lean` | 124 | `pAddJet`/`pSubJet`/`pMulJet` (packed `dMul` mirror, same four-term grouping), `pRuleWith lit7 wp cert` (tags 0–4 packed, tag 7 = **per-cert literal table**, tags 5/6/8/9/10/11 delegated to `evalStep` + outward re-pack), `pFoldWith`, `pKidsOK`, `pCheck` (recompute mode, **no per-node hints**) |
| `PackedBench.lean` | 51 | Ox `vol_t` 93-node slice, 8 leaf boxes, kernel-decided packed checks |
| `PackedNeg.lean` | 134 | 6 negative controls (all `decide +kernel`) |

All lemmas audited (`PackedAudit.lean`): **standard three** (`propext`,
`Classical.choice`, `Quot.sound`), kernel decisions `[propext]`, **zero
`sorryAx`**.

## 2. Measured cost (same machine, same protocol: island `lean -o`, `decide +kernel`)

Ox `vol_t` 93-node slice (`oxNodes`, tags 0–5), same DAG/weights:

| variant | 1 leaf | 8 leaves | 16 leaves | marginal / leaf |
|---|---|---|---|---|
| landed S1 QI (`s1check`, `oxTrace`) | 22.43 s | — | — | **18.99 s** (3-leaf fit: 60.40 s) |
| packed recompute (`pCheck`) | 4.19 s | 9.80 s | 16.36 s | **0.80 s** |

**Checker-only speedup ≈ 23.7×** (18.99 / 0.80), inside the 10–50× target.
Fixed overhead (~3.4 s) is import/olean loading, identical for both arms.

Projection (linear in node count, per-node ≈ 8.6 ms):
93 → 432 nodes ≈ **3.7 s/leaf**; 93 → 736 ≈ **6.3 s/leaf** (CSE 432-node and
HOL 3.606 s comparisons in `Evidence.md`).

C549 93-node leaf (Δ = 1 `sqrt`, 2 `inv`, 1 `atan`, 1 tag-7):
`pCheckNodes … (nodes.take 82) = true`, `… (nodes.take 83) = false` —
the delegated `sqrt` at **node 82** fails the kit's `dSqrtOK` guard because the
guard is tight for the *exact* fold and the packed fold's value box is a few
`2^-48`-ulps wider. This reproduces the landed JetTrace finding (node 82) and is
the documented C549 blocker (see §5).

## 3. Coordinator questions

1. **Per-node hints in the cert?** **No.** The delivered checker is the
   *recompute* mode: the certificate is the DAG + box/centre/widths only
   (~582 B/leaf tier). `pFold`/`pCheck` recompute every node; nothing per-node
   is stored. (A hint-containment mode remains available as `pCoversJet` +
   `coversJet` but is not the delivered path.)
2. **bytes/leaf if hints are stored:** not used. For reference, a packed hint
   stack would be 93 × 28 × 7 B ≈ 18 KB (not 169 KB — Ox `vol_t` is 28
   channels, not 56).
3. **432-node packed projection:** **≈ 3.7 s/leaf** checker-only (from the
   measured 8.6 ms/node × 432). This is below the 10.8 s 3× line by 2.9× and
   ≈1.03× HOL 3.606 s/leaf; it does not need CSE to reach the 3× line, and CSE
   on top would take it to ≈2.1 s (0.58× HOL).

Other two:
- **tags 8/9/11** are covered by **delegation** (`pRuleWith`'s `_` branch:
  `packJet <$> evalStep cert (pre.map toJet) nd`, sound by
  `coversJet_packJet`), so `matan`/`arm b=1`/wide-`atan` need no packed mirror;
  cost is one exact node each.
- **tag 7** is **per-cert**: `pRuleWith (lit7 : NNode n → Option (PJet n))`;
  the default is `none`, and `PackedNeg.pos_tag7` shows the packed `π` bracket
  passes containment. The C549 bench supplies its own table
  (`c549Lit7`), matching `NliKit.nliRuleWith lit7`'s interface. **Note:** in
  recompute mode the rule must additionally compare `lit7 nd` with
  `packJet nd.lit` (currently the table is trusted); this is a one-line guard,
  listed in §5.

## 4. Negative controls (all kernel-decided, `PackedNeg.lean`)

1. `neg_round_dir` — inward rounding (`ceil` lo / `floor` hi) does **not**
   contain the exact product;
2. `neg_scale` — a bracket packed at `2^-40` but read at `2^-48` is rejected;
3. `neg_inv_zero_guard` — `pInvOK [−1,1] = false` (straddles 0);
4. `neg_sqrt_neg` — `dSqrtOK` rejects a negative domain;
5. `neg_tag7` — a wrong tag-7 literal is rejected by `coversJet`;
6. `neg_index` — a forward/cyclic child index is rejected by `pKidsOK`.

Sanity positives: `pos_round_dir`, `pos_inv_guard`, `pos_tag7`, `pos_index`.

## 5. UNRESOLVED (honest scope) — `packedCheck_sound ⇒ ValidA.h_mem`

The **arithmetic** soundness layer is complete (outward directions proved;
inflation containment proved; `covers_roundQI_p` bridges to the kit's
`2^-256` rounding). The **rule-level** chain is **not** finished in this lane:

* (a) `wfP`-preservation for `pAddJet`/`pSubJet`/`pMulJet` (needed because
  `covers_mul` requires valid intervals; `dVB`/`dPB` validity is already proved);
* (b) `coversJet (pMulJet wp A B).toJet (dMul w A.toJet B.toJet)` — composes
  `covers_pVB`/`covers_pPB`/`covers_mul`/`covers_add` + `covers_roundQI_p`
  (blueprint in `PackedJet`; ~120 lines);
* (c) weight bridge: certificate widths are non-dyadic (`113/4000`), so the
  packed rule must use `wp ≥ w` (ceil-grid). The proved lemmas are stated for
  `w = wp`; the domination version needs `dSum2`/`dErr`/`dVB`/`dPB`
  monotonicity in `w` (~50 lines) — **this is the main remaining piece**;
* (d) the NLI reduction `pFold = some preP → nliCheckWith lit7q (cert with
  hints := preP.map toJet) = true` (induction over `pFold`, ~60 lines) and
  `nliCheck_soundWith` → `S1Encl` → `ValidA.h_mem`;
* (e) `lit7` vs `nd.lit` equality guard (one line, §3).

Consequently **no `ValidA.h_mem` theorem is claimed** in this lane. The C549
blocker is independent of (a)–(e): the delegated `sqrt` guard fails on drifted
inputs (node 82). A sound path for C549 is either (i) an SF-approved
slack-tolerant `dSqrtOK`, or (ii) a packed `sqrt` with an exact-guard
pre-pass, or (iii) leaf re-emission with brackets generated from the packed
fold.

## 6. Reproduce

```
bash cmp.sh PackedArith   # then PackedOps, PackedJet, PackedRule, PackedNeg,
                          # PackedBench, PackedBenchC549, PackedAudit
```
`logs/` holds the `time -l` outputs; `probes/` the Ox baseline probes
(`S1BaseProbe1/3`) and the packed 1/16-leaf probes.
