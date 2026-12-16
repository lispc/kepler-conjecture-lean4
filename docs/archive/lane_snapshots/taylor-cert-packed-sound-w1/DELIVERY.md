# DELIVERY — lane `taylor-cert-packed-sound-w1` (packed checker rule-layer soundness)

Base HEAD: `59e22a216` (`docs/priority-queue.md` close of `taylor-cert-packed-checker-w1`).
Main repo: **zero tracked changes**, zero symlink; sources live in this snapshot.
Patch `patch.diff`: **12 files, 3,630 added lines**, `git apply --check` PASS
against `59e22a216` and against the current HEAD `46d957ac4` (docs-only since).
Oleans were written to a copy-on-write `/tmp` pool, never to the main `.lake`.

## 1. What is delivered

| module | lines | content |
|---|---|---|
| `PackedArith.lean` | 369 | unchanged from the checker lane except **scale `2^-48` → `2^-96`** (`S = 96`, `2^96·2^160 = 2^256`); all proofs generic |
| `PackedOps.lean` | 456 | unchanged |
| `PackedJet.lean` | 636 | unchanged |
| `PackedDom.lean` | 429 | **new**: `wfI`/`validQI` preservation (`add`/`neg`/`mul`/`inv`/`roundQI`), `dSum2`/`dErr`/`dInfl` `toQ` forms + **monotonicity in `w`**, packed domination `pSum2_dom`/`pPSum_dom`/`pErr_dom`/`pInfl_dom`, `covers_pVB_dom`/`covers_pPB_dom`, symbolic validity `wfP_packJet_dInv`/`_dSqrt`/`_dAtan` |
| `PackedRule.lean` | 142 | `pWfNeed` + selective validity check in `pCheckNodes` (tags `8`/`9`/`11` only) |
| `PackedCheck.lean` | 559 | **new**: `wfP` preservation, `coversJet_pAddJet`/`pSubJet`/**`pMulJet`**, `pRuleWith_sound`, `pKidsOK_s1KidsOK`, `pCheckNodes_soundWith`, **`pCheck_nliCheck`** |
| `PackedBench.lean` | 51 | 8 Ox leaves, now with the strengthened checker |
| `PackedBenchC549.lean` | 55 | **node 82 now passes** (`c549P83`, `c549PAll`) |
| `PackedNeg.lean` | 134 | 6 negative controls, re-based on `2^-96` (`neg_scale` rescaled) |
| `PackedAcceptC549.lean` | 185 | **new**: C549 `pCheck ⇒ nliCheckWith ⇒ S1Encl ⇒ ValidA` |
| `PackedAcceptOx.lean` | 520 | **new**: 8 Ox certificates `pCheck ⇒ ValidA` |
| `PackedAudit.lean` | 94 | axiom audit of every new theorem + old layer |

## 2. The five must-close items

1. **`wfP` preservation — PASS.** `wfP_pAddJet`, `wfP_pSubJet`, `wfP_pMulJet`
   (`PackedCheck`), plus `wfP_packJet_dInv` / `wfP_packJet_dSqrt` /
   `wfP_packJet_dAtan` (`PackedDom`). Note `pMulJet` is valid
   *unconditionally* (`PQI.mul` is `min4`/`max4`, always a valid interval).
2. **`coversJet_pMulJet` — PASS.**
   `coversJet_pMulJet (w) (wp) (A B) : coversJet (pMulJet wp A B).toJet (dMul w A.toJet B.toJet)`
   under `w ≤ wp`, `0 ≤ w`, `wfP A/B`. Composes `covers_mul_exact`,
   `covers_add`, `PQI.covers_mul`, `covers_pVB_dom`/`covers_pPB_dom`,
   `dVB_valid`/`dPB_valid`, and `covers_roundQI_p`.
3. **Weight bridge `wp ≥ w` — PASS (monotonicity proved; no counterexample,
   no fallback needed).** Kit side: `dSum2_toQ_mono`, `dErr_toQ_mono`,
   `dInfl_toQ_mono`. Packed side: `pSum2_dom`, `pPSum_dom`, `pErr_dom`,
   `pInfl_dom`, then `covers_pVB_dom`/`covers_pPB_dom`. The non-dyadic widths
   (`113/4000`) are handled by `wp = packQRup w` (`packQRup_le`).
4. **`pFold → nliCheckWith` + `nliCheck_soundWith` — PASS.**
   `pRuleWith_sound` (per-node domination), `pCheckNodes_soundWith` (forward
   walk), **`pCheck_nliCheck`**:
   `pCheck lit7P wp cert = true ⇒ ∃ outP, pFoldWith … = some outP ∧
   nliCheckWith lit7E ⟨cert, outP.map toJet⟩ = true`.
   `PackedAcceptC549`/`PackedAcceptOx` then call `NliKit.nliRootEnclWith` and
   `NliKit.nliValidAWith` to get `S1Encl` and `ValidA`.
5. **`lit7` guard — PASS (domination, not equality).** The reduction takes
   `hLit : lit7P nd = some Rp → ∃ Re, lit7E nd = some Re ∧ coversJet Rp.toJet Re`
   and `hwfLit : lit7P nd = some Rp → wfP Rp`. C549 instance:
   `c549Lit7_guard` + `c549Lit7_wf`; Ox: `none_lit7_guard` + `none_lit7_wf`
   (vacuous). Equality `lit7P = packJet nd.lit` would be *false* for a packed
   outward `π` bracket, so domination is the correct statement.

## 3. C549 node 82 (`sqrt`) — solved without touching statements/definitions

The `2^-48` lane failed the kit's tight `dSqrtOK` guard at node 82 because the
packed prefix was a few `2^-48` ulps wider than the exact fold. **At `2^-96`
the packed prefix is fine enough and the certificate is unchanged:**

```
c549P82  : pCheckNodes c549Lit7 c549WP c549Cert (nodes.take 82) [] = true
c549P83  : pCheckNodes … (nodes.take 83) [] = true      -- was false at 2^-48
c549PAll : pCheck c549Lit7 c549WP c549Cert = true
```

No SF/DEF-FIX, no `dSqrtOK` change, no bracket re-emission. `pCheck` is
kernel-decided (`[propext]` only).

## 4. Acceptance (#print axioms — full list in `logs/axioms.txt`)

**Zero `sorryAx`; every result is `[propext, Classical.choice, Quot.sound]`
(standard three) or kernel `[propext]`.**

* C549:
  `c549PackedValid_exists : ∃ (r : PilotC549.LeafJet) (root : Jet 6),
   ValidA r.f PilotC549.pilotBox (nliData c549Cert root)` — same leaf function
  and same box as `s1C549Valid_pilot`; `h_mem` comes from the packed checker.
  (`c549PackedValid` gives the same for any semantic root `r` of
  `Fold sStepC c549Cert.nodes []`.)
* Ox: `ox0Valid … ox7Valid`, each
  `∃ r root, ValidA r.f (nliBox oxCert_i) (nliData oxCert_i root)`.
* Negative controls (≥6): `neg_round_dir`, `neg_scale`, `neg_inv_zero_guard`,
  `neg_sqrt_neg`, `neg_tag7`, `neg_index` (all kernel-decided) plus the 4
  positive controls.
* `pRuleWith_sound`, `pCheck_nliCheck`, `coversJet_pMulJet`, `pInfl_dom`,
  `covers_pVB_dom/PB_dom`: standard three.

## 5. Measured cost (this machine, island `lean -o`, `decide +kernel`, user time)

Fixed import cost 2.40 s. Packed checker at `2^-96`:

| arm | 1 leaf | marginal / leaf |
|---|---|---|
| Ox 93-node packed (8 leaves) | 1.54 s | **1.20 s** |
| Ox 93-node S1 QI (`s1check`, measured today) | 36.6 s | 36.6 s |
| C549 93-node packed | 2.44 s | **2.44 s** |
| C549 93-node S1 QI (`s1check`, measured today) | 7.22 s | 7.22 s |

Packed speedup: **Ox ≈ 30×** (15.6× against the checker lane's older 19.08 s
number), **C549 ≈ 3.0×**. The `2^-96` scale costs ≈1.5× vs the `2^-48` Ox
measurement (0.797 → 1.20 s/leaf); that precision is what closes C549 node 82
without certificate changes. Projection (linear, not measured): 432 nodes
≈ 5.6 s/leaf, 736 nodes ≈ 9.5 s/leaf (both under the 10.8 s 3× HOL line).

## 6. Patch / landing

* `patch.diff` = 12 new files, 3,630 lines, `git apply --check` PASS.
* Main repo tracked files: zero changes (`git status --porcelain` only shows
  another lane's untracked `NliUnified*.lean`).
* Rebuild order and RC=0 for all 12 modules: `logs/compile_all.txt`.
* Snapshot: this directory (12 sources, 7 probes, 3 logs, patch, 0 symlink).

## 7. UNRESOLVED / scope notes

* Tags `8`/`9`/`11` (`matan`/wide-`atan`) still rely on `pjWfB` in the checker
  (no symbolic validity for `dMatan`/`dAtanWide`). They are not used by C549 or
  the Ox slice; soundness there is unchanged (validity is tested, not assumed).
* The C549 `ValidA` data is the checker's packed root hint
  (`nliData c549Cert root`). The `PilotC549.pilotData r` variant remains the
  landed `s1C549Valid_pilot` (S1 path); no claim is made that the packed root
  contains `r.X` channelwise.
* Ox is measured on the 93-node slice ×8 boxes only; the 432/736-node
  projections are linear extrapolations, not measurements.
