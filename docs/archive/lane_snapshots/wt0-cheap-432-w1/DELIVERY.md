# DELIVERY — `wt0-cheap-432-w1`

Lane `/tmp/wt0-cheap-432-w1`; main repo **read-only** (tracked files
untouched, nothing committed).  Lean **4.32.2**; 4.32 island built from a
read-only copy of the upstream `Kepler/` olean tree (`MIGRATION.md` §1).
Serial, ≤1 Lean, `guard_wait`, no `exec`, no `lake build`, no `auto_gate.sh`,
no instruments.  Snapshot: `~/c17_backup/lane_snapshots/wt0-cheap-432-w1/`.
`SORRIED −0`; no new `axiom` / `sorry` / `admit` / `native_decide` /
`set_option maxRecDepth|maxHeartbeats`.  Nothing done for 80 pass / 79 glue /
bank wiring / 6D / wt1; the 4.36 tree was not touched.

## 1. Verdict

| asked | result |
|---|---|
| 4.32 port of the P3 representation (`Wt0MatanData`, `Wt0MatanSound`, tag-8 `GenericSound`) with `checkNLI2`/`checkNLI2_sound`/`sRoot`/`NLICert2`/`NNode2`/`JetD` types and statements unchanged | **DONE.** `Wt0MatanData` and `GenericSound` compile **byte-for-byte unchanged** from the 4.36 source; `Wt0MatanSound` differs only in `Real.arctan_le_self` → `Kepler.NliBanks11.nb11_arctan_le_self` (+ its import) and a docstring note. `GenericSound`/`Wt0Instance` are byte-identical to the `wt0-dmatan-w1` 4.32 files. |
| full unconditional leaf: `Wt0Instance` (cert + `hstep0` + `wt0_generic_pass`), `Leaf`, `LeafF263`, `Wt0AlignP`, `sRoot_f263` | **DONE.** `Wt0Instance` is the unchanged 4.32 file (853 lines) and compiles against the P3 data/sound at the default limits — the 4.36 `wt0_generic_pass` `maxRecDepth` blocker does **not** occur in 4.32. `Leaf.lean` = baseline file with `#print axioms dP9` → `dP3`; `LeafF263.lean` byte-identical; `Wt0AlignP.lean` regenerated with `gen/gen_align2.py` (byte-identical to the baseline except the header lane name). |
| `wt0_leaf_e2e : ∀ x ∈ w0Box, 0 < (sRoot wt0Cert ctx0 sStep0).f x` unconditional, conclusion verbatim | **DONE** (`GATE.md` §2), `wt0_leaf_f263 : ∀ x ∈ w0Box, 0 < f263 x`, `sRoot_f263 : (sRoot …).f = f263`. |
| acceptance `#print axioms`: leaf/`sRoot_f263`/`hfP`/`wt0_generic_pass`/`stepMatan_sound`/`stepMatanBox` standard three; `dMatan` `[propext, Quot.sound]`; `dP3` no axioms; zero `sorryAx` | **DONE** (`GATE.md` §1, verbatim).  `nb11_arctan_le_self`, `matanD_neg`, `matanDD_zero` also standard three. |
| cost: full-leaf wall/instr/RSS ≥2 runs, D5, raw alongside | **DONE** — 4 leaf runs: raw **22.21 / 22.65 / 23.73 / 24.92 s**, instr **279.0–279.3 G**, RSS 7.33–7.35 GB; **D5 = 10.10× / 10.34× / 10.93× / 11.57×**, mean **10.74×**, against the accepted ≈11.8× and the 13.47× baseline. |
| correctness side-evidence: exact slack 3.815766639793401367e−3, `hcheck0` kernel decide, `dMatan` bit-exact at 2 nodes | **DONE** (`GATE.md` §5). |

## 2. The adopted representation (unchanged from 4.36 P3)

```
dP3 t      = [1 − t/3 + t²/5 − t³/7, 1 − t/3 + t²/5]        (lk_matan_direct, width t³/7)
dB13       = [-1/3, 0]      dB1 = [0, 1]      dB2 = [0, 2/5]
dMatan A   = v    = roundQI (gM (dP3 A.v.lo) (dP3 A.v.hi))
             g_i  = roundQI (dB13 * A.g_i)
             e_ij = roundQI ((dB2 * PA_j) * PA_i + dB13 * A.e_ij),   PA = dPB A
```

The six `matan` nodes (68/122/172/206/229/253) are the real checker tag `8`;
there is no literal, no oracle, no hypothesis left in the leaf.

## 3. Cost (4.32 island, `GATE.md` §3–§4)

| quantity | `wt0-dmatan-w1` (P9) | this lane (P3) | Δ |
|---|---|---|---|
| `Wt0Instance` full leaf (mean of 4) | 28.41 s / 320.35 G | **23.38 s / 279.17 G** | −5.03 s / **−41.19 G (−12.9 %)** |
| decide over the 264-node fold | 288.04 G | **247.09 G** | −40.95 G |
| cert + `hstep0` + wrapper overhead | 32.31 G | 32.23 G | ±0 |
| full-leaf net (wall −3.58) | 24.83 s | **19.80 s** | −5.03 s |
| **D5** (net / 1.84385) | **13.47×** | **10.74×** (range 10.10–11.57) | −2.73× |

The whole gain is in the data step; the alignment/certificate side is
untouched.  `Wt0MatanData` is slightly cheaper (46.6 vs 47.6 G),
`Wt0MatanSound` slightly more expensive (50.2 vs 47.7 G, global range proofs
+ one bank import), everything else within noise.

**Acceptance:** the user accepted ≈11.8× (full-leaf unit).  Measured
**10.74× mean / 11.57× worst run**, i.e. at or better than the accepted
figure.  The 4.36 projection assumed a 34.6 G decide saving; the 4.32
baseline is larger (288.04 G) and the measured saving is 40.95 G, hence the
lower D5.  It is **not** a new parity claim: the 5.07× oracle floor
(9.35 s net) still governs, and this lane is 19.80 s net.

## 4. Honest deltas / remarks

* `Wt0MatanSound` imports `Kepler.Nli.Banks.Cell3.NliBanks11` only for
  `nb11_arctan_le_self` (standard three).  This is a Text→Nli-bank reuse of a
  landed proof asset, not a new trust item.
* `dMatanBoxes` remains defined and unused (same as the 4.36 file); it is not
  used by `evalStep2`.
* The docstring/source of `Wt0MatanSound` names the 4.32 substitution; the
  rest of the file is the 4.36 text.  No statement in `stepMatanBox` changed
  relative to the 4.36 P3 file (only the representation terms, as documented
  there).
* Three of the four leaf walls sit between 22.2 and 24.9 s with identical
  instruction counts (279.0–279.3 G); the D5 spread is machine wall noise,
  not implementation variance.
* `x ∈ w0Box` remains the box hypothesis of the leaf (as in the baseline);
  the theorem has no other binder and no oracle premise.

## 5. Files

| file | status |
|---|---|
| `lean/Wt0MatanData.lean` | P3 data step (`dP3`, `dB1`, `dB13`, `dB2`, `dMatan`, `dMatanBoxes`, `dMatanOK`), byte-identical to the 4.36 file |
| `lean/GenericSound.lean` | tag-8 checker, byte-identical to the 4.36 / `wt0-dmatan-w1` file |
| `lean/Wt0MatanSound.lean` | P3 soundness; one lemma substitution (`nb11_arctan_le_self`) + import + 4.32 note |
| `lean/Wt0Instance.lean` | 264-node cert, `ctx0`, `sStep0`, `hstep0`, `hcheck0`, `wt0_generic_pass`; unchanged 4.32 file |
| `lean/Leaf.lean` | `wt0_leaf_e2e`, `wt0_leaf_e2e'`; `#print axioms dP3` |
| `lean/LeafF263.lean` | `wt0_leaf_f263`, `wt0_leaf_f263'`; unchanged |
| `lean/AlignKit.lean`, `lean/AlignKit2.lean` | unchanged alignment kit |
| `lean/Wt0AlignP.lean` | regenerated tag-8 positional alignment (`gen/gen_align2.py`) |
| `gen/gen_align2.py`, `gen/nodes.json`, `gen/hfP_block.lean` | alignment generator + DAG data |
| `gen/repro_final.py`, `gen/model.py`, `gen/sens.py`, `gen/bits.py` | exact-rational P3 model; reproduces the root slack |
| `gen/probe_dmatan_check.lean` | `dMatan` bit-exactness at nodes 68/253 |
| `gen/ProbeDecideP3.lean`, `gen/Axioms.lean` | independent decide probe + axiom audit |
| `gen/build.sh`, `gen/run.sh`, `gen/env.sh` | 4.32 island build recipe / guard |
| `gen/probes/` | 4.32 lemma-name probes (exploration) |
| `logs/` | every compile (`<tag>.out` + `/usr/bin/time -l` `<tag>.time`), `repro_final.txt`; failed probes in `logs/explore/` |
| `GATE.md`, `MIGRATION.md`, `SHA256SUMS` | measurements/axioms / 4.36→4.32 port / file hashes |

## 6. Reproduction

```bash
cd /tmp/wt0-cheap-432-w1
./build.sh Wt0MatanData md1 && ./build.sh GenericSound gs1 &&
./build.sh Wt0MatanSound ms2 && ./build.sh AlignKit ak1 &&
./build.sh AlignKit2 ak2 && ./build.sh Wt0Instance wi1 &&
./build.sh Leaf lf1 && ./build.sh Wt0AlignP ap1 &&
./build.sh LeafF263 lf263
python3 -I gen/repro_final.py src/Wt0Instance.lean
./run.sh probe_dmatan_check.lean pdm1
./run.sh Axioms.lean ax1
```
