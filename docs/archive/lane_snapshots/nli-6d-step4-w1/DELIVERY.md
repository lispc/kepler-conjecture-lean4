# DELIVERY — `nli-6d-step4-w1` (6D lift, Step 4)

Lane: `matanSJetN` + 6D certificate emission (minimal) + `checkCell6` + the
first real 6D leaf-class cost measurement.  Lean **4.36.0**, Mathlib
`fc4f59e577fe`, same island/guard discipline as `nli-6d-lift-w1`.
Date: 2026-11-29.  Main repo tracked files: **zero changes**.

**Verdict.** Steps **4a** (`matanSJetN`), **4b** (`checkCell6`) and **4c**
(certificate emission) are **complete and gated** (standard three, zero
`sorryAx`).  Step **4d** delivered the number, with a structural caveat: the
**264-node one-shot `decide` is blocked by the default `maxRecDepth`**; the
largest fully-forced 6D certificate that decides is **229 nodes**, measured at
**15.81 s / 134.0 G instr / 8.27 GB** (module), i.e. **12.6 s / 95.9 G** above
the import floor.  The `COSTMODEL.tsv` **73 s/leaf EST is not supported** —
the measurement is 4.5–5.8× lower (§4, GATE §4).

---

## 1. What is delivered

| file | lines | role | axioms |
|---|---:|---|---|
| `lean/Nli6d/MatanS.lean` | 178 | Step 4a: `dMatanOK_factsN`, `matanSJetN` (the `Fin n` port of `Wt0MatanSound.matanSJet`, order-9/11 brackets), `sStepMN`, `stepMatan_soundN`, `matanSJet6`/`sStepM6` | standard three |
| `lean/Nli6d/Cell6.lean` | 102 | Step 4b: `checkBox6`, `checkBox6_sound`, `checkCell6_sound_exists`, `checkCell6_sound` (reuses the landed `CellSound` unchanged) | standard three |
| `lean/Nli6d/Cert6Defs.lean` | 826 | Step 4c: the emitted certificates (`anchorCert` 229, `ctrlCert`, `termCert`, `trivCert`, `big264Cert`), `pre6`/`pre7` | — (defs) |
| `lean/Nli6d/MeasureBase.lean` | 20 | measurement import floor | — |
| `lean/Nli6d/MeasureTriv.lean` | 13 | 1-node floor decision | `[propext]` |
| `lean/Nli6d/MeasureTerm.lean` | 13 | terminal-only decision | `[propext]` |
| `lean/Nli6d/MeasureCtrl.lean` | 14 | 229-node literal control decision | `[propext]` |
| `lean/Nli6d/MeasureAnchor.lean` | 15 | **the 229-node anchor decision** | `[propext]` |
| `lean/Nli6d/Measure264Blocked.lean` | 15 | the 264-node wall reproduction (fails by design, archived) | — |
| `lean/Nli6d/Cert6Leaf.lean` | 144 | Step 4d: `box6`/`c6`/`wq6`/`ctx6`, `sStep6`, `hstep6`, `leafAux` | standard three |
| `lean/Nli6d/Audit6S4.lean` | 24 | single-entry axiom audit | — |
| `gen/cert6.py` | ~840 | exact `QR`/`QI` simulator + certificate emitter + validator | — |

Also `logs/` (every compile's `.out`/`.time`, including the blocked 264 run
and the 3D reference), `build.sh`, `buildall.sh`, `env.sh`, `GATE.md`,
`SHA256SUMS`.

**FQNs (standard three, `logs/audit6s4.out`):**

* `Kepler.Text.TaylorSecond.NLI6.matanSJetN` / `.matanSJet6`
* `…NLI6.stepMatan_soundN` / `.dMatanOK_factsN` / `.sStepMN`
* `…NLI6.checkBox6_sound` / `.checkCell6_sound_exists` / `.checkCell6_sound`
* `…NLI6.hstep6` / `.leafAux`
* decisions `[propext]`: `…NLI6.anchorCheck`, `.ctrlCheck`, `.termCheck`,
  `.trivCheck`.

## 2. `matanSJetN` (Step 4a) — as the workorder specified

The port replaces only the dimension-bound pieces: `cert.wq 0/1/2` → `cert.wq`,
`dVB w0 w1 w2` → `dVB w`, `VBq_eq … hW0 hW1 hW2` → `VBq_eqN … hW`, and closes
with `stepMatanBoxN … rfl rfl rfl rfl rfl`.  Everything else
(`lk_matan_direct9`, `DDp_mem`, `matanBoxOf`, `dP9`/`dGM`/`dGMD`/`dGMDD`/`dDP`,
`toQI_dP9`, `hCompN`, `gridJetN`) is dimension-free and imported from the
landed 3D kit (`W1aFJet`, `Wt0MatanData`) unchanged.  `sStepMN` is the tag-`8`
semantic mirror; `stepMatan_soundN` is the node-level agreement.
0 errors, 178 lines (the ~70-line estimate was for `matanSJet` alone; the four
supporting declarations add the rest).

## 3. `checkCell6` (Step 4b) — as the workorder specified

`checkBox6 pre certOf b := checkNLI6 pre (certOf b)`; `checkBox6_sound` is the
unmodified `checkNLI6_sound`; `checkCell6_sound_exists` composes it with the
landed, dimension-free `CellSound.checkCell_sound_exists`; `checkCell6_sound`
adds the pointwise alignment `hf` for a common function.  No 3D module touched;
`CellSound` unchanged.

## 4. The 6D certificate and the measurement (Step 4c/4d)

**Emission.** `gen/cert6.py` simulates `Nli6d/Jet6.lean` exactly and **is
validated against Lean twice**: (i) it reproduces the landed `Probe.lean`'s
`toyCheck = true` / `badCheck = false`; (ii) six `decide +kernel` facts on a
concrete `Jet 6` confirm the full `dMatan` chain's integer output
(`v.lo.n/v.hi.n/g 2/e 3 1` and `dSlackOk`), all equal to the simulator.

**The measured anchor** (`anchorCert`, 229 nodes, op mix cst 10 / coord 6 /
mul 70 / add 73 / sub 41 / inv 13 / sqrt 10 / **matan 6**, box `[1/4,1/2]^6`):
every node's output is folded into a balanced-sum root, so the terminal forces
the whole DAG (the kernel is lazy; an unused node costs only its
side-condition test).  Simulated root value `[24.390, …]`, inflation `0.313`.

| measurement | wall | instr | RSS |
|---|---:|---:|---:|
| import floor (`MeasureBase`) | 3.19 s | 38.1 G | 5.46 GB |
| **229-node anchor** (`MeasureAnchor`) | **15.81 s** | **134.0 G** | **8.27 GB** |
| 229-node literal control (`MeasureCtrl`) | 15.49 s | 129.6 G | 8.17 GB |
| terminal-only (`MeasureTerm` − `MeasureTriv`) | ~0 | 0.08 G | — |
| 264-node 3D wt0 reference (re-run) | 22.82 s | 265.3 G | 7.05 GB |

**Decomposition** (decide = module − 38.1 G import floor):

| component | cost | note |
|---|---:|---|
| 229 node-steps + terminal | **95.9 G / 12.6 s** | 0.42 G/node average |
| `dMul` marginal | **1.29 G** | `F209`→`F229`, +20 chain muls, all else equal |
| `matan` 6/leaf | **4.4–4.7 G** | `anchor − ctrl` = 4.4 G; `TinyM6 − TinyM0` = 4.7 G |
| terminal `dSlackOk` | **0.08 G** | `term − triv` |

**73 s/leaf verdict — NOT supported.**  The measured 229-node anchor is
15.81 s wall; extrapolating the 264-node like-for-like cert (add the 35 chain
muls the 264 cert has) gives ≈ 141 G ≈ 12.5 s decide ≈ **16 s wall**.  The
EST is 4.5–5.8× high.  The model's ×2.55 channel factor is not reproduced: at
equal node count the synthetic 6D cert is *cheaper* than the 3D wt0 leaf, and
the 3D `230 G` figure is itself dominated by the six `matan` nodes **plus the
input sub-DAGs that the 3D "floor" kills** (the 17.6 G/matan marginal is not a
matan-only cost; the literal floor removes whole subtrees that only the matan
nodes consumed).  Caveat mandated by §7.2: this is a **synthetic** cert
(shared `matan` input, no `dih`/`atan2`, no real debt formula) — it refutes
the EST for *this cert class*, not the cost of a real debt leaf.

## 5. The wall (the one thing Step 4 could not deliver)

The **264-node one-shot `decide`** — the exact object the workorder asked for —
is **blocked by the default `maxRecDepth`** in Lean 4.36:
`(kernel) deep recursion detected`, aborting at 7–8 s.  Reproduced with four
different DAG shapes (linear/balanced sum, linear/balanced product): 229
decides, 249 and 264 fail.  The 3D wt0 264-node decide passes, so the 6D
per-node depth crosses the limit.  **No option was raised.**

The end-to-end **soundness application** hits the same wall: the ascribed
statement elaborates, but applying `checkNLI6_sound` at the concrete 229-node
`sStep6` makes the elaborator unfold the 229-step `Fold` (the inherited
M7/M8 wall, now at 229 nodes).  Delivered instead (per the workorder's
instruction): `hstep6` (concrete node agreement, standard three) and
`leafAux` (`checkNLI6_sound` closed with `sStep` abstract, standard three);
the instantiation is documented in `Cert6Leaf.lean` but not elaborated.

**What Step 4 still needs** (for Step 5):

1. **A chunked fold**: decide `Fold sStep nodes []` in segments with literal
   accumulator hand-offs (each segment ≤ ~200 nodes decides), then a
   `Fold.append` bridge to compose them and feed `checkNLI_sound`.  This
   removes both walls (decide and soundness application) without touching
   `Nli6d/Sound.lean`'s semantics.
2. **The 6D emitter lane** to produce a *real* debt certificate (`RQWUDDU`,
   104 nodes / 1 matan is the natural first target; 41 muls, 3 inv, 3 sqrt,
   22 add, 19 sub at `Fin 6`) — the synthetic cert here proves the pipeline and
   gives the cost anchor, not the math.
3. Optional: `coord_cmp` terminal (~10 lines) and `branch_pos` emission
   (`add(cst c, expr)`), per `INTERFACE.md` §4.

## 6. Deviations from the WORKORDER (all disclosed)

* **D1 — the 264-node cert exists but cannot be decided in one shot** (§5).  The
  anchor is 229 nodes; the 264 cert is emitted (`big264Cert`) and its blocked
  decision archived.
* **D2 — the `matan` cost is measured two ways** (literal control difference
  and a no-matan baseline), because the literal control is not cheaper (the
  six 39-channel literal `Jet 6`s cost about what the six `dMatan`s cost).
  Both agree at 4.4–4.7 G for 6 nodes.
* **D3 — the leaf's final `.f` instantiation is delivered sStep-generic**
  (`leafAux`) plus the concrete `hstep6`, due to the M7/M8 elaboration wall
  (§5).  No `set_option` raised.
* **D4 — the certificate is synthetic**: dense 28-channel data (all six
  coordinates coupled; sparse first drafts under-measured by ~10× because GMP
  short-circuits zero operands), no real-debt formula, `matan` inputs shared.
  It is a cost anchor, not a debt closure.
* **D5 — the 3D reference was re-run** through this lane's pool to give a
  same-machine comparison (22.82 s / 265.3 G, matching the published
  22.18 s / 251 G); no 3D module was compiled into the lane pool except this
  read-only reproduction (oleans in the lane pool only).

## 7. Trust and discipline

* Axioms: GATE §1 / `logs/audit6s4.out`; every new theorem standard three, the
  decisions `[propext]`; zero `sorryAx` in every final log.
* No `axiom`/`sorry`/`admit`/`native_decide`; the only `set_option` is
  `autoImplicit false`; **no `maxRecDepth`/`maxHeartbeats` raised anywhere**.
* ≤1 Lean of this lane at a time; `guard_wait` before every compile; no
  `exec`, no `lake build`, no `auto_gate.sh`, no instrument.
* Main repo tracked files: **zero changes**.
* The `gen/cert6.py` simulator is validated against Lean (two independent
  checks, §4); the emitted certs' side conditions are re-verified by the
  kernel decisions.

## 8. Pool and artifacts

* Base pool `/tmp/nli436-base/pool` was **read only** (0 symlinks, untouched).
* New oleans were published into the existing lane pool `/tmp/nli6d/pool/Nli6d/`
  (0 symlinks): `MatanS`, `Cell6`, `Cert6Defs`, `Cert6Leaf`, `Audit6S4`,
  `MeasureBase`, `MeasureTriv`, `MeasureTerm`, `MeasureCtrl`, `MeasureAnchor`,
  plus the auxiliary measurement certs (`MeasureF209`, `MeasureF229`,
  `MeasureTinyM0`, `MeasureTinyM6`, `MeasureFCtrl229`) and the depth probes.
  `Measure264Blocked` has **no** olean (it fails by design).
* `artifacts/olean-manifest.txt` lists the sha256 of every new olean.
* The snapshot's `lean/` is byte-identical to the `/tmp/nli6d/src/Nli6d/`
  sources that were compiled (16/16 `diff -q` clean).
* `buildall.sh` rebuilds the 10 green modules sequentially; the blocked module
  is excluded.
