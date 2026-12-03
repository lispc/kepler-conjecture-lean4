# `wt1emit` — the 221 generated `W1DC_*.lean` modules

`lean/Kepler/Text/TaylorSecond/W1DC_*.lean` (221 files) are **generated
artifacts, not tracked source**.  They are reproduced byte-for-byte from the
generators and one data file in this directory.

Since 2026-12-03 (`wt1-litcheck-rollout-w1`) the default emission is the
**`Wt1LitCheck` B form**: the per-leaf literal proof blocks (the old form's
~1,350-line `JetMem` proofs) are replaced by checker data
(`ConstData`/`ArmData`/`NegArmData`/`MatanData2`/`DltData`) plus `decide +kernel`
checks, and the box-independent node lists / constant jets live once in the
tracked `Kepler/Text/TaylorCert/Wt1SharedDag.lean`.

| form | per-leaf content | measured |
|---|---|---|
| old (M9, `--form legacy`) | per-leaf jets + 1,357-line literal block | 3,506 lines (pilot leaf) |
| A (`--form A`) | `Wt1LitCheck` data per leaf, no shared DAG | 1,289 lines (pilot leaf) |
| **B (default)** | A's data + aliases to `Wt1SharedDag` node lists | **879–881 lines** |

Measured over all 221 leaves (2026-12-03): **194,389 lines / 20,875,011 B**
(the old form was 777,090 lines / 65,407,934 B = **0.250× / 0.319×**).

## One command

```sh
python3 -I lean/scripts/wt1emit/gen_all.py     # or: make gen-wt1
```

That is a **no-op** when the files on disk already match `manifest.sha256`
(mtimes are preserved, so no rebuild is triggered); it creates or repairs
whatever is missing or stale.  A clean checkout therefore only needs this one
command before compiling:

```sh
make gen-wt1
cd lean && lake env lean Kepler/Text/TaylorSecond/W1DCAssembly<id>.lean   # island protocol
```

`make check-wt1` (hash only, no generation, no Lean) is the guard used by CI
and by hand; `lean/scripts/check_wt1_generated.py` is the same check as a
standalone script.

The tracked shared module is regenerated (and must be byte-identical) with:

```sh
python3 -I lean/scripts/wt1emit/gen_shared_dag.py lean/Kepler/Text/TaylorCert/Wt1SharedDag.lean
```

Requirements: Python ≥ 3.11 (`sys.set_int_max_str_digits`), no Lean, no network,
no external paths — everything the generators need is in this directory.

## Tracked source vs. generated artifact

| tracked (in git) | generated (git-ignored) |
|---|---|
| `boxes221.json` — the 221 box records (base, case, path, mode, nleaves, ylo/yhi, T2) | `../../Kepler/Text/TaylorSecond/W1DC_*.lean` — 221 modules |
| `gen_m9.py`, `dcrep.py`, `node_table.py` — the legacy value-function emitter | |
| `mk_l1.py` — the legacy L1 rewriting pass (`--form legacy`) | |
| `gen_litcheck.py` — the leaf emitter (forms A and B) | |
| `gen_shared_dag.py` — the shared-DAG emitter (`Wt1SharedDag.lean`) | |
| `gen_all.py` — driver, `manifest.sha256` — expected sha256 of all 221 | |

The rest of `TaylorSecond/` is ordinary tracked source: the 13 kit modules,
`W1aFJet.lean`, the 10 `W1DCAssembly*.lean` modules and the other hand-written
files.  Only the `W1DC_*.lean` glob is generated (`W1DC15873.lean`,
`W1DCBridge.lean`, `W1DCTermPilot.lean`, `W1DCAssembly*.lean` are tracked).

`Kepler/Text/TaylorCert/Wt1LitCheck.lean` and `.../Wt1SharedDag.lean` are
**tracked** modules (the checker and its shared DAG), not generated artifacts.
The 2026-12-03 extension of `Wt1LitCheck` is additive: `NegArmData` /
`negArmCheck` / `negArmCheck_sound` (the 60 negative `lkB` endpoints in 8
leaves), `Endpoint` (`pos`/`neg`/`zero`), `MatanData2` / `matanCheck2` /
`matanCheck2_sound`.  No landed definition or statement changed.

## Trust

The generators are **untrusted**: they only propose literals and proof terms.
Every emitted `rfl`/`decide` obligation is re-checked by the Lean kernel when
the module is compiled.  Each of the 221 modules prints 7 `#print axioms`
results (all ⊆ `{propext, Classical.choice, Quot.sound}`).  No `axiom` /
`sorry` / `admit` / `native_decide` is ever emitted.  The `LitEnv` the leaf
hands to the shared node lists carries the leaf's own `JetMem` proofs, so the
shared lists cannot manufacture a fact the leaf has not proved.  Regenerating
changes nothing in the trust base: same bytes → same oleans → same root face
(`#print axioms Kepler.the_kepler_conjecture_e2e` = 585 `native_decide` + the
standard three + `sorryAx`).

## Provenance

* `manifest.sha256` — 221 `<sha256>  <repo-relative path>` lines.  Re-pinned
  2026-12-03 to the B-form generator output (deterministic: two independent
  generations are byte-identical 221/221; `gen_all.py --check` = 0 mismatch).
* generator sha256 (must match the snapshots they came from):
  * `gen_m9.py` `05e5f9bdd066261a2506dcea512be7d15a1cc787b91e8be3ee0d2cb6ca77f8f4`
  * `dcrep.py`  `48cdd7eb0ae059b4fab4f131b52aa07905380204e4eca8baccd9cdbf2a9d6fe1`
  * `node_table.py` `a4e2027c33595c56f232ccdfcffbe885df425771751a3122aba0fcf0e6bc3170`
  * `mk_l1.py`  `ba30fc7a5122406b3ce5ad1ff95f8da5ed55faabaf272fe8f56799ce3a92f43e`
  * `boxes221.json` `ea721aada74f1614bb7b814976fbbeb13040ec30a92ac005617947a4f9d6a8e5`
  * `gen_litcheck.py` `c007f8df6f3a9c43e7be9dabc20e97faf8177db51aa7bcba19f444c0783ce6a2`
  * `gen_shared_dag.py` `378a2aadb898d61a5d525ca6a6bf9eac501060348a9a2d729ecb3e2d4aecb274`
  * `gen_all.py` `d7f1e907198c4eb5173a4d37d4fdfa26c112777d8995dc8ea7ef5039d696d9da`
* the only edit to the legacy snapshots is `gen_m9.py`'s `BOXES_DEFAULT`, which
  now points at `os.path.join(HERE, 'boxes221.json')` instead of a
  `~/c17_backup/...` path.  Nothing else differs; the legacy emitted bytes are
  identical (verified 221/221 against `7855a963`).

## Driver options

```
--out-dir DIR        target directory (default lean/Kepler/Text/TaylorSecond)
--form B|A|legacy    leaf form (default B; A = per-leaf LitCheck, legacy = gen_m9+mk_l1)
--only <stem>        one box id, repeatable
--check              emit into a temp dir, compare, write nothing
--verify-manifest    hash the files on disk against manifest.sha256 (no generation)
--if-missing         accepted for readability; skipping up-to-date files is the default
--force              rewrite even when the hash already matches
```

`gen_all.py` refuses to install a file whose sha256 differs from
`manifest.sha256` (`DRIFT <box>`), so generator drift can never silently reach
the tree: fix the generator (and re-record the manifest only through a reviewed
commit), never the expectation.

## Determinism / regression check

```sh
python3 -I lean/scripts/wt1emit/gen_all.py --force --out-dir /tmp/a
python3 -I lean/scripts/wt1emit/gen_all.py --force --out-dir /tmp/b
diff -r /tmp/a /tmp/b            # empty
```

Runtime: ~1 s for all 221 boxes (single process, pure Python).  Recompiling all
221 modules is **not** part of this check (≈44 s and ≈9 GB RSS per leaf,
~2.7 h serial); compiled oleans stay valid as long as the bytes match.
