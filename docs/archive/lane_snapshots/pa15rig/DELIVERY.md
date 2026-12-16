# PA15 cell-rigidity lane — DELIVERY

Workspace: `/tmp/p4p6` (APFS clone of main @ `20748bee`), warm `.lake`.
Lane file: `lean/Kepler/Text/PackingAuto15.lean` (only tracked file touched).
No git operations, no auto_gate, no commit/push.

## Per-target result

| Target | Status | Proof | Build | Axioms |
|---|---|---|---|---|
| `MCELL_ID_OMEGA_LIST_N` (PA15:1138) | **CLOSED** | helpers 1139–1624 (486 lines) + 2-line body | `lake build` EXIT=0, 8700 jobs | `propext, Classical.choice, Quot.sound` (both `#print axioms` and value-level `#valax3`) |
| `MCELL_ID_MXI_2` (PA15:3062) | **CLOSED** | helpers 3549–3979 (431 lines) + 2-line body | same build (EXIT=0, 8700 jobs) | same three (both checks) |
| `DIHX_SYM` (PA15:3069) | **BLOCKED** | 0 lines | n/a | n/a |

`MCELL_ID_MXI` (:1145) was **not** used anywhere. `MCELL_ID_OMEGA_LIST_N`
and `MCELL_ID_MXI_2` are consumed only by each other / PA21, and their full
transitive theorem-call closure is clean at value level (40,850 resp. 40,898
theorems visited, no `sorryAx`).

## What was done (proof architecture)

### `MCELL_ID_OMEGA_LIST_N`
1. `AJRIPQN` (PA17, clean) gives `i = j` and `mcell i V ul = mcell i V vl`
   from `¬nullSet` (via `mcell i V ul ∩ mcell j V vl`).
2. `p15_rogers_common`: `QZKSYKG2` (PA14, clean; its stale docstring says
   "sorry" but the built olean is fully proved) covers the non-null cell by
   finitely many Rogers simplices of tail-fixed permutations
   (`p15_finite_tailfix_perms`, a copy of PA14's private `p14_natPerm` kit).
   A finite-union pigeonhole (`p15_pick_pos` / `p15_sUnion_null`, copies of
   PA17 private kit) produces `p`, `q` and positive-measure pieces;
   `DUUNHOR` (PA6, clean) forces the two Rogers simplices equal, and
   `p15_volPosLtAffDim3` gives `affDim = 3`.
3. `QZKSYKG1` gives `barV` persistence; `NJIUTIU` (PA9, clean) gives the
   omega chain between the permuted lists.
4. Transfer back to the original lists replaces HOL's `YNHYJIT` (sorried in
   Lean) by clean PA12/PA14 kit:
   - `i = 2`: `LEFT_ACTION_LIST_1_PROPERTIES_ALT` (ω1,ω2,ω3);
   - `i = 3`: `ynhyjit_i3_p14` (ω2,ω3);
   - `i = 4`: `XNHPWAB1` + `SET_OF_LIST_LEFT_ACTION_LIST` (circumcenter).
   Branch conditions `hl (truncateSimplex (i-1) ul) < √2` / `√2 ≤ hl ul` are
   forced by `¬nullSet (mcell i V ul)` via `MCELL_EXPLICIT`.

This avoids `YNHYJIT`, `LEPJBDJ`, `HDTFNFZ`, `MCELL_ID_MXI` entirely.

### `MCELL_ID_MXI_2`
1. Uses the just-proved `MCELL_ID_OMEGA_LIST_N` for `i = j` and the omega
   chain (`k ≥ i-1`).
2. `p15_trunc_set_eq`: the HOL `LEPJBDJ` input (truncation point-set
   equality) is re-derived **cleanly** via the same Rogers machinery +
   `TEZFFSK` (PA9, clean) + point-set invariance under the left action
   (`p15_trunc1/2/3_leftAction`).
3. `mxi` comparison:
   - both branches roomy (`√2 ≤ hl (truncateSimplex 2 ·)`): both equal
     `omegaListN · 2` (shared by the omega chain);
   - mixed small/large branch: impossible by `WAUFCHE1` + `HL_PROPERTIES` +
     `XNHPWAB1` (`p15_mxi_mixed_contra`); no `LEPJBDJ` needed;
   - both small: the two epsilon predicates are shown pointwise equal using
     the shared hull `{ω2,ω3}` and the `√2`-Voronoi equidistance on
     `truncateSimplex 2 vl` (`p15_mxi_eq_of_lt`), then `congrArg epsilon`.

## New sources introduced

Two import lines were added to PA15 (acyclic; neither file imports PA15):

```
import Kepler.Text.PackingAuto14
import Kepler.Text.PackingAuto17
```

Declarations consumed from them (all clean at `#print axioms` and value
level): `AJRIPQN` (PA17), `QZKSYKG1`, `QZKSYKG2`,
`LEFT_ACTION_LIST_1_PROPERTIES_ALT`, `ynhyjit_i3_p14`,
`LEFT_ACTION_LIST_PROPERTIES` (PA14/PA12). PA9 `NJIUTIU`/`TEZFFSK`, PA6
`DUUNHOR`, PA5/PA12 `XNHPWAB1`/`HL_PROPERTIES`/`WAUFCHE1`/`MEASURABLE_ROGERS`
were already in the import closure. No new axiom, no new `sorry`, no
`native_decide`.

## Diff / source accounting

- `git diff --stat`: **921 insertions, 2 deletions** in one tracked file.
- The only deleted lines are the two target `… := sorry` tails
  (`MCELL_ID_OMEGA_LIST_N`, `MCELL_ID_MXI_2`); both statements are repeated
  byte-for-byte on the new `… := by` lines.
- File `sorry` count: **17 → 15** (remaining sorries untouched).
- Added-line forbidden-word scan (`sorry|admit|native_decide`): none.

## `DIHX_SYM` blocker (not closed)

`DIHX_SYM` needs, beyond the two closed targets:

1. **Existence of `cellParamsD` witnesses for both orientations** of the edge
   `{u,v}`. From `{u,v} ∈ edgeX` one gets `u,v ∈ VX V X`; converting that to
   `u,v ∈ setOfList (truncateSimplex (k-1) ul)` for a `barV` witness of
   `X = mcell k V ul` is the `HDTFNFZ`/`LEPJBDJ` content. `HDTFNFZ`
   (PA10:519) has `sorryAx`; `LEPJBDJ` (PA11:472) is dirty through the two
   GIANT private cases `k2Case` (LEPJBDJ.hl:126-656, ~530 HOL lines) and
   `k3Subset` (LEPJBDJ.hl:740-906, ~166 HOL lines). Our clean
   `p15_trunc_set_eq` only compares two *already-existing* witnesses with
   the same cell and does not produce a witness from `edgeX`.
2. A permutation lemma moving the two edge endpoints to the front of the
   witness list: `LEFT_ACTION_LIST_2_EXISTS`/`LEFT_ACTION_LIST_3_EXISTS`
   (PA15:3034/3040) are still `sorry`.
3. For `k = 4`, a `trunc3` variant of `p15_trunc_set_eq` (the current clean
   lemma covers `i ∈ {2,3}`; extending to 4 is mechanical with
   `SET_OF_LIST_LEFT_ACTION_LIST` but was not needed by the closed targets).

Recommendation for a follow-up lane: first port `LEFT_ACTION_LIST_2/3_EXISTS`
(pure finite combinatorics, no geometry), then either port `k2Subset`-style
clean truncation-rigidity or prove the witness-existence from `VX` directly;
the rest of `DIHX_SYM` then reduces to `DIHV_SYM` (PA12:598) +
`MCELL_ID_MXI_2`/`MCELL_ID_OMEGA_LIST_N` + point-set equality from (3).

## Reproduction

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd /tmp/p4p6/lean
nice -n 19 lake build Kepler.Text.PackingAuto15    # EXIT=0, 8700 jobs
nice -n 19 lake env lean <snapshot>/probe_mxi.lean  # axioms + valax3
```

Probe output (verbatim, in `axioms_output.txt`):

```
'Kepler.Text.MCELL_ID_MXI_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MCELL_ID_MXI_2' theorem-call axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MCELL_ID_MXI_2' theorems visited: 40898
'Kepler.Text.MCELL_ID_OMEGA_LIST_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MCELL_ID_OMEGA_LIST_N' theorem-call axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MCELL_ID_OMEGA_LIST_N' theorems visited: 40850
```

Note on process: the coordinator issued a memory-pressure hold mid-lane; the
lane ran no build while the hold was in force, then a single non-parallel
`nice -n 19 lake build` at >55% free memory.
