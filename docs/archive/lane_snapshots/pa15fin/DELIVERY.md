# PA15 DIHX_SYM finisher lane — DELIVERY

Workspace: `/tmp/p4p8` (APFS clone of main @ `9fd7af4e`, warm `.lake`).
Lane file: `lean/Kepler/Text/PackingAuto15.lean` (only tracked file touched).
No git operations, no `auto_gate`, no commit/push.

## Per-target result

| Target | Status | Build | `#print axioms` | `#valax3` |
|---|---|---|---|---|
| `LEFT_ACTION_LIST_2_EXISTS` (PA15:3820) | **CLOSED** | EXIT=0 | `propext, Classical.choice, Quot.sound` | `propext, Quot.sound` |
| `LEFT_ACTION_LIST_3_EXISTS` (PA15:3854) | **CLOSED** | EXIT=0 | `propext, Classical.choice, Quot.sound` | `propext, Quot.sound` |
| `DIHX_SYM` (PA15:4776) | **CLOSED** | EXIT=0 | `propext, Classical.choice, Quot.sound` | `propext, Classical.choice, Quot.sound` (41,006 theorems visited) |

`DIHX_SYM` is genuinely closed at value level: its proof body consumes only
clean declarations (`AJRIPQN`, `QZKSYKG1`, `RVFXZBU_p14`, `TEZFFSK`,
`NJIUTIU`, `MCELL_ID_OMEGA_LIST_N`, `MCELL_ID_MXI_2`, `DIHV_SYM`,
`DIHV_SYM_2`, `p15_rogers_common`, `p15_trunc_set_eq`, plus the new private
helpers). Neither `HDTFNFZ` nor `LEPJBDJ` is called.

## Proof architecture

### Action lists
- New private kit: `p15_natPerm_symm_apply_lt`, `p15_card4_distinct`,
  `p15_ncard_three_of_four`, `p15_distinct_of_ncard3`, `p15_permutes_swap`,
  `p15_permutes_mul`, `p15_leftActionList_length/getD/getD_zero`,
  `p15_symm_fix`, `p15_leftActionList_append`, `p15_nodup_three/four`, and the
  generic `p15_leftActionList_of_nodup`: any list `vl` with the same point set
  as a Nodup `ul` (same length) is realized as `leftActionList p ul` for an
  index permutation `p` fixing `≥ ul.length`, built from the index map
  `ul-index ↦ vl-index` via `p15_natPerm`.
- `LEFT_ACTION_LIST_2_EXISTS`: apply the generic lemma to the 3-element lists
  `[u0,u1,u2]`/`[x,y,z]`; `permutes p (Iic 2)` follows from
  `p15_natPerm_permutes`; the fourth entry `d` is appended by
  `p15_leftActionList_append` (p fixes index 3).
- `LEFT_ACTION_LIST_3_EXISTS`: generic lemma at length 4; `permutes p (Iic 3)`.

### `DIHX_SYM`
1. `nullSet X` branch is definitional (`0 = 0`).
2. From `{u,v} ∈ edgeX` get `u,v ∈ VX V X`, `u ≠ v`.
3. `p15_cellParams_exists_of_mcellSet`: `cellParams` spec with index ≤ 4
   (`mcellSet` allows arbitrary `i`; replace by `min i 4`).
4. `p15_cellParamsD_exists_of_VX`: witness existence for `cellParamsD V X [u,v]`
   (and `[v,u]`): extract indices `iu,iv` from the `VX` truncation, build the
   index permutation with `p15_perm_two`, lift `barV` by `QZKSYKG1` and the
   cell equality by `RVFXZBU_p14`, and obtain the `[u,v]` prefix with
   `p15_leftActionList_initialSublist`.
5. `p15_paramsD_eq_params` (via `AJRIPQN`): the `cellParamsD` indices in both
   orientations equal `(cellParams V X).1`.
6. Case split `k ≤ 1` / `k = 2` / `k = 3` / `k = 4`:
   - `k ≤ 1`: both `dihX` are `0` (`p15_dihX_zero_of_ne`);
   - `k = 2`: `MCELL_ID_MXI_2` (mxi) + `MCELL_ID_OMEGA_LIST_N` (ω3) +
     `DIHV_SYM`;
   - `k = 3`: `MCELL_ID_MXI_2` + `p15_trunc_set_eq` (clean, existing) to show
     the two 3-vertex truncation sets agree, hence the third entries agree
     (distinctness from `p15_elV_ne_of_barV`) + `DIHV_SYM`;
   - `k = 4`: new `p15_mcell4_verts_eq` (clean k=4 vertex-set rigidity via
     `p15_rogers_common` + `TEZFFSK` at 3) + `DIHV_SYM`/`DIHV_SYM_2`.
7. No new axiom, no `sorry`, no `admit`, no `native_decide`.

## Source accounting (hard rules)

- `git diff --numstat`: **1018 insertions, 3 deletions** in one tracked file.
- The only deleted lines are the three target `… := sorry` tails; their
  frozen statement prefixes are reproduced byte-for-byte on the new `… := by`
  lines (`LEFT_ACTION_LIST_2_EXISTS`, `LEFT_ACTION_LIST_3_EXISTS`, `DIHX_SYM`).
- File `sorry` count: **15 → 12**. The action-list pair is off-path (does not
  change the e2e source count); `DIHX_SYM` is the PA15 e2e direct source and is
  now value-level clean.
- Added-line forbidden-word scan (`sorry|admit|native_decide`): none.
- Two hunks only: 3517 (action-list helpers + proofs) and 4334 (DIHX helpers +
  proof).
- Builds (non-parallel, `nice -n 19`): `lake build Kepler.Text.PackingAuto15`
  EXIT=0, 8700 jobs, run after the action-list targets and again after
  `DIHX_SYM`; final log in `pa15_build_final.log`.

## Reproduction

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd /tmp/p4p8/lean
nice -n 19 lake build Kepler.Text.PackingAuto15      # EXIT=0, 8700 jobs
nice -n 19 lake env lean <snapshot>/valax3.lean       # axioms + valax3
```

Probe output (verbatim, `axioms_output.txt`):

```
'Kepler.Text.LEFT_ACTION_LIST_2_EXISTS' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LEFT_ACTION_LIST_3_EXISTS' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DIHX_SYM' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LEFT_ACTION_LIST_2_EXISTS' theorem-call axioms: [propext, Quot.sound]
'Kepler.Text.LEFT_ACTION_LIST_3_EXISTS' theorem-call axioms: [propext, Quot.sound]
'Kepler.Text.DIHX_SYM' theorem-call axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DIHX_SYM' theorems visited: 41006
```

## Notes for the next wave

- `HDTFNFZ`/`LEPJBDJ` are **not** needed for `DIHX_SYM`; the reusable kit is
  `p15_cellParamsD_exists_of_VX` + `p15_paramsD_eq_params` +
  `p15_trunc_set_eq`/`p15_mcell4_verts_eq`.
- `p15_mcell4_verts_eq` is a clean replacement for the k=4 truncation-set
  content of `LEPJBDJ` (full vertex set equality from same non-null `mcell 4`
  plus `barV`).
- Time-box held ~2h; no memory holds needed (free memory ≥80% throughout).
