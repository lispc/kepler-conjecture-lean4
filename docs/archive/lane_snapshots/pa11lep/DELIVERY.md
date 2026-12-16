# PA11 / LEPJBDJ — DELIVERY

Lane file: `lean/Kepler/Text/PackingAuto11.lean` (only tracked change).
HEAD: `4053ef5a`. Imports unchanged (PA2, PA5, PA6, PA7, PA8, Polytope, Mathlib).
`git diff --numstat` = `434 48 lean/Kepler/Text/PackingAuto11.lean`.

## Per-piece result

| piece | result | new proof lines (incl. docstring) | axiom status | consumed clean kit |
|---|---|---|---|---|
| `rogersInterVLemma` (marchal2.hl:626-667) | CLOSED | 17 | standard 3 | `GLTVHUM` (PA6), `BARV_SUBSET` (PA5), `TRUNCATE_SIMPLEX_EXPLICIT_0` (PA8) |
| `k3Subset` (LEPJBDJ.hl:740-906) | CLOSED | 161 | standard 3 | `WAUFCHE1`, `XNHPWAB1`, `HL_EQ_DIST0` (PA7), `OMEGA_LIST_N_IN_VORONOI_LIST`/`CONVEX_VORONOI_LIST` (PA5), `VORONOI_SET_SUBSET` (PA6), `simplexFurthestLt2` (PA11), new `p11_segmentInterCball` |
| `k2Case` (LEPJBDJ.hl:126-656) | CLOSED | 118 (+95 `p11_k2_core`, +27 `p11_mem_affGe_vertex`) | standard 3 | `hlPair` (PA11), `BARV_SUBSET`, `TRUNCATE_SIMPLEX_BARV`, `TRUNCATE_SIMPLEX_EXPLICIT_1`, `norm_sq_eq_dot`/`inner_eq_dot`, `mul_le_mul_iff_right₀`, `Real.sqrt` kit |
| `LEPJBDJ` (assembly) | unchanged statement, now clean | — | **standard 3** | k1/k3/k4 branches + new k2 branch |
| `LEPJBDJ_0` (assembly) | unchanged statement, now clean | — | **standard 3** | `rogersInterVLemma` |

Proof-sorry count: **3 → 0**. Total `sorry` occurrences in the file: 9 → 4, all
four remaining are pre-existing docstring references to the PA2 interface
bodies (`LEPJBDJ_concl`/`LEPJBDJ_0_concl`), which are out of this lane.

New private lemmas (all fully proved):
- `p11_segmentInterCball` — chain-copy of PA12 `SEGMENT_INTER_CBALL_LEMMA`
  (IVT on `AffineMap.lineMap`).
- `p11_mem_affGe_vertex` — chain-copy of PA12 `p12_mem_affGe_vertex`
  (indicator weight; replaces HOL `SUM_UNION_LZERO`/`SUM_DIS2` usage).
- `p11_k2_core` — projection-free metric core of k2.

No new imports; no cycle introduced.

## Acceptance evidence

- `nice -n 19 lake build Kepler.Text.PackingAuto11` → **EXIT=0**
  (`pa11_build_final.log`, "Build completed successfully (8693 jobs)").
- `nice -n 19 lake build Kepler.Text.Hypermap` → **EXIT=0**
  (`pa11_hypermap_build.log`, "Build completed successfully (1201 jobs)").
- `#print axioms` (type level, `pa11_ax.log`):
  - `Kepler.Text.LEPJBDJ` = `[propext, Classical.choice, Quot.sound]`
  - `Kepler.Text.LEPJBDJ_0` = `[propext, Classical.choice, Quot.sound]`
  - private `k2Case`, `k3Subset`, `rogersInterVLemma`, `p11_k2_core`,
    `p11_segmentInterCball`, `p11_mem_affGe_vertex` = `[propext,
    Classical.choice, Quot.sound]` (suffix-discovery probe).
  - `mxiExplicit` = `[propext, sorryAx, Classical.choice, Quot.sound]`
    (pre-existing; unused by `LEPJBDJ`, documented in the header).
- `#valax3` (value-level theorem-call graph, `pa11_valax3.log`):
  - `LEPJBDJ`: `[propext, Classical.choice, Quot.sound]`, 21,853 theorems.
  - `LEPJBDJ_0`: `[propext, Classical.choice, Quot.sound]`, 36,785 theorems.
  - No sorryAx at value level; type level and value level agree.
- Added lines banned-word scan: zero hits for `sorry|admit|native_decide|axiom`.
- `git status --short`: only `lean/Kepler/Text/PackingAuto11.lean` modified.

## Design notes / deviations from HOL

- HOL k2 uses an explicit orthogonal projection, between-case analysis and two
  Pythagoras splits. The Lean proof replaces that with the algebraic
  decomposition `A = (x-u0)·(u1-u0)`, `t = A/L²`, `s = tL`, `w = (1-t)L`: the
  two `rcone_ge` memberships alone yield `s ≥ d0·a`, `w ≥ d1·a`, and `s+w = L`,
  so the same contradiction `L ≥ 2L/√2` follows without constructing the
  projection point. This is a faithful metric argument, not a weakening.
- HOL k3 consumes `MXI_EXPLICIT`; the Lean proof re-derives the two endpoint
  distances and the segment crossing from clean PA7/PA8 lemmas because the
  convenient PA2 interface `MXI_EXISTS_concl` still has a placeholder body and
  PA12's clean proof is downstream of PA11.
- `u0 ≠ u1` in k2 cannot come from `Packing` (equal centers are allowed); it
  is derived from the `barV` nondg clauses on `[u0,u1]` and `[u0]`.
- Two harmless unused-variable warnings remain (`hs` in `k3Subset` and
  `k2Case`): the statements are frozen and saturation is not needed by these
  branches once `mxiExplicit` is not consumed.

## Blockers

None for PA11. All three direct e2e sources are closed; `LEPJBDJ` and
`LEPJBDJ_0` are clean at both type and value level.

## Next minimal attack surface (outside this lane)

1. Merge-time discharge: replace the `sorry` bodies of PA2
   `LEPJBDJ_concl`/`LEPJBDJ_0_concl` with `exact LEPJBDJ` / `exact LEPJBDJ_0`
   (interfaces are identical; PA11 is now clean). PA12's parallel
   `ROGERS_INTER_V_LEMMA` copy can likewise be routed through the same proof
   shape (PA12 imports PA11, but PA11's lemma is private, so PA12 needs either
   a public re-export or a local chain-copy).
2. R1 taint chain (`LEPJBDJ` → `HDTFNFZ` → PA24 B chain) is now severed at the
   PA11 end: any downstream branch that only consumed `LEPJBDJ`'s statement
   can drop the sorryAx note.
3. `mxiExplicit` (PA11:835) is the only tainted declaration left in the file;
   if some downstream consumer needs it, replace its body with the clean
   inline route used by `k3Subset` (ω2: `XNHPWAB1`+`HL_EQ_DIST0`; ω3:
   `WAUFCHE1`; crossing: `p11_segmentInterCball`; epsilon: `Classical.epsilon_spec`),
   or delete it if PA12/PA20/PA24 no longer reference it.

## Snapshot contents

`PackingAuto11.lean` (final), `PackingAuto11.orig.lean` (baseline),
`pa11lep.diff`, `pa11_build_final.log`, `pa11_hypermap_build.log`,
`pa11_ax.lean`/`pa11_ax.log`, `pa11_valax3.lean`/`pa11_valax3.log`,
`MD5SUMS`.
