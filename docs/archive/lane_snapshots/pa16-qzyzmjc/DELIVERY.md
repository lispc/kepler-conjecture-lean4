# Lane delivery — pa16-qzyzmjc (2026-11-03, HEAD f8b3e46f)

## Verdict: CLOSED (both targets)

`lean/Kepler/Text/PackingAuto16.lean`: the two real sorries of this lane's
chain are discharged:

| piece | HL source | before | after | axiom face |
|---|---|---|---|---|
| `mcellSetNotEmpty` (private giant, MCELL_SET_NOT_EMPTY) | QZYZMJC.hl:137-496 | `sorry` | **proved** | `[propext, choice, Quot.sound]` — **standard three, sorry-free** |
| `QZYZMJC` (capstone) | QZYZMJC.hl:503-1108 | `sorry` | **proved** | `[propext, sorryAx, choice, Quot.sound]` — see debt audit |
| `KIZHLTL3` | (no HL proof exists) | `sorry` | `sorry` (unchanged, by design) | `[propext, sorryAx, choice, Quot.sound]` |

Kit: `kit-pa16-qzyzmjc.diff`, +638/−27 lines (deletions = the 2 stale GIANT
docstrings rewritten in place as DISCHARGED + the 2 `sorry` lines).
`git apply --check` against HEAD f8b3e46f: PASS. Applying the kit in a scratch
git repo reproduces `Work.lean` byte-exactly. Statement of `QZYZMJC` frozen
verbatim (2-line signature diff: empty). Zero new imports. Added lines contain
zero `sorry` / `admit` / `native_decide` / `open Classical`.

## Proof methods, one line each

New private helpers (all `p16q_`-prefixed, placed before first consumer,
same `namespace Kepler.Text`, zero new imports):

1. `p16q_finite_lists4` — HOL `FINITE_SET_LIST_LEMMA` @ length 4: the 4-list
   family over a finite set is the image of a 4-fold product set.
2. `p16q_hd_of_trunc0` — `HD_TRUNCATE_SIMPLEX` (PA5) at `j = 0` plus
   `truncateSimplex 0 ul = [v]` gives `hdV ul = v`.
3. `p16q_rooted_lists_finite` — rooted `barV V 3` lists sit in
   `p16q_finite_lists4 (KIUMVTC v 4)`; per-point membership via
   `BARV_SUBSET` + `barV3ImpFinite2` (in-file).
4. `p16q_volume_ball_real` — verbatim localized copy of the later
   `p16_volume_ball_real` (consumers sit above it; declaration order).
5. `p16q_ball_volume_ne_zero` — `volume.real (ball) = 4π/3·q³ > 0` kills
   `volume (ball) = 0`.
6. `p16q_rogers_vol_lt_top` — `rogers` is the compact hull of a finite image
   (`Set.Finite.isCompact_convexHull`, PA12 `MEASURABLE_ROGERS` pattern);
   `IsCompact.measure_lt_top`.
7. `mcellSetNotEmpty` — two-leaf case split (HL port): if every rooted sliver
   `mcell i V ul` (1≤i≤4) is null, then each `rogers V ul ∩ ball v √2` is null
   (SLTSTLO1 covering + volume monotonicity + the `mcell 0 = rogers \ ball`
   split + ENNReal additivity `measure_union_add_inter` + real cancellation
   via `toReal` finiteness bounds); `voronoiClosed V v ∩ ball v √2` is then a
   finite union of nulls (GLTVHUM + p16q_rooted_lists_finite +
   `measure_biUnion_null_iff`), hence `ball v 1` is null (packing distances),
   contradicting `4π/3 > 0`; otherwise the non-null sliver is the witness:
   `mcellSet` by `mcellSet2`, `v ∈ V ∩ mcell i V ul` by `LEPJBDJ`
   (non-null ⇒ nonempty) + `TRUNCATE_SIMPLEX_SUBSET`.
8. `p16q_radial_shrink` — radiality at radius `s` gives radiality at `r ≤ s`
   for the set met with `ball x r` (pure unfolding of `radialNorm`).
9. `p16q_setSumCongr` / `p16q_setSum_lmull` / `p16q_setSum_superset_eq` /
   `p16q_ae_biUnion` / `p16q_vol_biUnion_finset_real` / `p16q_ball_lt_top` —
   localized copies of the later in-file `p16_` bridges (declaration order).
10. `QZYZMJC` — HL chain, steps A–L: (A) goal set = non-null cells `S` via
    `VX`-of-null-is-∅ (def) + `HDTFNFZ`; (B) `F = {mcell_set cells ∋ v}` is
    finite (pairs `(i, ul)` over `{i ≤ 4} ×ˢ` finite 4-lists of
    `V ∩ ball v 4`, i = 0 killed by `LEPJBDJ_0`); (C) choice-function `f` of
    radiality radii per cell (`URRPHBZ2` + `choose`); (E) uniform
    `r' = min r₀ ½` where `r₀ = min f(S)` via `Finset.min'`, nonempty by
    `mcellSetNotEmpty`; (D) `sol_spec` at `r'` directly through
    `p16q_radial_shrink` (the HL `f t`-radius detour and `lemma_r_r'_fix2`
    rescale are unnecessary because sol_spec is radius-independent);
    (D′) `p16q_setSumCongr` + `p16q_setSum_superset_eq` (null cells
    contribute 0); (G) `p16q_setSum_lmull` +
    `p16q_vol_biUnion_finset_real` over `F.toFinset` — pairwise
    a.e.-disjointness by `AJRIPQN` uniqueness (null case by measure-mono);
    (I/J/K) `⋃(family) ∩ ball v r' = ball v r'` by the covering
    `ball v r' ⊆ voronoiClosed V v` (packing distances) `⊆ ⋃F`
    (GLTVHUM + SLTSTLO1 + LEPJBDJ, `mcell 0` branch killed by
    `hdV ul = v` and `r' < 1 < √2`); (L) `(3/r'³)·(4π/3·r'³) = 4π`.

## 缺件表 (missing pieces)

None needed to be newly proved beyond the table above. Everything the two
fills consume exists on the Lean side and is transitively importable through
PA16's existing imports (import closure of PA2/PA5/PA10/PA12/PA15/PA17):

| needed | where | status |
|---|---|---|
| `LEPJBDJ`, `LEPJBDJ_0` | PA11:858/886 | proved interfaces (k2/k3 internals sorryed upstream — see audit) |
| `GLTVHUM` | PA6:1265 | proved |
| `SLTSTLO1` | PA13:598 | proved (upstream NEEDS listed in its docstring) |
| `URRPHBZ2` | PA13:361 | **sorryed in PA13** (consumed as legal in-tree flow) |
| `HDTFNFZ` | PA10:1143 | proved via LEPJBDJ/LEPJBDJ_0 |
| `AJRIPQN` | PA17:931 | proved interface (internals consume sorried upstream pieces) |
| `KIUMVTC` | PA5:817 | proved |
| `MEASURABLE_MCELL` / `BOUNDED_MCELL` / `MEASURABLE_ROGERS` | PA10:1949 / PA10:1705 / PA12:432 | proved |
| `sol_spec`, `radialNorm`, `EventuallyRadial` | Kepler.Geom.Volume | proved |
| `BARV_3_EXPLICIT` (PA8), `BARV_SUBSET`/`HD_TRUNCATE_SIMPLEX` (PA5), `TRUNCATE_SIMPLEX_SUBSET`/`SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET` (PA6) | proved |
| `VORONOI_LIST_3_SINGLETON_EXPLICIT` | PA12 | sorryed upstream; consumed via in-file shim (pre-existing) |
| `measurePosLtAffDim3_p17` etc. | PA17 internals | sorryed upstream (under AJRIPQN) |

No new e2e cone sources created. The sorried declarations consumed by
`QZYZMJC` were already cone members before this lane (KIZHLTL1/2/4, which are
discharged, consume the same chain: URRPHBZ2/SLTSTLO1/PA11-internals/
AJRIPQN/PA12-shim).

## Axiom faces (verbatim)

```
'Kepler.Text.QZYZMJC' depends on axioms: [propext, sorryAx, choice, Quot.sound]
'_private.check_axioms.0.Kepler.Text.mcellSetNotEmpty' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.KIZHLTL3' depends on axioms: [propext, sorryAx, choice, Quot.sound]
```

Note the private name `_private.check_axioms.0.Kepler.Text.mcellSetNotEmpty`:
in the real file (namespace-scoped) the declaration is
`Kepler.Text.mcellSetNotEmpty`; the `check_axioms.0` prefix is an artifact of
`#print axioms` being run in a throwaway copy of the file (the axiom set is
what matters and is file-independent).

## 搬债审计 (consumed-debt audit)

`QZYZMJC`'s `sorryAx` reaches it through exactly the in-tree sorried giants
its HL proof legitimately consumes, all of which were already cone members
pre-lane (PA13 `URRPHBZ2 := by sorry`; PA11 `k2Case`/`k3Subset` and their
`SIMPLEX_FURTHEST_LT_2`/`MXI_EXPLICIT` privates behind `LEPJBDJ`/`HDTFNFZ`;
PA17 `AJRIPQN` internals; PA12 `VORONOI_LIST_3_SINGLETON_EXPLICIT` shim).
`mcellSetNotEmpty` is now sorry-free — it previously WAS a cone source, so
closing it is a real −1 on the source count; `QZYZMJC`'s own direct `sorry`
is gone, its remaining `sorryAx` is inherited debt, unchanged in kind and
position from the pre-lane cone. `KIZHLTL3` stays sorried (no HL proof
exists anywhere in the local tree; stated faithfully by the PA16 header).

## Warning spectrum (final vs baseline; only-shrink rule)

- baseline (HEAD snapshot): 3 `declaration uses sorry` + 7 linter warnings.
- final: **1** `declaration uses sorry` (KIZHLTL3) + the same 7 linter
  warnings, line-shifted. Zero new warnings, zero new errors. Full-file RC=0.

## 残件 (residuals)

1. `KIZHLTL3` sorried — no HL proof exists (PA16 header documents this);
   out of this lane's scope by the work order.
2. `QZYZMJC` carries inherited `sorryAx` (see audit); fully closing its face
   requires the marchal3 lane's `URRPHBZ2`/PA11-internal discharges
   (parallel-owned PackingAuto13/11 internals) — not reachable from this lane
   without touching other lanes' files.
3. `lemmaRRFix2` and some `p16_` measure helpers are now unused by QZYZMJC's
   proof (superseded by the radial-shrink route); they remain in place (the
   gate forbids moving/deleting existing lines) and feed other discharged
   capstones (KIZHLTL1/2/4 chains), so no dead-code removal was attempted.

## Process incident (disclosed)

During kit verification, an over-broad `git apply` test command touched the
main repo's tracked file `lean/Kepler/Text/PackingAuto16.lean` once. It was
immediately reverted (`git checkout -- <file>`) and the restore was verified
byte-identical to HEAD (`cmp` against `git show HEAD:...`). Final
`git status --porcelain` at delivery: empty. Net tracked change by this lane:
zero. All lane work lives in /tmp/pa16-qzyzmjc/ and the snapshot dir.
