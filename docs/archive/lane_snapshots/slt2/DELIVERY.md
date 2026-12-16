# B8 SLTSTLO2 delivery (AJRIPQN B8 lane), B8c-e continuation

**Status: PARTIAL (advanced).** PA13 builds green; `SLTSTLO2` itself is still
`sorry` (statement unchanged, zero new sorry/axiom/native_decide). Two of the
three missing uniqueness intersections are now FULLY PROVED and landed:

- **(2,3): `mcell2 ∩ mcell3 ⊆ B4`** (stronger than the stated `B4∪B5∪B7`).
- **(0,3): `mcell0 ∩ mcell3 ⊆ B6 ∪ B5`** (B6 = base plane, B5 = segment
  `[s2,s3]`; both are in `Z`).

Missing: **(1,3)** (`mcell1 ∩ mcell3`), then `p13_cell_unique_off_Z`, then
the `∃!` assembly. PA13 pity count: URRPHBZ2 + SLTSTLO2 + DDZUPHJ (3).

## Landed this round (all green, PA13)

Shared framework (inserted before DDZUPHJ):
- `p13t_aff_coords_unique`: uniqueness of affine coordinates for four
  points, from `LinearIndependent ℝ ![a-d,b-d,c-d]`.
- `p13t_affDim_insert`: copy of PA6's private `p6_affDim_insert`.
- `p13t_voronoiList_mono`, `p13t_barV2_ne` (pairwise distinctness from
  equal `affDim` of Voronoi lists), `p13t_omega2_cc`,
  `p13t_omega2_dist`, `p13t_notMem_aff_of_vor` (a Voronoi-list point
  farther than the circumradius is outside the affine hull; MHFTTZN4 +
  `inner_self_eq_zero`), `p13t_li_triple` (LI of `![u0-u2,u1-u2,s-u2]`
  via `AFFINE_INDEPENDENT_IMP_INDEPENDENT` + a Fin 3 embedding).

### (2,3) route (`p13t_mcell2_mcell3_subset_Z`)
With `s = mxi`, `s2 = omega 2`, `s3 = omega 3`, `s = (1-B)s2 + B s3`
(`B ≤ 1`), `s2 ∈ hull{u0,u1,u2}` (`XNHPWAB2`), `p ∈ hull{u0,u1,u2,s}`
and `p ∈ affGe{u0,u1}{s,s3}` (`AFF_GE_2_2`).  Substitute `s3` and `s2`
in the `affGe` representation and compare with the `mcell3` weights in the
affinely independent basis `{u0,u1,s,u2}` (`p13t_lin_indep` via
`p13t_li_triple`).  The `u2` coefficient equals
`t4 * (-(α/β)) * (μ2)` ≤ 0 while the `mcell3` weight is ≥ 0, hence both
are 0, so `p ∈ aff{u0,u1,s} = B4`.

### (0,3) route (`p13t_mcell0_mcell3_subset_Z`)
Pyramid coordinates over `P = aff{u0,u1,u2}`:
`rogers = hull{u0,s1,s2,s3}` and `mcell3 = hull{u0,u1,u2,s}`.
From `s ∈ [s2,s3]` write `s = s2 + λ(s3-s2)`; `n = s3-s2` is normal to `P`
(`BARV_CIRCUMCENTER_PROJECTION`).  A point of the intersection is
`p = (1-t) r + t s3` with `r ∈ hull{u0,s1,s2}` and (comparing the
`n`-component of the two hull representations via `inner · n`) `t ≤ λ`.
Writing `w = r-s2 = μ0(u0-s2)+μ1(s1-s2)`, and using
`s2-s1 ⊥ u1-u0` (projection of the circumcenter, not right triangle
excluded by packing), one gets
`dist(p,u0)^2 = ‖(1-t)w-(u0-s2)‖^2 + t^2‖n‖^2 ≤ h2^2 + t^2‖n‖^2`
with `h2 = hl[u0,u1,u2]`.  Since `dist(u0,s)^2 = h2^2+λ^2‖n‖^2 = 2`,
the far hypothesis `dist(p,u0) ≥ √2` forces `t = λ` and the base-norm
equality; the latter gives `w = 0` (via `(1-α)^2Y+(1-β)^2Z = Y+Z`,
`0≤α,β≤1`), hence `p ∈ [s2,s3] = B5`.  If `t=0`, `p ∈ P = B6`.
(The auxiliary midpoint algebra uses `left_sub_midpoint`; the scalar must
be annotated `(-(1/2 : ℝ))`.)

## Remaining (1,3), exact architecture (prescription)

HOL SLTSTLO.hl 2437-3309.  With `p ∈ mcell1 ∩ mcell3`:
1. `p ∈ hull{u0,u1,s2,s}` from `KY_LEMMA_5` (hull intersection lemma)
   applied to `{u0,u1,u2,s}` / `{u0,u1,s2,s3}` (needs `p ∉ B4`; if
   `p ∈ B4` we are already done, so case split).
2. `CONVEX_HULL_4_IMP_2_2` gives `m ∈ [u0,u1]`, `n ∈ [s2,s]`,
   `p ∈ [m,n]`.
3. Split `m ∈ [u0,s1]` / `m ∈ [s1,u1]`.
   - `[s1,u1]`: `p ∈ aff{s1,s2,s3} = B7` by coefficient uniqueness in
     the affinely independent basis `{u0,s1,s2,s3}` (the `u0` coefficient
     is `-(1-w)ν ≤ 0`, while the rogers weight is ≥ 0).
   - `[u0,s1]`: build `q` with `p ∈ [u0,q]`, `q ∈ [n,s1]` (elementary
     algebra on `m = u u0+v s1`).  Then `q ∈ voronoiList V [u0,u1]`
     (`n,s1` are, convexity), `dist(q,u0) ≤ √2` (convexity of ball via
     `SIMPLEX_FURTHEST_LT_2`), and `(q-s1) ⊥ (u1-u0)` (`MHFTTZN4` with
     `ul=[u0,u1]`), so `inner(q-u0,u1-u0)=d²/2 ≥ dist(q,u0)*d*a`
     (because `dist(q,u0) ≤ √2`).  Cone homogeneity gives
     `p ∈ rconeGe u0 u1 a`; with `¬ rconeGt` this is `p ∈ B3`.
4. Either way `p ∈ Z`.

A tractable implementation strategy: implement `KY_LEMMA_5` via affine
coordinates (our `p13t_aff_coords_unique`; the HOL proof with
`IN_2_2_IMP_CONVEX_HULL_4` is avoidable: after substituting
`y = (d-(1-η)x)/η`, `p = λa a+λb b+μx x+(λy/η)d` directly, where
`μx = λx-λy(1-η)/η` is ≥0 because the `c`-coefficient `γ = x_c μx ≥ 0`
and `x_c > 0`).  For the B7 branch one needs affine independence of
`{u0,s1,s2,s3}`: `{u0,s1,s2}` is independent (right triangle at `u2`
with all sides ≥ 2 is impossible by packing), and `s3 ∉ P` by
`p13t_notMem_aff_of_vor`; then `p6_affdep_of_dim` + `p13t_affDim_insert`.

## Build / probe record

- md5 (main clone = snapshot) `fcc443d25020d961c44a03006d6639b7`
  - `/tmp/p4slt3/lean/Kepler/Text/PackingAuto13.lean`
  - `~/c17_backup/lane_snapshots/slt2/PA13.partial-b8ce.lean`
  - `~/c17_backup/lane_snapshots/slt2/PA13.lean`
- `lake build Kepler.Text.PackingAuto13` -> green, 8697 jobs (~54 s,
  single job, no -j/-K).
- `lake build Kepler.Text.PackingAuto17` -> green, 8699 jobs.
- `lake build Kepler.Text.PackingConcl` -> green, 8715 jobs; Concl's own
  info lines still report `sorryAx` for unrelated upstream declarations
  (`LUIKGMH/GRHIDFA/..._concl_discharged`), unchanged by this lane.
- Probe `#print axioms` for every dependency used by the two new lemmas:
  standard three only (`propext, Classical.choice, Quot.sound`), no
  `sorryAx`.  `#print axioms Kepler.Text.SLTSTLO2` still reports
  `sorryAx` (the theorem itself is still sorry).
- `grep` for real sorry bodies in PA13: URRPHBZ2, SLTSTLO2, DDZUPHJ only.

## New landmines (#340-#359)

340. `roveList`/`set` abbreviations: `set s2 := ...` plus `rw [hs2def]`
     direction matters; use `rw [← hseq, hs2def, hs3def]` to push a goal
     from `s2,s3` to the literal omega terms (not `←`).
341. `CONVEX_HULL_4` on `{u0,u1,u2,u2}` is the cheapest explicit 3-hull
     weight extraction.
342. Affine-coordinate uniqueness via `Fintype.linearIndependent_iff` on
     `![a-d,b-d,c-d]` is painless; getting the LI from
     `¬affineDependent` needs `AFFINE_INDEPENDENT_IMP_INDEPENDENT` + a
     Fin-embedding into `S \ {d}` (requires pairwise distinctness).
343. `AFFINE_INDEPENDENT_IMP_INDEPENDENT` is green; do NOT use
     `AFFINE_INDEPENDENT_OMEGA_LIST_N` (still sorry in PA7).
344. `p6_affdep_of_dim` + a copied `p13t_affDim_insert` proves
     `¬affineDependent` of an inserted 4-set once the cardinal bound is
     supplied; the bound `Nat.card {u0,u1,u2,s} ≤ 4` is easiest via
     `([u0,u1,u2,s] : List V3).toFinset.card` and
     `List.toFinset_card_le` (Finset literals do not commute definitionally).
345. `Finset.card_insert_le` produces `insert a s`, so `simpa` does not
     reorder `{u0,u1,u2,s}`; use the List bound instead.
346. `Submodule.span_induction` motive must be
     `fun (z : V3) (_ : z ∈ span ...) => ...`; otherwise dot notation
     elaborates `z` as the `ofLp` function and the induction fails.
347. `rw [add_dotProduct]` does not fire on `(a+b).ofLp ⬝ᵥ n.ofLp`; first
     `rw [WithLp.ofLp_add]` (same for `ofLp_smul`).
348. Prefer `inner` over `⬝ᵥ` for ``n``-component comparisons; then
     `real_inner_smul_left/right`, `inner_neg_left`, `inner_sub_left`
     work on `V3` without `WithLp` unfolding.
349. `real_inner_smul_right` sometimes fails as an `rw` rule due to
     elaboration; use explicit application
     `real_inner_smul_right x y r`.
350. `rw [dist_eq_norm]` yields `‖u0 - s‖` not `‖s - u0‖`; state
     decompositions in the `u0 - s` orientation or use `norm_neg`.
351. `norm_add_sq_real` produces `2 * inner x y`; pull the scalar with
     `real_inner_smul_right` before rewriting the orthogonality fact.
352. `set_option maxHeartbeats 5000000` is needed for the (0,3) proof;
     with 200k it times out at `whnf`/`isDefEq`.
353. Default `linarith`/`nlinarith` can fail on syntactically equal
     norm-square atoms after calc; use explicit chain lemmas
     (`add_le_add_right` + `simpa [add_comm]`) or state the intermediate
     sums as `have hsum1/hsum2`.
354. `add_le_add_right h c` in this Mathlib prints as `c+a ≤ c+b`; use
     `simpa [add_comm]` to match `a+c`.
355. `pow_le_pow_left₀ ha3 ha3le 2` is the robust way to get
     `a3^2 ≤ B^2`; `nlinarith` alone can loop/fail.
356. For `(-(1/2)) • v` annotate `(-(1/2 : ℝ))`; otherwise elaboration can
     produce `ℤ` division coercions and `rfl` fails on syntactically
     identical-looking sides.
357. `left_sub_midpoint` + `smul_neg` + `neg_smul` + explicit
     `(⅟(2:ℝ)) = 1/2` rewrite proves `u0 - midpoint = -(1/2)•(u1-u0)`.
358. `sq_eq_one_iff : a^2 = 1 ↔ a = 1 ∨ a = -1`; `pow_eq_one_iff` in this
     toolchain has an odd `2 = 0` disjunct and is awkward to apply.
359. `MEM`/`subset_affineSpan ℝ _ (by simp)` must be used for the plane
     membership in `hPorthI`/`hPorth`; plain `by simp` does not prove
     `u0 ∈ affineSpan {u0,u1,u2}`.

## DDZUPHJ handoff

Unchanged and untouched: still `sorry` (PA13 line ~2493).  It needs
`TEZFFSK`/`NJIUTIU` (now green in PA9 after B6) plus `RVFXZBU`; its
docstring's `RVFXZBU1` claim is not HOL-faithful (see earlier note).
