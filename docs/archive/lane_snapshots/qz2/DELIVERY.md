# AJRIPQN B5b/c/d — QZKSYKG2 `k = 2` lane delivery

- Date: 2026-10-22
- Clone: `/tmp/p4qz2` (source HEAD `8c68e6c0`, no rsync re-run, `.lake` untouched)
- Delivered file: `lean/Kepler/Text/PackingAuto14.lean`
- MD5 (all three copies): `96aa2de3af9de15b322d70fec01dd3bf`
  - main repo: `~/repos/kepler-conjecture-lean4/lean/Kepler/Text/PackingAuto14.lean`
  - snapshot: `~/c17_backup/lane_snapshots/qz2/PA14.lean`
  - clone: `/tmp/p4qz2/lean/Kepler/Text/PackingAuto14.lean`
- No git, no gate, no commit. Statement of `QZKSYKG2` (SF-38 tail-fixed
  comprehension) is byte-for-byte unchanged; no signature/premise changes.

## 1. Result

`QZKSYKG2` is now split by `hk : k ∈ {0,1,2,3,4}` into five explicit cases:

| k | status |
|---|---|
| 0 | proved (`mcell0 = rogers \ ball`, identity permutation) |
| 1 | proved (`mcell1 ⊆ rogers`, identity permutation) |
| 2 | **fully proved** via `mcell2_subset_rogers_pair` (two-Rogers cover) |
| 3 | scaffold `sorry` with `-- NEEDS: QZKSYKG2 k=3` |
| 4 | scaffold `sorry` with `-- NEEDS: QZKSYKG2 k=4` |

Bare-`sorry` ledger:
- `QZKSYKG2` itself: 1 → 2 (k=3 and k=4 only); **net +1**.
- Whole PA14: 3 → 4 (pre-existing `ynhyjit_p14` i=3 at PA14:965 and
  `QZKSYKG1` at PA14:1946 are untouched).
- No `admit`, no `native_decide`.
- k=2 is genuinely sorry-free: a same-module probe on the private cover lemma
  returns `[propext, choice, Quot.sound]` (no `sorryAx`); see §5.

## 2. k = 2 proof route

The HOL proof (`QZKSYKG.hl:325-2251`) is replaced by a shorter equivalent
route with the same geometric content. Write `ul = [u0,u1,u2,u3]`,
`s1 = omegaListN V ul 1`, `s2 = omegaListN V ul 2`, `s3 = omegaListN V ul 3`,
`m = mxi V ul`, `h = hl [u0,u1]`, `a = h / sqrt 2`.
Under `hl (truncateSimplex 1 ul) < sqrt 2 ≤ hl ul`, `mcell2` is

```
(rconeGe u0 u1 a ∩ rconeGe u1 u0 a) ∩ affGe {u0,u1} {m,s3}.
```

1. **aff_ge representation** (`AFF_GE_2_2`): for `x ∈ mcell2`,
   `x = t1•u0 + t2•u1 + t3•m + t4•s3`, `t3,t4 ≥ 0`, `Σ ti = 1`.
   Disjointness of `{u0,u1}` and `{m,s3}` is obtained from Voronoi-list
   equidistance plus `hl [u0,u1] > 0`.
2. **Reduce to a segment point**: if `t5 = t3+t4 = 0`, take `z = m`; else
   `z = (t3/t5)•m + (t4/t5)•s3 ∈ [m,s3]`. Then
   `x = t1•u0 + t2•u1 + t5•z`.
3. **Two cone inequalities force `t1,t2 ≥ 0`** (`p14_rcone_coeff`). Using
   `s1 = midpoint u0 u1` and `(z-s1) ⊥ (u1-u0)` (from `MHFTTZN4`),
   ```
   x-u0 = ((2t2+t5)/2)•(u1-u0) + t5•(z-s1),
   x-u1 = (-(2t1+t5)/2)•(u1-u0) + t5•(z-s1).
   ```
   The `rcone_ge` at `u0` gives `0 ≤ 2t2+t5` and the bound
   `t5² ‖z-s1‖² ≤ (2t2+t5)² (2-h²)`; symmetrically at `u1`. Hence it
   suffices that `2-h² ≤ ‖z-s1‖²` (the `hw` hypothesis of the lemma).
4. **`hw`: Voronoi projection / Pythagoras.**
   - `s2` is the closest point of `K = voronoiList V [u0,u1,u2]` to `s1`
     (`omegaListN` definition + `truncateSimplex` explicitness).
   - `p14_closestPoint_inner_le` (convex `K`, closed) gives the variational
     inequality `(s1-s2)·(s3-s2) ≤ 0`, hence `p14_norm_mono_segment` makes
     `‖s1 - (s2+ν(s3-s2))‖` monotone in `ν ≥ 0`.
   - `m ∈ [s2,s3]` (`MXI_EXPLICIT` in the `hl(trunc 2) < sqrt 2` branch,
     `m = s2` in the other branch), `z ∈ [m,s3]`.
   - `hl(trunc 2) < sqrt 2` branch: `dist m u0 = sqrt 2`, `m` equidistant to
     `u0,u1`, so the median formula (`p14_median_eq`, parallelogram law) gives
     `‖m-s1‖² = 2-h²`; monotonicity gives `‖z-s1‖ ≥ ‖m-s1‖`.
   - `sqrt 2 ≤ hl(trunc 2)` branch: `m = s2`; `WAUFCHE1` on `[u0,u1,u2]`
     gives `sqrt 2 ≤ dist s2 u0 = dist s2 u1`, so the inequality version
     (`p14_median_ge`) gives `2-h² ≤ ‖s2-s1‖²`; monotonicity gives
     `‖z-s1‖ ≥ ‖s2-s1‖`.
5. **Hull split** (`rogers` explicit): `ROGERS_EXPLICIT` and
   `p14_swap_pack` give
   ```
   rogers V ul = hull {u0,s1,s2,s3},   rogers V [u1,u0,u2,u3] = hull {u1,s1,s2,s3}.
   ```
   If `t1 ≥ t2`, then `x = (t1-t2)•u0 + (2t2)•s1 + t5•z` is a convex
   combination in `rogers V ul`; if `t2 ≥ t1`, then
   `x = (t2-t1)•u1 + (2t1)•s1 + t5•z` lies in `rogers V [u1,u0,u2,u3]`.
6. **Union membership**: the identity permutation and `Equiv.swap 0 1`
   (with tail-fixedness for indices `≥ 2`, via `p14_leftActionList_refl` /
   `p14_leftActionList_swap01`) are exactly the two elements of the
   comprehension needed in the two branches.

### HOL line map

| HOL `QZKSYKG.hl` | Lean carrier |
|---|---|
| 570-608 (k=2, `BARV_3_EXPLICIT`, `mcell2` unfold) | `QZKSYKG2` k=2 branch + `MCELL_EXPLICIT` |
| 609-685 (identity/swap + `TWO_REARRANGEMENT_LEMMA`, `ROGERS_EXPLICIT`, hull-4 union) | union-membership step, `p14_swap_pack`, `ROGERS_EXPLICIT` |
| 686-930 (`MXI_EXPLICIT`, Voronoi membership, `AFF_GE_2_2`) | `MXI_EXPLICIT`, `OMEGA_LIST_N_IN_VORONOI_LIST_GEN`, `AFF_GE_2_2` |
| 930-1130 (`MHFTTZN4`, `WAUFCHE1`, Pythagoras) | `p14_median_eq/ge`, `p14_orth_of_voronoi`, `WAUFCHE1` |
| 1130-1650 (rcone coefficient contradiction, `CLOSEST_POINT_LE`) | `p14_rcone_coeff`, `p14_closestPoint_inner_le` |
| 1650-1900 (`t3+t4=0`, `between m (s2,z)`, distances) | `z` construction, `p14_norm_mono_segment` |
| 1900-2251 (final hull assembly) | hull split + `Convex.sum_mem` |

New private lemmas (PA14 line numbers):
`p14_dist_eq_of_voronoiList` 1238, `p14_closestPoint_le` 1247,
`p14_closestPoint_inner_le` 1274, `p14_median_eq` 1296,
`p14_median_ge` 1318, `p14_norm_mono_segment` 1348,
`p14_rcone_coeff` 1385, `p14_orth_of_voronoi` 1490,
`mcell2_subset_rogers_pair` 1521.

## 3. Scaffolds and remaining work

| Scaffold | Line | NEEDS |
|---|---|---|
| `QZKSYKG2` k=3 | PA14:2063 | `mcell3 = hull({u0,u1,u2} ∪ {mxi})` decomposition: `CONVEX_HULL_4_IMP_3_1` (`convexHull4Imp31` PA14:145), truncation/omega kit, `WAUFCHE1`, `MXI_EXPLICIT`, `MHFTTZN4`, `XNHPWAB1`, `WQPRRDY` (B4, not landed), and the S₃ `LEFT_ACTION_LIST_PROPERTIES` kit (B1) for the 3! images; blocking giant is `ynhyjit_i3_p14` i=3. |
| `QZKSYKG2` k=4 | PA14:2070 | `mcell4 = hull(setOfList ul)` plus `WQPRRDY` (`Rogers.hl:10534`, induction over k), permutation invariance of `setOfList` (B4), `HL_PROPERTIES`; `YIFVQDV_1` also blocks `QZKSYKG1` k=4. |
| `ynhyjit_p14` i=3 | PA14:965 | pre-existing, untouched; B1 S₃ kit. |
| `QZKSYKG1` | PA14:1946 | pre-existing, untouched; S₃/yifvqdv giants. |

B5a (k=3) and the rest of B5 have not been attempted here. The k=2 proof is
independent of those scaffolds: the `sorry`s occur only in the k=3/k=4
branches of the final `rcases`.

## 4. Builds (serial, no -j/-K)

| Command | Jobs | Result |
|---|---|---|
| `lake build Kepler.Text.PackingAuto14` | 8696 | exit 0, `Build completed successfully` |
| `lake build Kepler.Text.PackingAuto17` | 8698 | exit 0, `Build completed successfully` |
| `lake build Kepler.Text.PackingConcl` | 8715 | exit 0, `Build completed successfully` |

Representative logs: `/tmp/qz2work/build9.log` (PA14),
`/tmp/qz2work/build_pa17.log` (PA17), `/tmp/qz2work/build_pc.log`
(PackingConcl). Peak RSS of the PA14 elaboration ~1.2 GB; no memory-pressure
stop was needed. The final PA14 rebuild took ~35 s wall.

## 5. Axiom probes

```
#print axioms Kepler.Text.QZKSYKG2
  'Kepler.Text.QZKSYKG2' depends on axioms:
    [propext, sorryAx, Classical.choice, Quot.sound]     -- k = 3/4 only

#print axioms Kepler.Text.QZKSYKG1
  'Kepler.Text.QZKSYKG1' depends on axioms:
    [propext, sorryAx, Classical.choice, Quot.sound]     -- unchanged

-- same-module probe (temporary copy, not persisted):
#print axioms mcell2_subset_rogers_pair
  '_private...mcell2_subset_rogers_pair' depends on axioms:
    [propext, choice, Quot.sound]                        -- k = 2 is sorry-free
#print axioms p14_rcone_coeff
  '_private...p14_rcone_coeff' depends on axioms:
    [propext, choice, Quot.sound]
```

`QZKSYKG2` is **not** claimed closed; `sorryAx` remains because of the k=3/k=4
scaffolds.

## 6. New hazards #240-#259

240. Bare `sorry` ledger: `QZKSYKG2` 1 → 2 (k=3/4); total PA14 3 → 4. State
     this in every report; do not claim the capstone is axiom-clean.
241. SF-38 tail-fixed comprehension is load-bearing for union membership; the
     statement must stay byte-identical. Do not "simplify" it.
242. `set s1/s2/s3/m : V3 := ...` in the big proof caused deterministic
     heartbeat blowups (`whnf`/`isDefEq`, 5M) because every defeq check unfolds
     the large `omegaListN` bodies. Pass them as explicit theorem variables
     with equations instead.
243. `p14_dist_eq_of_voronoiList` must be called with named arguments
     `(V := V) (wl := ...) (p := ...) (u0 := ...) (u1 := ...)`; otherwise the
     implicit metavariables loop in `isDefEq`.
244. `p14_closestPoint_inner_le` has an implicit `x` not determined by `K`;
     pass `(x := s1)`.
245. With an equation `hmeq : m = mxi V ul`, rewrite `m → mxi` with `rw [hmeq]`;
     `rw [← hmeq]` does nothing to a goal that only contains `m`.
246. In the branch `sqrt 2 ≤ hl (truncateSimplex 2 ul)`, `mxi` reduces to
     `omegaListN V ul 2`; prove `m = s2` by
     `rw [hmeq, mxi, if_pos hge, ← hs2eq]`.
247. `MXI_EXPLICIT` returns the between point as `s` with `s = mxi V ul`; to
     turn `hseg : s ∈ segment s2 s3` into `m ∈ ...` use `rw [hmeq, ← hms]`.
248. `p14_dist_eq_of_voronoiList p ...` returns `dist p u0 = dist p u1`; the
     `u1 → u0` orientation needs `.symm` (type mismatch otherwise).
249. `p14_median_eq` returns an equality; the `hw` hypothesis needs `.ge`
     (`2 - h^2 ≤ ‖m-s1‖^2`), not `le_of_eq` on the wrong orientation.
250. `AFF_GE_2_2` needs `Disjoint {u0,u1} {m,s3}`. After `rw [Set.disjoint_left]`
     the goal is `a ∉ {m,s3}`; use `intro h` and `rcases h with h | h`, not
     `intro a ha hb` followed by `rcases hb` (the third binder can be the
     negation, yielding `Or.symm` type errors).
251. `AFF_GE_2_2` weight order is `t1,t2` for `{x,v}` and `t3,t4` for `{w,z}`;
     `hsum : t1+t2+t3+t4 = 1`. Set `t5 = t3+t4` only after this.
252. `t5 = 0` branch: take `z = m`; rewrite `hxrep` with `ht3z`, `ht4z` and
     `simp`. Do not also rewrite `t3+t4 = 0` after substituting `t3`,`t4`
     (the term has already become `0+0`).
253. `t5 > 0`: `(t3+t4) • ((t3/t5)•m + (t4/t5)•s3) = t3•m+t4•s3` needs
     `rw [smul_add, smul_smul, smul_smul]; field_simp; module`.
254. Segment composition: if `z ∈ [m,s3]` (`a,b`) and `m ∈ [s2,s3]` (`c,d`),
     then `z = s2 + (a*d+b)(s3-s2)` and `d ≤ a*d+b` because
     `(a*d+b)-d = b*(1-d) ≥ 0`. `nlinarith` needs `ha,hb,hab,hc,hd,hcd`.
255. `p14_norm_mono_segment` consumes `(s1-s2)·(s3-s2) ≤ 0` from the
     closest-point variational inequality; the latter needs `Convex ℝ K`,
     `K.Nonempty`, `IsClosed K` and `haveI : Nonempty K := hne.to_subtype`.
256. `p14_closestPoint_le` re-proves the internal `hmin'` of
     `p14_closestPoint_mem`; do not call `Classical.epsilon_spec` twice without
     supplying an existence proof.
257. Median/Pythagoras: write `(2:ℝ) • (m - s1)`; a bare `2 •` is `Nat.smul`
     and `Real.norm_ofNat` then fails with "Norm ℕ".
258. Squared norm algebra: apply `mul_pow` before `sq_abs`; the reverse order
     fails to match `(|a| * ‖b‖)^2`.
259. Keep the rcone algebra in small private lemmas. Inlining it into the
     main theorem (even with free variables) hits the 5M heartbeat limit;
     `nlinarith` in the ~60-hypothesis context is the main cost.

Additionally: this toolchain has no `le_of_not_lt`; use `not_lt.mp`.

## 7. Handoff

- k=3 (B5a) starts from `mcell3 = hull(setOfList (truncateSimplex 2 ul) ∪ {mxi})`
  and needs the B1 S₃ kit (`LEFT_ACTION_LIST_PROPERTIES`) for the 3! union,
  plus B4 `WQPRRDY`; the k=2 file gives the reusable midpoint/median,
  Voronoi-projection and rcone-coefficient lemmas.
- k=4 needs `WQPRRDY` + `HL_PROPERTIES` + `setOfList` permutation invariance;
  `YIFVQDV_1` remains the blocker for `QZKSYKG1` k=4.
- Do not touch `QZKSYKG1`, `ynhyjit_p14` or the other pre-existing sorries.
