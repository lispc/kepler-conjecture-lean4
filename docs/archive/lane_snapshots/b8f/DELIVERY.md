# B8f delivery — SLTSTLO2 CLOSED (AJRIPQN final root)

**Status: DONE.** `SLTSTLO2` is fully proved in `PackingAuto13.lean`
(statement text unchanged; the declaration was moved verbatim inside the
same file so it sits after its private helpers — see landmine #441).
Probe of the public capstone chain now reports the standard three axioms
with **zero `sorryAx`**:

```
'Kepler.Text.SLTSTLO2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.AJRIPQN'  depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DDZUPHJ'  depends on axioms: [propext, Classical.choice, Quot.sound]
```

PA13 real-`sorry` count: 3 → **1** (only `URRPHBZ2`, other lane).
Zero new `sorry`, zero new `axiom`, no `native_decide`, no `admit`.

## Change summary (PA13 only)

`git diff --numstat`: **+982 / −26**, file 2721 → 3677 lines. The 26
deletions are exactly the old `SLTSTLO2` docstring/statement/`sorry`
block, re-inserted verbatim (statement byte-identical) after the new
private helpers. No other declaration's statement was touched.

New private helpers (all proved, no `sorry`):

1. `p13t_aff_eq_zero` — affine coordinates from LI of three differences:
   `A•a+B•b+C•c+D•d = 0` with `A+B+C+D = 0` ⇒ all coefficients 0.
2. `p13t_li_base_swap` — `LI ![a-c,b-c,d-c] ⇒ LI ![a-d,b-d,c-d]`
   (triangular change of base `a-d=(a-c)-(d-c)`, etc.).
3. `p13t_hull_ky5` — HOL `CONVEX_HULL_KY_LEMMA_5` (marchal2.hl:3536) in
   affine-coordinate form: `{a,b,c,d}` affinely independent,
   `x ∈ hull{a,b,c}` off line `ab`, `d ∈ [x,y]`,
   `p ∈ hull{a,b,c,d} ∩ hull{a,b,x,y} ⇒ p ∈ hull{a,b,x,d}`.
   The extra hypothesis `x ∉ aff{a,b}` replaces HOL's
   CARD + `IN_2_2_IMP_CONVEX_HULL_4` machinery: after writing
   `y = (d-(1-η)x)/η`, the `c`-coefficient is `μx·x_c` with
   `x_c>0`, forcing `μx ≥ 0`, so all four coefficients are convex.
4. `p13t_omega_coords_unique` — uniqueness of affine coordinates in the
   omega basis `{u0,s1,s2,s3}` (`s1 = midpoint u0 u1`,
   `s2 = m0 u0+m1 u1+m2 u2`, `m2≠0`, `{u0,u1,u2,s3}` independent):
   substitute `s1,s2`, apply `p13t_aff_eq_zero`, triangular solve.
5. `p13t_circ2_notMem_aff_pair` — the circumcenter of a nondegenerate
   triangle is not on the line through two vertices when
   `hl (u0,u1) < hl (u0,u1,u2)` (line parametrization + equal distances
   force the midpoint; contradicted by strict `XNHPWAB4`).
6. `p13t_mcell1_mcell3_subset_Z` — **(1,3) theorem** (HOL
   SLTSTLO.hl:2437-3309), `mcell1 ∩ mcell3 ⊆ B3 ∪ B7`:
   - `hull{u0,s1,s2,s3}` (`ROGERS_EXPLICIT`) is converted to
     `hull{u0,u1,s2,s3}` (substitute `s1=(u0+u1)/2`) and fed to
     `p13t_hull_ky5` together with `hull{u0,u1,u2,s}` (`mcell3`) and
     `s ∈ [s2,s3]`, `s2 ∈ hull{u0,u1,u2}`, `s2 ∉ aff{u0,u1}`;
     result `p ∈ hull{u0,u1,s2,s}`, then `CONVEX_HULL_4_IMP_2_2` gives
     `p ∈ [m,n]`, `m∈[u0,u1]`, `n∈[s2,s]`.
   - **B7 branch** (`m ∈ [s1,u1]`): write `m=(1+λ)s1-λu0`,
     `n=(1-νB)s2+νB s3`; the coefficients of `p` in the omega basis are
     `k0=-(1-θ)λ≤0`; uniqueness against the nonnegative rogers
     coefficients forces `a0=0`, so `p ∈ hull{s1,s2,s3} = B7`.
   - **B3 branch** (`m ∈ [u0,s1]`): build `q` with `p ∈ [u0,q]`,
     `q ∈ [n,s1]`; then `q∈voronoiList V [u0,u1]` (convexity),
     `dist q u0 ≤√2` (convexity via `convexOn_univ_dist`), and
     `(q-s1)⊥(u1-u0)` (`MHFTTZN4` with `[u0,u1]`), hence
     `inner(q-u0,u1-u0)=d²/2 ≥ dist(q,u0)·d·a`; cone homogeneity gives
     `p ∈ rconeGe`, and the `mcell1` complement of `rconeGt` upgrades it
     to `rconeEq = B3`. The degenerate denominator (`τq=0`) case lands
     in `B6`.
7. `p13t_mcell0_subset_B2` — under `hl ul < √2`, `mcell0 ⊆ B2` (every
   Rogers vertex is within `√2` of `u0`: `HL_DECREASE`, midpoint and
   `p13t_omega2_dist`, `HL_EQ_DIST0`; hull bound by
   `convexHull_min` into `closedBall`).
8. `p13_cell_unique_off_Z` — off `Z`, `i,j≤4`, `p∈mcell i ∩ mcell j ⇒
   i=j`: if `p ∈ mcell4` then `hl ul<√2`, cells 1/2/3 are empty and
   mcell0 lands in `B2`; otherwise `i,j≤3` and `interval_cases` dispatches
   to `p13_disjoint_mcell0_mcell1/0_2/1_2`, `p13t_mcell0/1/2_mcell3_subset_Z`.
9. `SLTSTLO2` body — `Z := sltZ`, `p13_sltZ_null`,
   `p13_sltstlo2_exists` (SLTSTLO1), uniqueness by
   `p13_cell_unique_off_Z`, assembled into `∃!`.

## Build / probe record (serial, no `-j`/`-K`)

- `lake build Kepler.Text.PackingAuto13` → **green, 8697 jobs**.
- `lake build Kepler.Text.PackingAuto17` → **green, 8699 jobs**.
- `lake build Kepler.Text.PackingConcl` → **green, 8715 jobs**;
  its own `info:` lines still report `sorryAx` only for unrelated
  upstream discharged interfaces (LUIKGMH/GRHIDFA/IPVICGW/RSIWAMP/
  UTEOITF), unchanged by this lane.
- Probe (`lake env lean probe.lean`):
  - `#print axioms Kepler.Text.SLTSTLO2` → `[propext, Classical.choice,
    Quot.sound]`
  - `#print axioms Kepler.Text.AJRIPQN` → `[propext, Classical.choice,
    Quot.sound]`
  - `#print axioms Kepler.Text.DDZUPHJ` → `[propext, Classical.choice,
    Quot.sound]`

## md5 (three-way, final)

`f95dfe3b635e083bd7fa7c8cecd38d73`
- `/tmp/p4b8f/lean/Kepler/Text/PackingAuto13.lean` (lane clone)
- `~/repos/kepler-conjecture-lean4/lean/Kepler/Text/PackingAuto13.lean` (main, copy only, not committed)
- `~/c17_backup/lane_snapshots/b8f/PA13.lean` (snapshot)

Baseline before this lane: `0bab2dd444891ed6f16f7bdb9d7a2677` (HEAD
c8b43895 of the lane clone, byte-identical to the main repo file).

## New landmines (#430-#444)

430. `λ` is the lambda binder in Lean and **cannot be used as an
     identifier**; `obtain ⟨λa,...⟩` gives "unexpected token 'λ'". Use
     `lA/lB/...` or `lam`.
431. `mul_div_cancel₀ a h : b * (a / b) = a` (note reversed factors);
     `mul_div_cancel_right₀ a h : a * b / b = a`. `d / 2` is
     definitionally `d * 2⁻¹`, so `ring` closes
     `‖(2:ℝ)‖⁻¹ * d = d / 2` after `show ‖(2:ℝ)‖ = 2`.
432. `← inner_eq_dot` (dot→inner) produces `WithLp.toLp 2 (...)`-shaped
    arguments that no longer match plain `u1 - u0` patterns in later
    `rw`s. Convert hypotheses with the forward direction
    (`rw [inner_eq_dot] at h`) and keep cone arithmetic in dot products;
    `rw [hpd, WithLp.ofLp_smul, smul_dotProduct]` on a smul under a dot
    is fragile (unsolved goals).
433. `rw [mem_segment_iff_div] at h` destroys the segment membership;
    keep `have h' := h` before rewriting when the membership is needed
    later (e.g. for `ConvexOn.le_on_segment`).
434. `convexOn_univ_dist` has no named `𝕜` argument; use
    `(convexOn_univ_dist u0).le_on_segment (mem_univ s2) (mem_univ s) hseg`.
435. `ConvexOn.le_on_segment` for `convexOn_dist u0` gives bounds on
    `dist z' u0` (argument order!), so endpoint bounds need `dist_comm`.
436. `Metric.mem_closedBall` membership appears as
    `dist (omega...) u0 ≤ r`; use `simpa [Metric.mem_closedBall, dist_comm]`.
437. `simpa [hdV]` reduces nested `hdV [u0,u1,u2,u3].tail.tail` fine;
    explicit `show hdV ...tail.tail = u2 from rfl` simp lemmas sometimes
    do not fire on the tail occurrences.
438. `p13t_li_triple` returns LI with base `u2`; `p13t_li_base_swap`
    converts to base `s` (needed by `p13t_hull_ky5`, whose `d` is `s`).
439. Rogers is `hull{u0,s1,s2,s3}`, while `p13t_hull_ky5` needs
    `hull{u0,u1,s2,s3}`: substitute `s1=(u0+u1)/2`, giving convex
    coefficients `(b0+b1/2, b1/2, b2, b3)` (do NOT feed the s1-basis
    directly — application type mismatch).
440. `field_simp` may close the goal entirely; a following `ring` then
    errors "No goals to be solved". Chain them only when a goal remains.
441. Declarations must precede use: `sltZ`, `p13_sltZ_null`,
    `p13_sltstlo2_exists`, `p13_cell_unique_off_Z` are defined after the
    original `SLTSTLO2` location, so the capstone statement was moved
    verbatim to the end of the SLTSTLO section (after the private
    helpers). Statement text untouched; name/type unchanged.
442. In the 16-goal `interval_cases` matrix the goal is a numeral
    equality; close contradictions from `False` lemmas with `.elim`
    (`exact (h.elim)`), not `exact h`.
443. `HL_DECREASE V [u0,u1,u2] 2 1` already concludes
    `hl (truncateSimplex 1 [u0,u1,u2]) ≤ hl [u0,u1,u2]`; only the
    truncate-1 `TRUNCATE_SIMPLEX_EXPLICIT_1` rewrite is needed (a
    truncate-2 rewrite is a no-op and fails).
444. `p13t_mcell1_mcell3_subset_Z`'s `hnotgt` conversion needs all three
    rewrites: `hdV ul = u0`, `hdV ul.tail = u1`,
    `truncateSimplex 1 ul = [u0,u1]`, with `show ... from rfl` for the
    first two.

## Next steps for the orchestrator

1. Gate + commit + push of the single modified file
   (`lean/Kepler/Text/PackingAuto13.lean`, copied but not committed).
2. Rebuild main-repo oleans PA13/PA17/PackingConcl and run
   `auto_gate.sh`; probe `SLTSTLO2`/`AJRIPQN` (expected standard three).
3. `URRPHBZ2` is now the only real `sorry` left in PA13 (different
   lane); no action needed here.
4. AJRIPQN no longer has any `sorryAx` in its dependency closure; the
   PA17 docstring (lines ~899/903) still calls `SLTSTLO2`/`DDZUPHJ`
   "sorry" — cosmetic update candidate, not required for soundness.
