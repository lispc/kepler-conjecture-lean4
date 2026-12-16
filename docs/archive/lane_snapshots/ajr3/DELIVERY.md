# B9 delivery — PA10 measurable/bounded hidden chain (ajr3)

- Lane: AJRIPQN B9
- Clone: /tmp/p4ajr3 (hot clone of main HEAD e63d7dab; PA10 md5 baseline 14bde66ee652b8672e81eb5cfc0d34a1)
- Final PA10 md5: **fe137d26de791abe1ec0a16e49b6536f**
- Delivery copies (all identical md5):
  - main repo `~/repos/kepler-conjecture-lean4/lean/Kepler/Text/PackingAuto10.lean`
  - lane snapshot `~/c17_backup/lane_snapshots/ajr3/PA10.lean` (= `PA10_B9c.lean`)
  - clone `/tmp/p4ajr3/lean/Kepler/Text/PackingAuto10.lean`
- Only PA10 was modified in the main repo. No git / gate / commit was run.

## 1. Per-item statement comparison (frozen statements)

Statement text (from `theorem`/`private theorem` name through `:= by`) was compared
byte-for-byte against the original main-repo file:

```
INTER_RCONE_GE_LE_lemma            IDENTICAL
MCELL_2_PROPERTIES_lemma1          IDENTICAL
measurableSet_affGe_wedge_p10      IDENTICAL
```

Diff of the whole file vs baseline contains exactly the six intended hunks:
inserted aux/HL_2/B9c helpers and three `sorry` bodies replaced; no statement line
or signature was touched. Remaining `sorry` bodies in PA10 are only the pre-existing
`RVFXZBU` i=3 and `YNHYJIT` i=2/3 (B1/B2 scope), not B9.

## 2. Proof routes

### B9a `INTER_RCONE_GE_LE_lemma`
New private helper `inter_rcone_ge_le_aux_p10` (same statement **without** `hbet`) is
proved from `hmem` alone; the frozen public theorem is a one-line wrapper.
Route: set `v = b-a`, `τ = ((p-a)·v)/(v·v)`, `A = τ‖v‖`, `B = (1-τ)‖v‖`,
`h² = ‖p-a‖² - A²`. The two `rconeGe` inequalities give
`A ≥ r‖p-a‖`, `B ≥ r‖p-b‖` (hence `A,B > 0`), squaring gives
`r²(A²+h²) ≤ A²`, `r²(B²+h²) ≤ B²`. For `r² ≤ 1`, `h² ≤ ((1-r²)/r²)·min(A²,B²) ≤ AB`
using `r² ≥ 1/2`; for `r² > 1` the first inequality forces `h² < 0`, contradiction.
Finally `‖p-s‖² = h² + ((A-B)/2)² ≤ ((A+B)/2)² = ‖a-s‖²`.
No rhombus comparison / `SIMPLEX_FURTHEST_LT_2` is needed; `hbet` is redundant.
This is a genuine simplification relative to the scout's 300-line estimate.

### B9b `MCELL_2_PROPERTIES_lemma1`
`BARV_3_EXPLICIT` writes `ul = [u0,u1,u2,u3]`; `mcell2` membership gives the
`if`-guard and the two-cone membership. `u0 ≠ u1` comes from
`TRUNCATE_SIMPLEX_BARV` + `BARV_IMP_LENGTH_EQ_CARD` on `[u0,u1]`.
The trivial cases `p = u0` / `p = u1` close by `HL_2_p10` (a private copy of
PA15 `HL_2`) and `dist_midpoint_left/right`. Otherwise apply the B9a aux lemma
with `a=u0, b=u1, s=midpoint u0 u1`; `hr` from `hl > 0`, `hinv` from
`hl = dist/2 ≥ 1` (packing `dist ≥ 2`) and `hl²/2 ≥ 1/2`.
No wedge/`affGe` and no midpoint-split is needed.

### B9c `measurableSet_affGe_wedge_p10`
General private theorem `measurableSet_affGe_finite_p10` for finite `s,t`:
an indexed-coefficient characterization
`affGe s t = {v | ∃ g : S → ℝ, (∀ w∈t, 0 ≤ g w) ∧ ∑g=1 ∧ v=∑ g w • w}` on a
Finset `S` with `(S:Set V3)=s∪t` (bridge via `Finset.sum_coe_sort_eq_attach` +
`Finset.sum_attach`). Then `affGe` is the countable union over `n` of the
continuous linear image of the compact set
`{g | 0≤g on t, ∑g=1, ∀w, |g w|≤n}`; closedness from preimages of `Ici/Iic/{1}`,
boundedness from the sup-norm Pi bound, compactness from
`Metric.isCompact_iff_isClosed_bounded` under `FiniteDimensional.proper ℝ _`.
The frozen private theorem is a one-line instantiation with `s={u0,u1}`, `t={p,q}`.
This avoids the `¬Collinear3`-gated closedness route (as instructed).

## 3. Axiom probes (full output)

Public targets and consumers:

```
'Kepler.Text.INTER_RCONE_GE_LE_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MCELL_2_PROPERTIES_lemma1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.BOUNDED_MCELL' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MEASURABLE_MCELL' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Private pieces (in-file `#print axioms` probe; module name shows `_stdin` because the
probe was compiled from an appended copy):

```
'_private._stdin.0.Kepler.Text.measurableSet_affGe_wedge_p10' depends on axioms: [propext, choice, Quot.sound]
'_private._stdin.0.Kepler.Text.inter_rcone_ge_le_aux_p10' depends on axioms: [propext, choice, Quot.sound]
'_private._stdin.0.Kepler.Text.HL_2_p10' depends on axioms: [propext, choice, Quot.sound]
'_private._stdin.0.Kepler.Text.measurableSet_affGe_finite_p10' depends on axioms: [propext, choice, Quot.sound]
```

No `sorryAx` in any of the eight probes.

## 4. Build logs

`lake build Kepler.Text.PackingAuto10` (clone, serial, no -j/-K):
```
warning: Kepler/Text/PackingAuto10.lean:849:5: Variable name `hbet` is not explicitly referenced.
warning: Kepler/Text/PackingAuto10.lean:882:5: Variable name `hsat` is not explicitly referenced.
warning: Kepler/Text/PackingAuto10.lean:1218:5: Variable name `hsat` is not explicitly referenced.
warning: Kepler/Text/PackingAuto10.lean:1218:26: Variable name `hpack` is not explicitly referenced.
warning: Kepler/Text/PackingAuto10.lean:1218:46: Variable name `hbar` is not explicitly referenced.
Build completed successfully (8694 jobs).
```
rc=0, wall 25.6 s, peak memory footprint 288 MB, max RSS 5.6 GB.

`lake build Kepler.Text.PackingAuto17` (consumer of BOUNDED/MEASURABLE):
rc=0 (background), olean finished 12:49:02 CST. The notification did not retain
the wall-clock line; no-op re-run reports `Build completed successfully (8698 jobs).`
(2.34 s). The first build's exit code was 0.

`lake build Kepler.Text.PackingConcl`:
```
Build completed successfully (8715 jobs).
      192.48 real      1046.47 user        53.93 sys
          7785332736  maximum resident set size
```
rc=0; wall 192.48 s; peak memory footprint 429 MB; max RSS 7.79 GB.

## 5. New minefields #220–#239

- **#220** `hbet` of `INTER_RCONE_GE_LE_lemma` is redundant. `hmem` alone yields
  `A = τ‖v‖ > 0`, `B = (1-τ)‖v‖ > 0` and the whole estimate; the frozen statement
  is proved via an `hbet`-free private aux lemma. Do not port the 300-line rhombus
  comparison.
- **#221** `rconeGe` uses Pi `⬝ᵥ`. Rewrite dot→inner only with `← inner_eq_dot`;
  the forward direction produces `WithLp.toLp` terms that break syntactic matching.
- **#222** `set v := b - a` abstracts `b - a` in hypotheses already in context;
  after the `set`, `h1i` already mentions `v`, so `rw [← hv]` fails.
- **#223** Putting `norm_sub_rev` in a `simpa` list hit maximum recursion depth;
  use `dist_eq_norm` plus local `‖a-b‖ = ‖v‖` rewrites.
- **#224** `dot_self_pos_iff` is stated for the Pi side, not `V3`; use
  `rw [← norm_sq_eq_dot]; exact pow_pos hnvpos 2`.
- **#225** `dist_midpoint_left` returns `‖(2:ℝ)‖⁻¹ * dist`. `norm_num` does not
  evaluate `‖(2:ℝ)‖`; add `have h2 : ‖(2:ℝ)‖ = 2 := by norm_num`, `rw [h2]`.
- **#226** `ring` cannot close `x ≤ x`. Use `linarith`/`simp` for the inequality
  after distance rewrites; reserve `ring` for equalities.
- **#227** `Finset.sup` on `S : Finset V3` expects `V3 → ℕ`; for `g : S → ℝ`
  use `Finset.univ.sup (fun w : S => ⌈|g w|⌉₊)`.
- **#228** After `Set.Finite.mem_toFinset, ← hS`, the residual
  `x ∈ ↑S ↔ x ∈ S` needs `Finset.mem_coe`; do not expect `rfl`.
- **#229** State the indexed `Affsign` characterization with an explicit Finset
  `S` and `hS : (S:Set V3) = s∪t`, not with `hfin.toFinset`; otherwise the
  function type is syntactically a different subtype and `g w` fails to elaborate.
- **#230** `(if hz then g⟨z,hz⟩ else 0) • z` is not syntactically
  `if hz then g⟨z,hz⟩ • z else 0`; bridge with `Finset.sum_congr` + `simp [hz]`.
- **#231** Distinguish `z ∈ (S : Set V3)` from Finset membership; prove
  `z ∈ S` by `rw [← Finset.mem_coe, hS]`.
- **#232** For `s={u0,u1}`, `t={p,q}`, the naive labeled cone parametrization
  `u0 + cone(u1-u0,p-u0,q-u0)` is **false** in degenerate cases (coincident
  points force coefficient combination with the sign constraint). Do not use it.
- **#233** The correct measurability route is the indexed coefficient space on a
  finite `S`, with compact cubes `∀w, |g w| ≤ n`, unioned over `n`.
- **#234** `isCompact_iff_isClosed_bounded` is `Metric.isCompact_iff_isClosed_bounded`.
- **#235** `isClosed_Icc` endpoints are not inferred; use `Iic`/`Ici` preimages
  for `|g w| ≤ n`.
- **#236** `FiniteDimensional.proper ℝ _` supplies `ProperSpace (S → ℝ)` for a
  finite Finset subtype; the Pi finite-dimensional instance must be in scope.
- **#237** In this Mathlib `IsCompact.image` takes `Continuous f` (not
  `ContinuousOn`).
- **#238** Nested `rintro ⟨n, g, hg, rfl⟩` over `Set.mem_iUnion` + `Set.mem_image`
  can fail ("right is not inductive datatype"); use `obtain` stepwise.
- **#239** `MCELL_2_PROPERTIES_lemma1` needs neither the `mcell2` wedge (`affGe`)
  nor the `between` midpoint split. The two-cone membership alone suffices; the
  projection-point swap lemma is unnecessary.

## 6. B7 handoff note

B7 (`DDZUPHJ`) can consume `MCELL_2_PROPERTIES_lemma1` and `BOUNDED_MCELL` /
`MEASURABLE_MCELL` without `sorryAx` now. If B7 needs the same edge-cell cone
estimate without a betweenness hypothesis, use the new private
`inter_rcone_ge_le_aux_p10` (copy it if PA10 privacy blocks access, or promote it
at merge). PA10 still contains the unrelated `RVFXZBU` i=3 and `YNHYJIT` i=2/3
`sorry`s owned by B1/B2; they are untouched and not on the BOUNDED/MEASURABLE
proof paths. Docstrings of the three filled items still contain the old
"out of budget / NEEDS / still sorry'ed" wording because the statement-freezing
discipline was interpreted strictly; only proof bodies were replaced. Cosmetic
docstring cleanup is safe at merge if the gate does not compare docstrings.

## 7. Snapshots

- `~/c17_backup/lane_snapshots/ajr3/PA10_B9a.lean` — PA10 with B9a only
  (md5 recorded after B9a application).
- `~/c17_backup/lane_snapshots/ajr3/PA10.lean` = `PA10_B9c.lean` — final.
- `~/c17_backup/lane_snapshots/ajr3/PROGRESS.md` — running log.
