# DELIVERY — wt1-matan-precision-w1

Lane `wt1-matan-precision-w1`, 2026-11-25. Dir: `/tmp/wt1-matan-precision-w1/`.
Deliverable: **new file only** `lean/Kepler/Text/TaylorSecond/LeafKitPrec.lean`
(357 lines), no landed file touched, main repo tracked files zero-diff.

- source: `/tmp/wt1-matan-precision-w1/src/LeafKitPrec.lean`
- patch: `patch.diff` (header both sides `a/lean/... b/lean/...`; `git apply --check` PASS on main repo HEAD `2000076d`)
- src sha256: `b534507a8ea2d58c2849aa3ba9f7a586dd0f8534ac9a782d312e5db1c282ab97`
- patch sha256: in `SHA256SUMS`

## 1. Acceptance (orchestrator re-runs; do not take on faith)

Compile command (exactly as run; 1 lean, memlim 12 GB, `nice -n 19`, no `exec`,
PPID=1 self-kill in `compile.sh`):

```
cd ~/repos/kepler-conjecture-lean4/lean
nice -n 19 ~/c17_backup/memlim.sh --rss-gb 12 --name matan-final -- \
  /usr/bin/time -l lake env lean --threads 1 \
    -R /tmp/wt1-matan-precision-w1/lean \
    -o /tmp/wt1-matan-precision-w1/pool/Kepler/Text/TaylorSecond/LeafKitPrec.olean \
    /tmp/wt1-matan-precision-w1/lean/Kepler/Text/TaylorSecond/LeafKitPrec.lean
```

(the `lean/` mirror of the file is a byte copy of `src/LeafKitPrec.lean`;
`LEAN_PATH` = `lake env printenv LEAN_PATH` of the main tree, so upstream
`Kepler.Text.TaylorSecond.LeafKit` resolves from the main `.lake` oleans.)

Measured (log `logs/final.log`, rc `logs/final.log.rc`):

| metric | value |
|---|---|
| RC | **0** |
| errors | **0** |
| warnings | 6 (5× unusedSimpArgs + 1× unused binder `hr` in `lk_mirror_alg`; no RC effect, §7.1-5) |
| wall (script) | **10 s** |
| `/usr/bin/time -l` real | **7.21 s** |
| peak RSS | **5,766,938,624 B = 5.77 GB** (5.37 GiB) |
| swaps | 0 |
| olean | **986,216 B** |
| memlim | `child rc=0`, no cap fired |
| import cost | 95 modules (`LeafKit` closure), ≈5 s / 5.5 GB of the above |

`#print axioms` (verbatim, tail of `logs/final.log`) — **all six are exactly standard three**:

```
'Kepler.Text.TaylorSecond.lk_atan_le_a9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_atan_ge_b11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_matan_direct9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_matan_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_matan_u9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_mirror_alg' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `axiom` / `sorry` / `admit` / `native_decide` anywhere (the only textual hits
are the header sentence saying so: lines 22–23). Zero deletions ⇒ NOTES-LANE
exempt (AGENTS §5-2).

## 2. Content — per-lemma line counts (final file, 357 lines)

| # | lemma | L | lines | statement (short) |
|---|---|---|---|---|
| 1 | `lkA9` (def) | 38–40 | 3 | `s − s³/3 + s⁵/5 − s⁷/7 + s⁹/9` |
| 2 | `lkB11` (def) | 41–42 | 2 | `lkA9 s − s¹¹/11` |
| 3 | `lk_hasDerivAt_a9` | 43–51 | 9 | `d lkA9 = 1 − x² + x⁴ − x⁶ + x⁸` |
| 4 | `lk_deriv_a9` | 52–54 | 3 | `deriv` form of 3 |
| 5 | `lk_hasDerivAt_b11` | 55–63 | 9 | `d lkB11 = 1 − x² + x⁴ − x⁶ + x⁸ − x¹⁰` |
| 6 | `lk_deriv_b11` | 64–67 | 4 | `deriv` form of 5 |
| 7 | `lk_continuous_a9` | 68–70 | 3 | `Continuous lkA9` (from 3) |
| 8 | `lk_continuous_b11` | 71–75 | 5 | `Continuous lkB11` (from 5) |
| 9 | **`lk_atan_le_a9`** | 76–98 | 23 | `0 ≤ s → arctan s ≤ lkA9 s` (deriv `s¹⁰/(1+s²)`) |
| 10 | **`lk_atan_ge_b11`** | 99–121 | 23 | `0 ≤ s → lkB11 s ≤ arctan s` (deriv of `arctan − lkB11` is `s¹²/(1+s²)`) |
| 11 | `lk_a9_zero` | 122–124 | 3 | `lkA9 0 = 0` |
| 12 | `lk_b11_zero` | 125–127 | 3 | `lkB11 0 = 0` |
| 13 | `lk_a9_mono` | 128–148 | 21 | increasing on `[0,1]` (`(1−x²)(1+x⁴) + x⁸ ≥ 0`) |
| 14 | `lk_b11_mono` | 149–182 | 34 | increasing on `[0,1]` (`(1−x²)(1+x⁴+x⁸) ≥ 0`) |
| 15 | **`lk_matan_direct9`** | 183–218 | 36 | `r > 0` ⇒ `mk (1−r/3+r²/5−r³/7+r⁴/9−r⁵/11) (1−r/3+r²/5−r³/7+r⁴/9) ∋ matan r` |
| 16 | `lk_mirror_alg` | 219–226 | 8 | `r = s²` ⇒ `(p/2−a)/s = p/(2s) − a/(1/s)/r` |
| 17 | **`lk_matan_mirror`** | 227–253 | 27 | `0 < r ⇒ matan r = π/(2√r) − matan (1/r)/r` |
| 18 | **`lk_matan_u9`** | 254–357 | 104 | u-form a9/b11 enclosure, `1 < r`, `ql² ≤ r ≤ qh²`, `1 ≤ ql ≤ qh` |

Dependencies: 3–8 from landed `lk_hasDerivAt_a5/a7`; 9–10 from
`Kepler.NliBanks12.nb12_nonneg_of_deriv` (qualified); 13–14 from
`monotoneOn_of_deriv_nonneg` (same skeleton as landed `lk_a5_mono`/`lk_a7_mono`);
15 from `lk_matan_eq` + `lk_sqrt_pow` + 9/10 (skeleton of landed `lk_matan_direct`);
17 from `lk_arctan_inv`, `Real.sqrt_inv`, 16; 18 from 9/10/13/14 + `Real.arctan_mono`
(skeleton of landed `lk_matan_u`, with the a5↔a9 and a7↔b11 roles swapped, see §3).

Independent numeric cross-check (float, not part of the proof): `lk_matan_direct9`
sound on 2·10⁵ log-uniform `r ∈ [1e-6, 1e4]`; `lk_matan_mirror` identity to 1e-12
on the same grid; `lk_matan_u9` sound on 5000 `r ∈ [4,40]` with 1e-4-grid rational
sqrt brackets; `(hi − lo) = r⁵/11` exact in `Fraction` arithmetic.

## 3. Statement of the delivered brackets (exact)

- `lk_matan_direct9`: width **`r⁵/11`** exactly (series remainder in `s = √r` is `s¹⁰/11`).
  At `r = 1/4`: `8.878e-5` (landed a5/a7 direct: `2.232e-3`, **25.1×** wider);
  at `r = 1/2`: `2.841e-3` vs `1.786e-2` (**6.3×**).
  `width ≤ 1e-6 ⟺ r ≤ 0.1019`; `width ≤ 1e-5 ⟺ r ≤ 0.0635`.
- `lk_matan_u9`: numerator bracket `(πlo/2 − lkA9(1/ql)) .. (πhi/2 − lkB11(1/qh))`,
  divided by `qh` / `ql`. Series argument is `1/q ≤ 1` (needs `1 ≤ ql`, the landed
  `lk_matan_u` hypothesis `hq3`). Remainder at `q ≥ 2` (`r ≥ 4`): `(1/q)¹¹/11 ≤ 4.4e-5`
  vs a5/a7's `(1/q)⁷/7 ≤ 1.1e-3` ⇒ **25.1×** tighter at `r = 4`, better as `r` grows.
- Note the a5/a7 → a9/b11 swap in the u-form is **not** uniform: the *upper*
  truncation `a9` is used on the **lower** sqrt bracket (`1/ql`, monotone increasing),
  the *lower* truncation `b11` on the **upper** (`1/qh`). Both are needed —
  upper truncation ⇒ upper bound of `arctan`, lower truncation ⇒ lower bound.

## 4. Not done / limits (see REPORT.md §3 for the full 交代)

- The WORKORDER §0 target "point bracket width ≤ 1e-6 on the pass domain" is
  **not reached by a9/b11 alone** at `r = 1/4` (`8.88e-5`) — the a9/b11 remainder
  at series argument `1/2` (`r = 1/4`) is `1e-4` by construction. Reachable with a
  caller-side cut: direct9 at `r ≤ 0.1019`, everything above routed to
  `lk_matan_mirror` + `lk_matan_wplus` (width `~1e-8`). Numbers in REPORT.
- No emitter/generator change, no caller switch (out of scope: 只新增文件).
- `15873/RRLR` wide-box HOL splitting: out of scope (per WORKORDER).
