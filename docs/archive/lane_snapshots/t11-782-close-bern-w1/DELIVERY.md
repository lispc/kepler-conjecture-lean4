# DELIVERY — Lane `t11-782-close-bern-w1` (`−2 SORRIED`: `nliT11_7823243247` + `nliT11_7550003505_1_1_1`)

**Verdict: `PASS / READY-TO-LAND` (`−2 SORRIED`, pure Standard Three, 7 leaves, 1 file, 91 s compile)**

## 1. Executive Summary & Mathematical Breakthrough

Instead of the prior 26,915-leaf (`4,838` certified + `22,077` T5 transfer) S3 tree (~45 MB source, ~20 h single-slot compile), `mainEstimate_7823243247` is closed in **ONE self-contained 477-line Lean file (`25.1 KB`)** using **only 7 kernel-reflected Bernstein leaves**, compiling in **90.91 s** (`rc=0`, Peak RSS `5.87 GB`, peak footprint `1.37 GB`, pure Standard Three):

1. **Root $S_3$ canonical wedge reduction (`x4 ≤ x5 ≤ x6`)**: Eliminates all `22,077` T5 transfer leaves and `PosTreeN` / `coversB` machinery at the root in 15 lines (`le_total` + `deltaX_sym01'`/`12'` + `eulerAX_sym01'`/`12'`).
2. **Positive linear combination (`comboF`) across the transition surface**:
   $$\mathrm{comboF}(c, y_1, y_2, y_3, x_4, x_5, x_6) := \Delta(y_1^2, y_2^2, y_3^2, x_4, x_5, x_6) + c \cdot (-2\,\mathrm{eulerAX}(y_1^2, y_2^2, y_3^2, x_4, x_5, x_6)), \quad c \ge 0.$$
   For any $c \ge 0$, $\mathrm{comboF}(c) > 0 \implies \Delta > 0 \lor \mathrm{eulerAX} < 0$ (`disj_of_comboF_pos`). This completely avoids resolving the curved 5D hypersurface $\{\Delta = 0\} \cap \{\mathrm{eulerAX} = 0\}$ with axis-aligned boxes!
3. **Exact coordinate-wise concavity in $(x_4, x_5, x_6)$**: Because $\Delta$ is quadratic with leading coefficients $-y_1^2, -y_2^2, -y_3^2 \le 0$ in $x_4, x_5, x_6$ and $-2\,\mathrm{eulerAX}$ is **linear** in $(x_4, x_5, x_6)$, $\mathrm{comboF}(c)$ is strictly concave in each of $x_4, x_5, x_6$. Thus positivity on a 6D box reduces to positivity at its **8 corners** in $(x_4, x_5, x_6)$ (`comboF_pos_of_corners3`).
4. **Exact scaled 3D integer Bernstein positivity (`BernPoly.evalPoly_pos_of_bern`)**: At each $(x_4, x_5, x_6) = (n_4/D_x, n_5/D_x, n_6/D_x)$ corner, multiplying by $D_y^4 D_x^3 > 0$ produces an exact 3-variable integer polynomial `comboPoly3` on $[0, 1]^3$ (`Dy = 25`, `Dx = 5` for LLL and `Dx = 125` for the other 6 leaves). All 8 corners of each leaf are checked by a single kernel `by decide` (`checkBox782`).
5. **7-leaf partition of `x4 ≤ x5 ≤ x6`** (split at `59/5 = 11.8`):

| # | Leaf | `y1` | `y2` | `y3` | `x4` | `x5` | `x6` | `Dx` | Weight `c` |
|---|---|---|---|---|---|---|---|---|---|
| 1 | `cert_LLL` | `[2, 63/25]` | `[2, 63/25]` | `[2, 63/25]` | `[9, 59/5]` | `[9, 59/5]` | `[9, 59/5]` | `5` | `0` |
| 2 | `cert_LLH_a` | `[2, 63/25]` | `[2, 63/25]` | `[2, 58/25]` | `[9, 59/5]` | `[9, 59/5]` | `[59/5, 1916/125]` | `125` | `14` |
| 3 | `cert_LLH_b` | `[2, 63/25]` | `[2, 63/25]` | `[58/25, 63/25]` | `[9, 59/5]` | `[9, 59/5]` | `[59/5, 1916/125]` | `125` | `5` |
| 4 | `cert_LHH_a` | `[2, 63/25]` | `[2, 63/25]` | `[2, 63/25]` | `[9, 52/5]` | `[59/5, 1916/125]` | `[59/5, 1916/125]` | `125` | `18` |
| 5 | `cert_LHH_b` | `[2, 63/25]` | `[2, 63/25]` | `[2, 63/25]` | `[52/5, 59/5]` | `[59/5, 1916/125]` | `[59/5, 1916/125]` | `125` | `21` |
| 6 | `cert_HHH_a` | `[2, 63/25]` | `[2, 63/25]` | `[2, 63/25]` | `[59/5, 13]` | `[59/5, 1916/125]` | `[59/5, 1916/125]` | `125` | `24` |
| 7 | `cert_HHH_b` | `[2, 63/25]` | `[2, 63/25]` | `[2, 63/25]` | `[13, 1916/125]` | `[59/5, 1916/125]` | `[59/5, 1916/125]` | `125` | `28` |

> **Codebase slimming bonus**: `Has1Bridge782S3.lean` imports ONLY `BernPoly`, `SphereKit`, and `LocalAuto1`. It does **NOT** depend on the 43 previously landed T1 shards (`Has1Leaves782S3_000..042.lean`, ~8 MB `.lean`), `Has1DeltaZ.lean`, `Has1DeltaConc.lean`, or `Has1Perm782.lean` — those can optionally be retired in a separate cleanup commit once landed.

---

## 2. Build Metrics & Resource Measurements

All builds ran on Lean `v4.32.2` (`--threads=1`, `nice -n 19`, slot-locked via `/tmp/lean_slot{1,2,3}.d`, guarded by `~/c17_backup/orch_guard.sh`, read-only main `.lake`, zero symlinks).

| Module | Role | Lines | `.lean` size | `.olean` size | RC | Wall (`real`) | User | Peak RSS | Peak Footprint | Swaps |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Has1Bridge782S3` | Production proof of `mainEstimate_7823243247S3` + 3 negative controls | 477 | 25,119 B (25 KB) | 4,514,680 B (4.3 MB) | **0** | **90.91 s** | 65.14 s | 5.87 GB (`6,305,873,920` B) | 1.37 GB (`1,468,396,720` B) | 0 |
| `ProbeVerify782And111` | End-to-end verification of `check_782` + `check_111` via `Has1Bridge111` | 43 | 1,604 B (1.6 KB) | 41,968 B (41 KB) | **0** | **6.64 s** | 2.78 s | 5.37 GB (`5,768,019,968` B) | 0.82 GB (`881,754,864` B) | 0 |

---

## 3. Verbatim `#print axioms` Output

### From `logs/Has1Bridge782S3.log` (`rc=0`, 0 errors, 0 warnings):
```text
'Kepler.Text.TaylorSecond.NLI6.Has1Family.mainEstimate_7823243247S3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Has1Family.nc_root_c0' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Has1Family.nc_root_c15' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Has1Family.nc_corrupted_leaf' depends on axioms: [propext, Quot.sound]
```

### From `logs/ProbeVerify782And111.log` (`rc=0`, 0 errors, 0 warnings):
```text
'Kepler.Text.TaylorSecond.NLI6.Has1Family.mainEstimate_7823243247S3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Has1Family.ProbeVerify782And111.check_782' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Has1Family.ProbeVerify782And111.check_111' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Has1Family.nc_root_c0' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Has1Family.nc_root_c15' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Has1Family.nc_corrupted_leaf' depends on axioms: [propext, Quot.sound]
```

### Negative Controls (all kernel-checked `= false` via `by decide`):
- `nc_root_c0`: Full unsplit root box `[2, 2.52]^3 × [9, 15.328]^3` with `c = 0` → `checkBox782 ... = false`.
- `nc_root_c15`: Full unsplit root box `[2, 2.52]^3 × [9, 15.328]^3` with `c = 15` → `checkBox782 ... = false`.
- `nc_corrupted_leaf`: Corrupted leaf `HHH_b` with wrong weight `c = 0` → `checkBox782 ... = false`.

---

## 4. Exact Wiring Diff for `lean/Kepler/Nli/Assembly/Nli.lean` (`−2 SORRIED`)

> **Important catch verified by `ProbeVerify782And111.lean`**:
> 1. `nliT11_7550003505_1_1_1` (line 4068) precedes `nliT11_7823243247` (line 4171) in `Nli.lean`, so `1_1_1` must instantiate `DeltaSupply` from `Has1Family.mainEstimate_7823243247S3` directly.
> 2. `DeltaSupply` uses `(9 : ℝ) ≤ x4/x5/x6`, whereas `mainEstimate_7823243247` in `LocalAuto1.lean` uses `(9.0 : ℝ) ≤ x4/x5/x6` (`OfScientific.ofScientific 90 true 1`, **not defeq** to `9`). The `(by norm_num; exact h7)` casts in `deltaSupply7823243247` handle this cleanly and were verified at `rc=0` in `ProbeVerify782And111.lean`.

### Step 1: Copy production file (only 1 new file needed!)
Copy `/tmp/t11-782-close-bern-w1/src/Kepler/Text/TaylorSecond/NLI6/Has1Family/Has1Bridge782S3.lean` → `lean/Kepler/Text/TaylorSecond/NLI6/Has1Family/Has1Bridge782S3.lean` (and optionally copy its precompiled `.olean` from `/tmp/t11-782-close-bern-w1/olean/Kepler/Text/TaylorSecond/NLI6/Has1Family/Has1Bridge782S3.olean`).

### Step 2: Patch `lean/Kepler/Nli/Assembly/Nli.lean`
```diff
--- a/lean/Kepler/Nli/Assembly/Nli.lean
+++ b/lean/Kepler/Nli/Assembly/Nli.lean
@@ -29,6 +29,8 @@ import Kepler.Text.TaylorSecond.NLI6.C8519146937.StmtBridge
 import Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.StmtBridge
 import Kepler.Text.TaylorSecond.NLI6.C4652969746.C2.StmtBridge
 import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Top
+import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Bridge782S3  -- t11-782-close-bern-w1: 7-leaf Bernstein closure of 7823243247 (标准三)
+import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Bridge111    -- t11-has1-wave0-mono-and-111-w1 + t11-782-close-bern-w1: 1_1_1 closure via 782 supply (标准三)
 import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Bridge
```

```diff
@@ -4065,7 +4067,13 @@ theorem nliT11_7550003505_1_1_3 : mainEstimate_7550003505_1_1_3 := sorry
 /-- mainEstimate 支 54/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
 theorem nliT11_7550003505_1_1_2 : mainEstimate_7550003505_1_1_2 := sorry
 
+private theorem deltaSupply7823243247 :
+    Kepler.Text.TaylorSecond.NLI6.Has1Family.DeltaSupply :=
+  fun x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he =>
+    (Kepler.Text.TaylorSecond.NLI6.Has1Family.mainEstimate_7823243247S3 x1 x2 x3 x4 x5 x6
+      h1 h2 h3 h4 h5 h6 (by norm_num; exact h7) h8 (by norm_num; exact h9) h10
+      (by norm_num; exact h11) h12).resolve_right (not_lt.mpr he)
+
 /-- mainEstimate 支 55/109（terminal.hl 清单序）；真证接线（`t11-has1-wave0-mono-and-111-w1` + `t11-782-close-bern-w1`）. -/
-theorem nliT11_7550003505_1_1_1 : mainEstimate_7550003505_1_1_1 := sorry
+theorem nliT11_7550003505_1_1_1 : mainEstimate_7550003505_1_1_1 :=
+  Kepler.Text.TaylorSecond.NLI6.Has1Family.mainEstimate_7550003505_1_1_1_of_supply deltaSupply7823243247
```

```diff
@@ -4168,7 +4176,8 @@ theorem nliT11_5744538693 : mainEstimate_5744538693 := by
     unfold delta4SquaredX_t11
     exact sq_pos_of_ne_zero hD4
 
-/-- mainEstimate 支 72/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
-theorem nliT11_7823243247 : mainEstimate_7823243247 := sorry
+/-- mainEstimate 支 72/109（terminal.hl 清单序）；真证接线（`t11-782-close-bern-w1`，7 叶 Bernstein + S3，标准三）. -/
+theorem nliT11_7823243247 : mainEstimate_7823243247 :=
+  Kepler.Text.TaylorSecond.NLI6.Has1Family.mainEstimate_7823243247S3
```

---

## 5. Artifact Inventory & Hygiene Audit

- Main repo `~/repos/kepler-conjecture-lean4`: **ZERO modifications** (`git status --short` empty; `.lake` strictly read-only).
- Symlinks under `/tmp/t11-782-close-bern-w1/`: **0** (`find ... -type l` empty).
- Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`) in `src/`: **0** outside doc comments.

### SHA256 Checksums
```text
766ed133bc1ca84f64956475de34075cb4c07b3f21d1790e5fdb3dd9fd4ab2ca  /tmp/t11-782-close-bern-w1/src/Kepler/Text/TaylorSecond/NLI6/Has1Family/Has1Bridge782S3.lean
deba234ff79d9d0ebce15d8993e5da212260aac5161a21bee5e2e8ccde836a23  /tmp/t11-782-close-bern-w1/src/Kepler/Text/TaylorSecond/NLI6/Has1Family/ProbeVerify782And111.lean
ad6dd969970a43df51e472375276e0c89789b77f7b2e4eae58ab07631a1a36a6  /tmp/t11-782-close-bern-w1/olean/Kepler/Text/TaylorSecond/NLI6/Has1Family/Has1Bridge782S3.olean
33b3dd760b674b031540209d6078459a8fd5fc245e3122df950f4a691f86b1ab  /tmp/t11-782-close-bern-w1/olean/Kepler/Text/TaylorSecond/NLI6/Has1Family/ProbeVerify782And111.olean
```

### Logs
- `/tmp/t11-782-close-bern-w1/logs/Has1Bridge782S3.log`
- `/tmp/t11-782-close-bern-w1/logs/ProbeVerify782And111.log`
