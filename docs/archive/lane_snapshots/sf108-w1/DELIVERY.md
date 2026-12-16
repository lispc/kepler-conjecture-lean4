# sf108-w1 交付 — SF-108 执行（LA21 三件 `*_assumption_reduction_p21` 的 ∃-ε 前提补括号，强形式）

- 车道：`sf108-w1`；工作目录 `/tmp/sf108-w1/`；交付 `$S=~/c17_backup/lane_snapshots/sf108-w1/`
- HEAD：起始 `f300a334`；交付时 `08688a01`（外部 docs 落库，`f300a334..08688a01` 只动 `docs/priority-queue.md`；`git diff f300a334..08688a01 -- lean/Kepler/Text/LocalAuto21.lean` = **0 行**）
- 一句话：按 SF-108 (c) 只给 LA21 三件陈述的 7 处 `∃ e, 0 < e ∧ P → Q` 补括号为 `∃ e, 0 < e ∧ (P → Q)`（HOL 同形）；∀ 绑定顺序 / hypotheses / 结论其余逐字不动；证明体仅做与类型变化同构的**形状**调整（`⟨e, fun ⟨he,hP⟩ => …⟩` → `⟨e, he, fun hP => …⟩`），数学内容零改动；零新增 `axiom`/`sorry`/`admit`/`native_decide`，零 `sorry` 删除。
- 关键证据：`#check` 三件均显示 `∃ e, 0 < e ∧ (P → …)`；三件 `#print axioms` 仍 = `[propext, Classical.choice, Quot.sound]`；LA21 岛编 RC=0 / 0 error / 8 warnings（8 条全部 `declaration uses sorry`，与基线逐条同型）；patch `git apply --check` PASS（+103/−115，单文件）。

## 0. 验收摘要

| 验收点 | 结果 |
|---|---|
| `#check @Kepler.Text.a_assumption_reduction_p21` | 7 处中 3 处（ha1/ha2/结论）显示 `∃ e1, 0 < e1 ∧ (… → ∀ (t : ℝ), …)`（RC=0，原文见 §4） |
| `#check @Kepler.Text.b_assumption_reduction_p21` | 3 处（hb1/hb2/结论）同上强形式（RC=0） |
| `#check @Kepler.Text.azim_assumption_reduction_p21` | A7 显示 `∃ e0, 0 < e0 ∧ (azim … = Real.pi → ∀ (t : ℝ), … ≤ Real.pi)`（RC=0；h1/h2 与 A8 的 `∃ e1, 0 < e1 ∧ ∀ t, …` 保持不动） |
| LA21 岛编（patched） | **RC=0，0 error，8 warnings = 8 `declaration uses sorry`**（基线：RC=0，0 error，8 warnings 全同型；归一化警告序列 diff 为空） |
| `#print axioms` a / b / azim | 三件均 `[propext, Classical.choice, Quot.sound]`（基线亦同） |
| 不回归探针（`dihV_obtuse_mono_p21` / `MMs_minimize_tau_fun_p21` / `tau3_taum_nonplanar_p21` / `WNWSHJT_ALT_p21` / `tau3_azim_p21`） | 与基线**逐条相同**（`dihV_obtuse_mono_p21` 仍 `[propext, sorryAx, …]`，因其调用 Section G 两条既有 sorry 件，非本 SF 引入；其余四件标准三） |
| `git apply --check patch.diff` | **PASS**（`08688a01` 工作树；`--stat`：1 file changed, +103/−115） |
| 新增禁造边 | 0（`axiom`/`sorry`/`admit`/`native_decide` 在新增行零命中；`sorry` token 计数 22→22 不变，无 `-  sorry` 行） |
| 主仓 tracked 改动（本车道） | **0**（交付时 `git status --porcelain` = 0 行；主仓 `.lake` LA21 olean 未被改写，见 Evidence §1） |

## 1. 修改清单：7 处陈述（只动括号）

文件：`lean/Kepler/Text/LocalAuto21.lean`（唯一下游消费者 grep：全树无其它 `.lean` 引用三件，`docs/` 记录性文字未改）。

| # | 件 | 位置（HEAD 行 → patched 行） | 加括号前（HEAD） | 加括号后（patched） |
|---|---|---|---|---|
| 1 | `a_assumption_reduction_p21` | ha1：2567 → 2567 | `∃ e1, 0 < e1 ∧ s.a p1 (p1 + 1) = dist … → ∀ t, …` | `∃ e1, 0 < e1 ∧ (s.a p1 (p1 + 1) = dist … → ∀ t, …)` |
| 2 | 同上 | ha2：2569 → 2569 | `∃ e1, 0 < e1 ∧ s.a p1 (p1 + (k - 1)) = dist … → ∀ t, …` | `∃ e1, 0 < e1 ∧ (s.a p1 (p1 + (k - 1)) = dist … → ∀ t, …)` |
| 3 | 同上 | 结论：2571 → 2571 | `∀ i j, ∃ e1, 0 < e1 ∧ s.a i j = dist … → ∀ t, …` | `∀ i j, ∃ e1, 0 < e1 ∧ (s.a i j = dist … → ∀ t, …)` |
| 4 | `b_assumption_reduction_p21` | hb1：2718 → 2712 | `∃ e1, 0 < e1 ∧ dist … = s.b p1 (p1 + 1) → ∀ t, …` | `∃ e1, 0 < e1 ∧ (dist … = s.b p1 (p1 + 1) → ∀ t, …)` |
| 5 | 同上 | hb2：2720 → 2714 | `∃ e1, 0 < e1 ∧ dist … = s.b p1 (p1 + (k - 1)) → ∀ t, …` | `∃ e1, 0 < e1 ∧ (dist … = s.b p1 (p1 + (k - 1)) → ∀ t, …)` |
| 6 | 同上 | 结论：2723 → 2717 | `∀ i j, ∃ e1, 0 < e1 ∧ dist … = s.b i j → ∀ t, …` | `∀ i j, ∃ e1, 0 < e1 ∧ (dist … = s.b i j → ∀ t, …)` |
| 7 | `azim_assumption_reduction_p21` | A7：2901（前件 2902）→ 2889（前件 2890） | `∀ i, ∃ e0, 0 < e0 ∧ azim … = Real.pi → ∀ t, … ≤ Real.pi` | `∀ i, ∃ e0, 0 < e0 ∧ (azim … = Real.pi → ∀ t, … ≤ Real.pi)` |

差分逐字见 `patch.diff`（16 个 hunk，全部落在三件内部；文件其它区域零改动）。解析形核对：
`∧`(prec 35) 高于 `→`(prec 25)，HEAD 的 `0 < e1 ∧ P → Q` = `(0<e1 ∧ P) → Q`（弱形，`P` 假时 `e1:=0` 空洞满足）；patched = `0<e1 ∧ (P → Q)`（强形，HOL `?e1. 0 < e1 /\ (P ==> !t. …)`）。**其余 `∃ eX, 0 < eX ∧ ∀ t, …` 处未动**（`#check` azim 输出中 h1/h2、A8、以及 LA21 其它件的同类槽位均保持原样）。

## 2. 证明体形状调整（允许范围内的最小面，数学内容零改动）

陈述变强后，证明体内部与陈述同型的辅助声明必须同步换型（否则类型不匹配），共 29 个局部点（a 件 12 + b 件 12 + azim 件 5），全部是**同一恒等变换**：

- 构造点 `⟨e, fun hh => body(⟨he, hP⟩ := hh)⟩` → `⟨e, he, fun hP => body⟩`（即把弱形见证的“先合取后蕴含”改成强形的两个分量）；witness `e` 与其正性 `he` 的来源逐字不变（常量 `1` 配 `one_pos`，或 `ha1`/`ha2`/`hb1`/`hb2`/`hclaim` 给出的 `⟨e, he, …⟩`）。
- 消费点 `hb ⟨he1, heq⟩ t ht` → `hb heq t ht`；`hh.2` → `hh`；`hh` 成为等式本身后不再 destructure；azim hA7 中未用到的等式前提以 `intro _` 占位。
- 辅助声明逐字同型换型：`hclaim`（a:2593, b:2741）、`hbounded`（a:2643, b:2791）、`hP`（a:2680, b:2828）、`periodic2_mod_reduce` 的 `P`（a:2688, b:2836）与 `show` 等式块（a:2692–2699, b:2840–2847）、azim 的 `hA7` 类型（3236）。

逐点行号（patched；括号内为 HEAD 对应）：

| 件 | 点 | 行 |
|---|---|---|
| a | hclaim 类型（含注释一行改为“shape `∃e1, 0<e1 ∧ (eq → B)`”） | 2592–2593（2592–2593） |
| a | hclaim diag 分支 | 2603（2603） |
| a | hclaim j≡p1 / j≡p1+1 / j≡p1+k-1 | 2609–2610 / 2617–2619 / 2627–2629（2609–2611 / 2618–2621 / 2629–2632） |
| a | hbounded 类型 + 三支 | 2643–2645 / 2647–2649 / 2656–2658 / 2669–2670（2645–2647 / 2650–2653 / 2660–2663 / 2674–2676） |
| a | hP / P / show | 2680–2683 / 2688–2689 / 2692–2699（2686–2689 / 2694–2695 / 2698–2705） |
| b | hclaim 类型 + diag + 三支 | 2741–2742 / 2751 / 2757–2758 / 2765–2767 / 2775–2777（2747–2748 / 2757 / 2763–2765 / 2772–2775 / 2783–2786） |
| b | hbounded 类型 + 三支 | 2791–2793 / 2795–2797 / 2804–2806 / 2817–2818（2799–2801 / 2804–2807 / 2814–2817 / 2828–2830） |
| b | hP / P / show | 2828–2831 / 2836–2837 / 2840–2847（2840–2843 / 2848–2849 / 2852–2859） |
| azim | hA7 类型 + 四支 | 3236–3239 / 3243–3245 / 3256–3257+3266 / 3267–3271 / 3272–3276（3248–3251 / 3255–3257 / 3268–3269+3278 / 3279–3283 / 3284–3288） |

未改：任何界、hypotheses、索引、∀ 绑定顺序、结论文本、`sorry` 体、`-- DISCHARGES:` 注释、其它定理与定义。注：a 件 hclaim 上方注释含 “weak … shape” 字样，已同步改为新 shape 描述（1 行，仅注释）。

## 3. 编译账（单文件岛编，`nice -n 19`，并发峰值 1）

命令模板（完整见 Evidence §2）：
`LEAN_PATH="/tmp/sf108-w1/{lib,libbase}:$LP" nice -n 19 lean -R /tmp/sf108-w1/shadowroot -o …/lib{base}/Kepler/Text/LocalAuto21.olean …/shadowroot/Kepler/Text/LocalAuto21.lean`

| 日志 | RC | error | warnings | sorry-decls | real | peak RSS | olean bytes |
|---|---|---|---|---|---|---|---|
| `logs/base_LA21.log`（HEAD 源） | 0 | 0 | 8 | 8 | 31.72 s | 1.34 GB | 5,863,520 |
| `logs/patched_LA21.log`（patched 源） | 0 | 0 | 8 | 8 | ~32 s | 1.34 GB | 5,870,192 |

- 归一化警告序列（去路径/行号）：`diff logs/warn_base.norm logs/warn_patched.norm` = **空**；两版都是 8 × `declaration uses `sorry``。sorry 位置：1583/1628 不变，3309/3329/3343/3363/3378/3593 → 3297/3317/3331/3351/3366/3581（a/b 体净缩 12 行导致整体上移，声明集合不变）。
- 第一次编译曾 RC=1（b 件 `show` 块右括号少 1 个），修复后 RC=0；最终交付的 `patch.diff` 是修复后版本。

## 4. `#check` 原文（patched olean；完整日志 `logs/probe_SF108.log`）

### 4.1 `a_assumption_reduction_p21`（ha1/ha2/结论三处）
```
                (∃ e1,
                    0 < e1 ∧
                      (s.a p1 (p1 + 1) = dist (v p1) (v (p1 + 1)) →
                        ∀ (t : ℝ), |t| < e1 → s.a p1 (p1 + 1) ≤ dist (f (v p1) t) (f (v (p1 + 1)) t))) →
                  (∃ e1,
                      0 < e1 ∧
                        (s.a p1 (p1 + (k - 1)) = dist (v p1) (v (p1 + (k - 1))) →
                          ∀ (t : ℝ), |t| < e1 → s.a p1 (p1 + (k - 1)) ≤ dist (f (v p1) t) (f (v (p1 + (k - 1))) t))) →
                    ∀ (i j : ℕ),
                      ∃ e1,
                        0 < e1 ∧
                          (s.a i j = dist (v i) (v j) → ∀ (t : ℝ), |t| < e1 → s.a i j ≤ dist (f (v i) t) (f (v j) t))
```

### 4.2 `b_assumption_reduction_p21`（hb1/hb2/结论三处）
```
                (∃ e1,
                    0 < e1 ∧
                      (dist (v p1) (v (p1 + 1)) = s.b p1 (p1 + 1) →
                        ∀ (t : ℝ), |t| < e1 → dist (f (v p1) t) (f (v (p1 + 1)) t) ≤ s.b p1 (p1 + 1))) →
                  (∃ e1,
                      0 < e1 ∧
                        (dist (v p1) (v (p1 + (k - 1))) = s.b p1 (p1 + (k - 1)) →
                          ∀ (t : ℝ), |t| < e1 → dist (f (v p1) t) (f (v (p1 + (k - 1))) t) ≤ s.b p1 (p1 + (k - 1)))) →
                    ∀ (i j : ℕ),
                      ∃ e1,
                        0 < e1 ∧
                          (dist (v i) (v j) = s.b i j → ∀ (t : ℝ), |t| < e1 → dist (f (v i) t) (f (v j) t) ≤ s.b i j)
```

### 4.3 `azim_assumption_reduction_p21`（A7）
```
                                    (∀ (i : ℕ),
                                        ∃ e0,
                                          0 < e0 ∧
                                            (Kepler.Geom.azim 0 (v i) (v (i + 1)) (v (i + (k - 1))) = Real.pi →
                                              ∀ (t : ℝ),
                                                |t| < e0 →
                                                  Kepler.Geom.azim 0 (f (v i) t) (f (v (i + 1)) t)
                                                      (f (v (i + (k - 1))) t) ≤
                                                    Real.pi)) ∧
```
对照 HEAD（`logs/probe_base.log`）：同位置为 `0 < e1 ∧ s.a … → ∀ t, …`（无括号，弱形）；azim A7 为 `0 < e0 ∧ azim … = Real.pi → ∀ (t : ℝ), …`（无括号）。

## 5. `#print axioms`（patched；基线 `logs/probe_base_axioms.log` 逐条相同）

```
'Kepler.Text.a_assumption_reduction_p21' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.b_assumption_reduction_p21' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.azim_assumption_reduction_p21' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.dihV_obtuse_mono_p21' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.MMs_minimize_tau_fun_p21' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.tau3_taum_nonplanar_p21' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.WNWSHJT_ALT_p21' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.tau3_azim_p21' depends on axioms: [propext, Classical.choice, Quot.sound]
```
（`dihV_obtuse_mono_p21` 的 `sorryAx` 来自其调用的 Section G 两条既有 sorry 定理 `dihV_obtuse_mono_a/b_p21`；HEAD 基线逐字相同，非回归。）

## 6. 复现与纪律

- 探针：`LEAN_PATH="/tmp/sf108-w1/lib:$LP" nice -n 19 lean /tmp/sf108-w1/probe/ProbeSF108.lean`（基线把 `lib` 换成 `libbase`）。
- patch 验证：主仓 `git apply --check` PASS；另在 scratch git 树 apply 后与 shadow 文件 `cmp` = IDENTICAL。
- 本车道零 `lake build` / `auto_gate.sh` / 地图仪器；零 apply 到主仓、零 commit；主仓 `git status --porcelain` = 0 行；主仓 `.lake` LA21 olean 大小/mtime 保持 5,863,520 / 04:23:51（Lean `-o` 走新 inode，未穿透 hardlink，见 Evidence §1）。
- **UNRESOLVED：无。** 唯一需编排者知悉的偏差：证明体不是字面“一行不改”，而是按工单允许的“证明组织方式”做了上述 29 个同构换型点；所有数学内容、界、hypotheses、∀ 顺序逐字保留，`sorry` 面零变化。
- 预算：工具调用约 40 次，墙钟约 25 分钟（上限 120 / 3h）；并发峰值 1。
