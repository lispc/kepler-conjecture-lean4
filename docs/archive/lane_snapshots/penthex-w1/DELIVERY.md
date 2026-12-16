# penthex-w1 交付（2026-11-13 晚）

车道：`penthex-w1`（主线程 pent_hex 塔清偿战役的接续车道）。
基线：主仓 HEAD `18fd4e33`（含主线程 83f026e4 + 255e44a8 两笔）。
工作区：`/tmp/penthex-w1/b/LocalAuto19.lean`（从 HEAD 复制加工）；主仓 tracked 文件零改动（装池用原位 copy-compile-restore，已 git status 核验）。

## 总览

| 件 | 状态 | 探针 |
|---|---|---|
| ① `flat_term2_126_x_eval_p19` + `delta_126_x_2h0_le_d_p19` + `lemma_5546286427_p19`（3 sorry 一簇，patch-1） | **已清** | 三件均恰 = [propext, Classical.choice, Quot.sound] ✓ |
| ③ `taud_mu_clauses_p19`（patch-2） | **已清** | 恰 = [propext, Classical.choice, Quot.sound] ✓ |
| ② `OWZLKVY4_p19` | **BLOCKED**（HOL 蓝本路线依赖未移植 tau_x 锚定桩，见 §3） | 仍带 sorryAx（存量体） |
| ④ `taud_minimizer_terminal_hex_cases_p19` | **BLOCKED**（传递依赖 ② + 两个导数 sorry，见 §3） | 仍带 sorryAx（存量体） |
| ⑤ `terminal_hex_234_reduction_p19` | **BLOCKED**（传递依赖 ④；③ 已由本车道清掉，断点只剩 ②/④ 链） | 仍带 sorryAx（存量体）；一净则 126/135 连坐自动转净 |

## 1. 件①：lemma_5546286427 塔基簇（3 sorry，patch-1）

HOL 蓝本：pent_hex.hl:1469（flat_term2_126_x_eval）/ :1517（delta_126_x_2h0_le_d）/ :1575-1610（lemma_5546286427）。

修法要点：
- `flat_term2_126_x_eval_p19`：直投主线程已净的 `edge2_flatD_x1_delta_lemma3_p19`（registry "3078028960"），得 `edge2FlatDX1_p19 d (y1²)(y2²)(y6²) 4 4 = z*z`；`simp only [yOfX, flatTerm2_126x_p19]` 展开 + `Real.sqrt_mul_self` 收口。**不需要 DB**。
- `delta_126_x_2h0_le_d_p19`：Cayley 置换 `deltaX (y1²)(y2²)((2h0)²) 4 4 (y6²) = deltaX ((2h0)²)(y1²)(y2²)(y6²) 4 4` 用 `unfold deltaX; ring` 内联（**注意**：`deltaX_perm_p19` 声明在本件之后，前向引用不可行——这是本件唯一的坑）；再直投已净的 `delta_mono_p19`（槽位 z1:=2h0, y1:=z1）。**不需要 DB**。
- `lemma_5546286427_p19`：registry `h "5546286427"` 提取（析取二支）：支一直投 `flat_term2_126_x_eval_p19`（t11↔p19 工具 defeq 桥接一行 `have h1' : … := h1` 完成）；支二直投 `delta_126_x_2h0_le_d_p19` 得 `≤ 0` 与支二的 `> 0` linarith 矛盾。

机械雷区实录（本轮实际踩到）：
1. `rw [show (2:ℝ)*2 = 4 …]` 对两个**句法相同**的 `2*2` 实例一次全替换，列表里写第二个 show 会报 pattern not found——只写一个。
2. `2 ≤ 2` 用 `le_refl _`，不能写 `rfl`（那是 `=`）。
3. `c7.2 : z1 ≤ 2.52` 转 `z1 ≤ 2*h0`：对**目标** `rw [h0_num_p19.2.1]`（把 `2*h0` 改写成 `2.52`），方向易写反。
4. 注册表 conjunct 的 `let d := 0` 在 `rcases` 时自动 zeta 归约，不需要 `simp only []`（写了会 "made no progress"）。

## 2. 件③：taud_mu_clauses_p19（patch-2）

HOL 蓝本：pent_hex.hl:2924-2978。三个子句全部**纯分析**，kit 全在库：
- 子句1（d∈[0,16] → -sol0 ≤ taud）：`taud_ge_flat_term_p19`（LA19，已净）+ `flat_term_2_p19`。
- 子句2（d∈[16,100] → mu·(1/14(d-16)+4) - sol0 ≤ taud）：`sqrt_secant_approx_p19`（x1=16, x2=100）给出 `1/14(d-16)+4 ≤ sqrt d`，乘 `muY_p19 2 y2 y3 ≥ 0`（unfold + linarith），`Real.sqrt_eq_iff_mul_self_eq` 算 sqrt16=4 / sqrt100=10。
- 子句3（100 ≤ d → mu·sqrt d - sol0 ≤ taud）：展开 taud + flat_term_2 后两侧恒等，linarith。

## 3. 件②④⑤：BLOCKED 链分析（探针前判定，留给下一条车道/主线程）

### ② OWZLKVY4_p19 —— HOL 路线被 tau_x 锚定桩卡死
HOL 蓝本（pent_hex.hl:216-287）分两叉：
- delta ≥ 80 支：registry "2314572187"（`taum > yOfX taudX_t11 ∨ delta < 80`）+ `Functional_equation.taud_x_taud`。**Lean 树无 `taud_x_taud` 孪生**（rg 全树零命中）。
- delta < 80 支：`Terminal.taum_taum_x`（LA38:378，**sorry**，BLOCKED 于 `taumXP38` 桩）+ `tau_x_tau_residual_x_general`（LA19:433 / LA38:3244，**sorry**，NEEDS tau_x kit）+ registry "7796879304"。

关键事实：LA19 的 `taumX_p19 := fun _ => 0`、`tauResidualX_p19 := fun _ => 0` 是 EXTERNAL-ANCHOR 桩（真身在未移植的 nonlin_def.hl tau_x kit）。在该桩下 `tau_x_tau_residual_x_general_p19` 的陈述**为假**（LHS ≡ 0，RHS = flatTermX ≠ 0），不可能证出；而 `taud ≤ taum` 在本盒（y5=y6=2、y4∈[cstab,3.915]、delta<80）**没有任何 registry 下界把手**（109 条目全查过，仅此盒只有 "2314572187" 一条且 delta<80 支为空析取）。绕过桩直接对 SphereKit 的 dih 公式证非线性下界 = 研究级新证，§2 禁造边。⇒ **判 BLOCKED**，等 tau_x kit 移植（或 SF 级重述）。

### ④ taud_minimizer_terminal_hex_cases_p19 —— 双 blockage
HOL 蓝本（pent_hex.hl:2288-2349）依赖：
1. `taud_minimizer_p19`（已净 ✓）；
2. `taud_minimizer_cases_p19`（:822，sorry）← `SECOND_DERIVATIVE_TEST_p19`（:741，sorry，一维二阶导数检验，Mathlib 可证、est 60-100 行）+ `deriv_form_taud_D2_p19`（:617，sorry，D1num/sqrt(delta) 的二阶链式计算，est 150-250 行、D3 已净可作模板）；
3. `OWZLKVY4_p19`（②，BLOCKED）——在 z1=2h0 支与 registry "6877738680" 支各用一次，**两处的用法都是从 `taum y1 < 0` 推出矛盾，不可回避**；
4. registry "6877738680" / "9692636487"（✓ 都在 LocalAuto1）+ `taud_2h0_p19`（✓ 已净）。

⇒ 即使清掉两个导数 sorry，④ 仍被 ② 卡死。

### ⑤ terminal_hex_234_reduction_p19 —— 断点只剩 ②/④
HOL 蓝本（pent_hex.hl:2981-3066，~55 行真解析证明）依赖：`taud_minimizer_terminal_hex_cases`（④）+ `OWZLKVY4`（②）+ `taud_mu_clauses`（**本车道已清 ✓**）+ `taud_ge_flat_term_p19`（✓）+ `edge2_flatD_x1_delta_lemma3_p19`（✓）+ `delta_mono_p19`（✓）+ `delta_2_nn_p19`（✓）。⇒ ②④ 一通，⑤ 是纯机械装配（~60-80 行 Lean），且 ⑤ 一净 126/135（已在库、直消费 234）连坐自动转净。

## 4. 证据文件

- 直编 RC=0 全量日志：`logs/compile_RC0.log`（= compile3_full.log；0 error；22 条存量 sorry 警告无一落在本车道四件：警告行 330 433 447 617 741 822 835 1181 1216 1277 1288 1299 1310 1321 1332 1342 1353 1364 1387 1631 1638 1749，本车道四件在 1162/1190/1227/1701 起，均不在列）
- 探针原始输出（PROBE_RC=0）：`logs/probe_clean.log`

```
'Kepler.Text.flat_term2_126_x_eval_p19' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.delta_126_x_2h0_le_d_p19' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.lemma_5546286427_p19' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.taud_mu_clauses_p19' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.terminal_hex_234_reduction_p19' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.terminal_hex_126_reduction_p19' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.terminal_hex_135_reduction_p19' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.OWZLKVY4_p19' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.taud_minimizer_terminal_hex_cases_p19' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

- 装池/还原：`.lake` olean 装池探针后已还原（md5 回 ad68db291f562d2fa619c6362fab5535）；主仓 `git status` 全程 clean（原位 copy-compile-restore 一次命令完成）。
- patch：`patch-1.diff`（件① 3 sorry，+59/-3，git apply --check OK）+ `patch-2.diff`（件③ 1 sorry，+26/-1，须在 patch-1 后应用，串联 scratch 验证终态与 b/ 逐字节同）。

## 5. 剩余风险与下一步

- 件①③的 NEEDS-DB doc 注释头保留（与主线程 83f026e4/255e44a8 惯例一致——注释记录所消费 registry，仍有信息价值）。
- 下一车道优先级建议：1) `SECOND_DERIVATIVE_TEST_p19`（:741，一维二阶导数检验，Mathlib MVT 可证 est 60-100 行）；2) `deriv_form_taud_D2_p19`（:617，est 150-250 行，`derived_form_taud_D3_p19` :629 是现成模板）——两件一清，`taud_minimizer_cases_p19`/`taud_minimizer_terminal_pent_cases_p19` 随之可清；3) **tau_x kit 移植**（解锁 ② → ④ → ⑤ → 126/135 连坐全链，收益最大）；4) ⑤ 本体 ~60 行机械装配留到最后。
- 时间账：开场 19:33 → 交付定稿 ~20:05，净用时 ~30 分钟（ compile3 全绿），未触 3 轮止损线。
