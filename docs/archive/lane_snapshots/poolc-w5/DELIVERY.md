# DELIVERY — lane poolc-w5 (2026-10-27, 基线 6a8519e8)

文件: `lean/Kepler/Text/PackingAuto25.lean`（交付全文 = 本目录
`PackingAuto25.lean`，MD5 见 `MD5SUMS`，与工作区 `/tmp/poolc-w5/repo` 一致；
起点字节 = w4 交付版 b6e43b99）

diff（相对 w4 交付字节）: +205 / −2（−2 = 2 行裸 `sorry`：g_qxd + gaz9；
零结构行删除，陈述冻结——两枚被替换桩的 `theorem NAME … := by` 签名逐字未动）

文件级 sorry: 65 → 63（`grep -c sorry`；def 桩 `ox3q1hP25`/`beta_bumpA_yP25`
与 library 桩 GG_MCELL_GENERAL 等未动）

新增私件: 1 枚 `p25w5_bump_mem`（bump 值域 0 ≤ bump ≤ 0.005 于
[hminus, hplus]；自身零残桩；证明全初等：平方差分解 + 值域 div_le_one，
左端由 2h0 − hplus = 1.1946 < 1.2 ≤ hminus（mi_hminus_prop）供给）

## 逐枚闭合清单（2 枚 TSV e2e 直源，锥预期 −2）

| # | 定理 | 证法一句话 |
|---|---|---|
| 1 | `real_model_g_qxd` | **azim > 2.3 强假设逐支剥（三 BIXPCGW 灭分支 + 一主案，全无 eta 风险）**：① y4 ≤ 2hplus 支被 `proj_bank_BIXPCGW1738910218a2`（盒 [2hmin,2hplus]×[2,√8]²×[2,2hplus]×[2,√8]² 无条件 dihY < 2.3）反驳（c_4_azim_mcell_dih_y 楔角桥）⟹ 2hplus < y4；② 四侧非小支各被 `proj_bank_BIXPCGW7080972881a2`（盒 y2∈[2hmin,√8] 无条件 dihY < 2.3）反驳，其中 y2 直源、y3 经 23-换位实例化于 (y1,y3,y2,y4,y6,y5)、y6 经 26-换位、y5 经 26∘23 复合实例化于 (y1,y5,y6,y4,y2,y3)，换位均用已入库 `p25w4_dihY_sym23/sym26` 运回原序；③ 余下四小 + y4 超临界 ⟹ wtcount = 1 非-beta 塌缩（GG_MCELL_NONBETA + `rw [if_pos hcey, if_neg ×5]`）gg = gamma4fgcyP25/1 + `proj_bank_BIXPCGW7274157868a`（四小 + y4∈[2hplus,√8] 盒：gamma > 0.0057 ∨ dihY < 2.3，后者被 2.3 < azim 反驳）+ rfl 桥 + norm_num + linarith |
| 2 | `real_model_gaz9` | **三 bank 联合（w4 方案落地，bump 界私件已证）**：beta 支（y4 临界）= GG_MCELL_BETA 塌缩 gg = gamma4fgcyP25/2 + bump(d01/2) − bump(d23/2) + `proj_bank_QITNPEA2134082733`（y4∈[2hmin,√8] 全程盒 gamma/2 + betaBumpLb − 0.213849 + 0.119482·dihY > 0，无 eta 逃逸）+ `p25w5_bump_mem` 值域 ⟹ bumpdiff ≥ −0.005 = betaBumpLb（d01/2 茎临界恒在域、d23/2 beta 支临界在域）+ linarith；y4 非临界支：五小被 hnot5 排除 ⟹ y4 超临界 ⟹ wtcount = 1 塌缩 gg = gamma/1；T := 0.213849 − 0.119482·dihY：T ≤ betaBumpLb 时 `proj_bank_QITNPEA9939613598`（gamma > 0.00457511 + 0.00609451·dihY，而 hT 给 dihY ≥ 1.83 ⟹ gamma > 0 > T，linarith 一发）；T > betaBumpLb 时 QITNPEA2134082733 给 gamma/2 > T − betaBumpLb ⟹ gamma > 2T + 0.01 > T（T > −0.005 ⟹ T ≥ −0.01）；rad2 逃逸全经 MCELL4_DOMAIN hrad2lt 反驳 |

闭源清单（2）: real_model_g_qxd, real_model_gaz9 —— 全部为 TSV
e2e-reachability-map.tsv 族 C 直源。**每闭一枚 = e2e 直源 −1，锥预期 −2**。

## 探针与终验

探针脚本 `probe_w5.lean`（本目录）对 `real_model_g_qxd` / `real_model_gaz9` /
`p25w5_bump_mem` 三名做 `#print axioms`，预期全为
`[propext, Classical.choice, Quot.sound]` 零 sorryAx。

锁状态实录：本波 A2 的 W6Align 链（Bulk → 闸阶段）自 22:44 起近乎全程持锁
（CPU 190+ 分钟，心跳正常；本车道四窗排队，未清锁、未强取；第一/二/四窗
排队满 1h 被获取超时或运行环境回收退出，**第三窗于 01:14-01:24 真实获锁**）。

**第三窗实录（真实验证信号）**：`lake build Kepler.Text.PackingAuto25` 在
本车道植入后的源字节上完整运行：sorry 警告清单覆盖 10418-11792（余 63 桩，
行号与植入后文件吻合）= **编译器贯穿到文件尾**；同时报
`error: Lean exited with code 1`（≥1 个 elaboration 错误；该窗日志经
`tail -25` 截断，错误正文丢失）。随即静态复查锁定最可疑点——gaz9 beta 支
`hb4` 的两个 `by linarith` 试图从 `criticalEdge y4`（def 包裹的合取）中取
线性事实，linarith 不透 def——已修复（`obtain ⟨hc4lo, hc4hi⟩ := hc4` 解构
后显式喂 `linarith [hc4lo]`/`[hc4hi]`，MD5 4ea87442…）。修复后源字节已同步
快照。**绿灯重编留给编排者闸跑**（APPLY.md 第 2/3 步现成；`.lake` 暖克隆
仅 PA25 本体重编，分钟级；若仍有残余错误，错误正文将以全量日志出现）。

本车道已完成、不依赖锁窗的审计：
1. 冻结审计：diff（vs w4 交付字节 b6e43b99）删除面 = 恰 2 行裸 `sorry`
   （g_qxd/gaz9 证明体位），零结构行删除，两枚定理签名逐字未动。
2. 禁词审计：新增行 `sorry`/`admit`/`native_decide` 扫描零命中
   （63 = 现文件 sorry 计数，全部为原有桩）。
3. bank 盒逐字核对：五张消费 bank（BIXPCGW1738910218a2 / 7080972881a2 /
   7274157868a / QITNPEA2134082733 / QITNPEA9939613598）的 12 参盒参数序
   与 PA21 :3637-3722 投影件签名逐一核对通过（见 PROGRESS 时间线 T0+60m）。

## 定级勘误与更新（对 w4 卡点地图的逐枚修订）

1. **`real_model_g_qxd` 闭合（w4 定级"可攻"成立且比 w4 预估更省）**：w4 预估
   "余 y4 临界子案需 QITNPEA 系剥案"——实际不需要：BIXPCGW1738910218a2 的
   全程盒（y4 ≤ 2hplus）无条件 dihY < 2.3 直接灭掉 y4 临界/亚临界全部支，
   azim > 2.3 假设把问题压到 y4 超临界 + 四小（BIXPCGW7274157868a 主案），
   不经过 beta 塌缩。
2. **`real_model_gaz9` 闭合（w4 定级"可攻（方案已侦察）"成立）**：w4 记的
   "需 bump-diff ≥ betaBumpLb 私件（bump 值域分析，未证）"已补——
   `p25w5_bump_mem`（bump = 0.005·(1 − (h−h0)²/(hplus−h0)²)，在
   [hminus,hplus] 值域 [0, 0.005]，关键常数 2h0 − hplus = 1.1946 < 1.2）。
   三 bank 联合覆盖：beta 支 2134082733，超临界支按 T ≤ / > betaBumpLb 分
   9939613598 / 2134082733，无缝。
3. **`real_model_gamma8b` 定级下调：bank 级缺口（w4 "可攻（下波首选）"过乐观）**。
   GLFVCVK4y4subcrit / y4crit / y4supercrit 三件的逃逸支
   `eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2` 在 gamma8/8b 的假设闭包内**不可驳**（两定理
   无 hl ≥ 1.34 型假设；CC_4_PROPS 无 eta 下界；leaf_rank 亦无——fhbv2 的
   eta 反驳用的是定理自带假设 `¬(hl < 1.34)`，gamma8/8b 没有对应物）。
   失守子案：y2（或 y6）临界且 y4 任意（Region I.b / III.b），恰是
   gamma8b 的主情形。gamma8 对称（26-swap 内 WLOG）同病。数值旁证：
   三角形 (2.65, 2, 2) 的外接半径 ≈ 1.335 < 1.34，eta 逃逸真实可达，
   非退化空盒。**需要 HOL 侧 GLFVCVK4y4 系的无 eta 变体（或在库新增
   "y2/y6 临界 + y3,y5 小"盒的 gamma/wt bank）后方可收割**。
   其余子案（y2/y6 超临界）已被 `bank_MKFKQWUhalfwt`（rad2 > 2 灭分支）
   覆盖——下波可直接复用本波 g_qxd 的 MCELL4_DOMAIN 盒构造。
4. **`real_model_ztg4` / GG_MCELL_GENERAL**：维持 w4 定级（中）。语句级链
   （`beta_bumpA_yP25` def 桩 :108 + `GG_MCELL_GENERAL` sorry 桩）未动，
   SF 提案见下。
5. **MCELL3 三胞 kit 系（3a/3b/cell23 系/txq/tew/pema/pemb/quqy 系/
   gamma10/gamma11/gr）**：维持 kit 闸定级。侦察补记：kit 底座桩
   `MCELL3_CRITICAL_WEIGHT` / `MCELL3_008` / `MCELL2_CRITICAL_WEIGHT1`
   （PA25 :10410/:10419/:10402 附近）全为裸 sorry；可复用真件 =
   `MCELL3_EDGE_EXPLICIT`（edgeX 三边显式）、`MCELL3_CONVEX_HULL`、
   `MCELL3_DOMAIN`、`HL_2`（hl [u,v] = dist/2，PA23 公开）。3a/3b
   （0 ≤ gamma·W）另需"三胞 gamma ≥ 0"型 bank（FHBVYXZb 的 gamma4+gamma3f
   和式是最近形态，但其盒为五小）——**建议下波把 MCELL3_CRITICAL_WEIGHT
   作为首个公共件红利目标**（MCELL3_EDGE_EXPLICIT + HL_2 + 八情形
   ncard 枚举即达，无需新 bank），再做 3a/3b。

## SF 提案（2 项，均语句级，未自行改动）

1. **`beta_bumpA_yP25`（PA25 :108 `noncomputable def … := sorry`）**：
   HOL 正本 `beta_bumpA_y`（merge_ineq.hl:2037-2056 `ineq_approxA_ztg4` 桥
   `&m * beta_bump_lb ≤ beta_bumpA_y`）语义 = 分段 bump 差
   （if 六重临界合取 then bump(y1/2) − bump(y4/2) else 0，与
   `p25w3_betaBumpV1_cc4` 的 if 条件同体）。落定后：
   `GG_MCELL_GENERAL`（:8721）按 w3 的塌缩链即闭，ztg4 的 w=2 非 beta
   0.005 缺口同步消失。**本车道未改**（零陈述变更铁律）。
2. **`beta_bumpA_y_sym23`（PA25 :10014 sorry）**：语句
   `beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 = beta_bumpA_yP25 y1 y3 y2 y4 y6 y5`
   本身良定（23-换位对称），待提案 1 落定后 `unfold` + 重写即闭，
   或随 GG_MCELL_GENERAL 链一并处理。

## 雷区与仪器（本波新增实录）

1. **`rcases h : e with pat` 与 `intro ⟨…, -⟩` 有语法风险**：`-` 丢弃模式在
   core `intro` 不保证可用；`rcases h : e` 语义绕。用两步
   `intro i hcase; obtain ⟨…⟩ := hcase` 与 `by_cases` 最稳。
2. **换位实例化 bank 后的 rewrite 方向**：bank 实例化在换位元组 (z1..z6)
   时，hbank 的 dihY 项是换位形；运回原序用 `rw [← sym 引理] at hbank`
   （把换位形重写回原形），方向写反 tactic 静默无进展（本波 hs3/hs6 初版
   即犯此错，复查期修正）。
3. **le_trans 参数序**：`2*hminus ≤ y4` 型"从超临界下界造全程盒下界"要
   `le_trans (2*hminus ≤ 2*hplus) (2*hplus ≤ y4)`，写反会静默统一出
   错类型（本波 gaz9 初版即犯，复查期修正）。
4. **bump 值域的左端点**：bump ≥ 0 在 [hminus, hplus] 不平凡——h0 = 1.26
   落在 hminus 的可能区间 (1.2, 1.3) 内部，|h − h0| ≤ hplus − h0 需要
   h ≥ 2h0 − hplus = 1.1946，由 mi_hminus_prop 的 1.2 ≤ hminus 供给。
   下波凡 bump 分析（ztg4/GG_MCELL_GENERAL 链）直接复用 `p25w5_bump_mem`。
5. **跨文件不可见 private**：w4 的 `p25w4_*` 是 private，scratch 文件
   import PA25 后不可见——scratch 预演需自带副本（本波 W5.scratch.lean
   的 p25w5t_* 即为此设）；终稿回 PA25 后改回真名，勿把副本留在交付。
6. **.lake 暖克隆新源**：本波 w4 的 .lake 已被 60min 清理制回收，改用主仓
   `lean/.lake`（A2 引导后 33G）APFS `cp -Rc` 44 秒完成；注意 .lake 在
   `lean/` 子目录（lakefile.toml 所在层），不在仓根。

## import 申报

无新增 import（p25w5_bump_mem 消费的 bump/h0/hplus/hminus/mi_hminus_prop
全在本文件既有 import 闭包；bank 投影件 proj_bank_BIXPCGW1738910218a2 /
7080972881a2 / 7274157868a / QITNPEA2134082733 / QITNPEA9939613598 与
c_4_azim_mcell_dih_y / GG_MCELL_BETA / GG_MCELL_NONBETA / MCELL4_DOMAIN
全为本文件已消费的 PA21/本文件公开件）。

## 交付清单（本目录）

- `PackingAuto25.lean`（终稿，MD5 见 MD5SUMS）
- `DELIVERY.md`（本文）
- `APPLY.md`（闸命令 + 探针脚本用法）
- `probe_w5.lean`（axioms 探针）
- `MD5SUMS` / `BASE_COMMIT.txt` / `PROGRESS.md` / `TASK.md`
- `W5.scratch.lean`（预演稿，含 p25w5t_* 临时副本，非交付源）
