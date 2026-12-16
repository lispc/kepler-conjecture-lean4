# DELIVERY — lkgrqui-planemiss5-w3 (2026-10-29)

车道目标：终章 `pmPlaneCrowding_p35`（TECOXBMv2 锥终端唯一残根）。**结论：
未全闭（残根保留；唯一缺口 = (A) 缠绕提升，按任务书「(A) 实估 >500 行停步
交定尺」规则交付 6 个新闭件 ladder + 定尺输入）**。基线 /tmp/LA35_stack17.lean
（8,831 ln / 5 sorry 位）；草案 `drafts/LocalAuto35.lean`（9,153 ln / 5 sorry
位，零新增 sorry，陈述冻结逐字）；**全文件直译 exit 0 一次**（drafts 含
axcheck 版 → probes/pm5_full1.log，0 error）；kit 单一 hunk 纯插入（基线
:3255 azimPlanePlace_p35 之后）apply-check PASS + roundtrip cmp 逐字节一致 +
reverse-check PASS；基线副本 cmp 一致。

## ① (A) 闭合度

- **(A) 缠绕提升 — 未闭。** 本车道完成定尺级前提核算（PLAN.md 全文）：
  扇合取清单、azim 语义（**关键发现：`azim` 的 collinear 分支使
  「α = 0 ⟺ 轴线 ∪ 面内 b-正侧」——面内点 α ∈ {0, π}，π ⟺ b-坐标 < 0**）、
  C1–C4 → (s,t)-坐标翻译表、以及可行性手算（k = 5、θ_j < π、四连 P-弧分支
  的矛盾来自 annulus 半径 2 与 c–e–d 链 chord ≤ cstab 的度量挤压；k = 6 三弧
  覆盖 ⟹ 平面退化 ⟹ θ = 0 矛盾）。**传播二分只给「P 无孤立点」，
  每个分支需要独立挤压** ⟹ α 严格单调 + 平展情形 + 四角 × k ∈ {4,5,6}
  度量端实估 600–1000 行 > 500 停步线。
- **交付 (A) 分件 ladder（6 件全闭，全部 conditional、`_p35` 新名）**：
  1. `pmPlaneCoordUnique_p35` / `pmPlaneCoordZero_p35`：面内坐标唯一性 /
     零组合消去（独立性代数）。
  2. **`pmAzimPlanePos_p35`（A1）**：面内正侧 t ≥ 0 ⟹ `azim 0 a b x = 0`
     （α-符号翻译表正侧，任务书②）。
  3. **`pmAzimPlaneNeg_p35`（A2）**：面内负侧 t < 0 ⟹ `azim = π`
     （α-符号翻译表负侧；内部以 CoordUnique 排除 0）。
  4. **`pmTwoFaceCone_p35`（A3）**：双面锥打包——全环 ∈ {cross(vv i, vv i+1)· ≥ 0}
     ∩ {cross(vv (i+k-1), vv i)· ≥ 0}（扇条件的凸锥形式；相邻镖面 = 扇两腰，
     后一面 = dart (i+k-1) 的 pmCrossGeDart + 周期性）。
  5. **`pmPlaneAzim0OfLtPi_p35`（A4）**：θ_j < π 时面内环点 α = 0（扇崩塌；
     θ < π 时 d = vv (j+k-1) ∉ P_j，θ = π 时 d ∈ P_j 且 t_d < 0）。
  6. **`pmAxisPairKill_p35`（A5）**：**C1 纯轴线角整角关闭**——两个不同环点
     同落镖轴线上：同射线由 pmNotSameRay_p35 杀（弦 |r₁−r₂| ≤ 2h0 − 2 =
     13/25 < 2 vs 对角 ≥ 2），对径由 dist ≥ ‖x‖ + ‖y‖ ≥ 4 > cstab 杀。
     这是 (A) 四角中可直接闭掉的子角。
  7. **`pmFlatRunNormal_p35`（A6）**：平展链刚性——两个独立面内向量的
     cross = ζ·cross(a,b)，ζ ≠ 0（ζ 的定向符号下一车道由双面锥读出；
     A3+ζ>0 ⟹ 连续面内镖面同向 ⟹ 弧结构簿记的地基）。
- `pmPlaneCrowding_p35` 体：原样保留（陈述冻结逐字，sorry 位 :3092）。

## ② `#print axioms` 实测（probes/pm5_full1.log，全文件直译 exit 0）

| 件 | axioms |
|---|---|
| **pmAzimPlanePos / pmAzimPlaneNeg / pmTwoFaceCone / pmPlaneAzim0OfLtPi / pmAxisPairKill / pmFlatRunNormal / pmPlaneCoordUnique / pmPlaneCoordZero** | **[propext, choice, Quot.sound] 全标准三（实测）** |
| pmPlaneCrowding_p35 | [propext, sorryAx, choice, Quot.sound]（唯一残根，未触碰） |
| TECOXBMv2_p35 / sectorTriPlaneMiss_p35 | [propext, sorryAx, choice, Quot.sound]（根链不变，终端根仍 = pmPlaneCrowding） |
| pmDiag2Squeeze_p35（pm4 复测） | [propext, choice, Quot.sound]（不变） |

全文件 sorry 位 **5 → 5**（裸 sorry 行实测）：:3092（`pmPlaneCrowding_p35`，
唯一残根）、:5564（`EJRCFJD_p35`）、:7409（`SUM_AZIM_EQ_ANGLE_EQ4_p35`）、
:7424（`CARD_FF_EQ_CARD_SLICE_FF_p35`）、:7438（`CARD_SLICE_FF_LE_3_p35`）
——后四者基线既有，逐一根具名核对。

## ③ 剩余与下一车道输入

唯一缺口 (A) 的定尺输入（本车道定案，比 pm4 更细）：
1. **θ < π 情形已半自动**：A4 崩塌 α = 0 + A5 杀轴线对 ⟹ 剩余仅
   「面内正侧离轴双点」分支（u = s₁a + t₁b, w = s₂a + t₂b, t ≥ 0,
   至少一个 t > 0）。
2. **θ = π 情形**：C2/C3/C4 全部要 d ∈ P_j（t_d < 0）与 A1/A2 符号表 +
   A3/A6 定向簿记；{u,w} ⊆ {a, b, d} 候选后 hdiag 杀 (a,b)、(a,d)，
   剩 {b, d} 用 pmDiag2Squeeze_p35（x1 := a = vv j，需要边弦 ∈ [2, 2h0]：
   k = 6 由 isScsV39 计数 conjunct ncard = 0 直接给；k ∈ {4,5} 的坏边
   至多 6−k 条，需与扇条件联立）。
3. **关键未闭引理（α 单调或等价物）**：候选路线 = azimAddTriple_p35（:4161
   FAN-free 加法，本车道确认为正确链式工具，**不是** mono_sigma_fan）+
   unique_azim0_point_fan + wedgeSectorMem_p35 + A3 双面锥。
4. 计数端：`isScsV39` 的 `{i < k | 2·h0 < b i (i+1) ∨ 2 < a i (i+1)}.ncard
   + k ≤ 6`（LocalAuto1:377）是 (B) 度量端的正确入口；本车道手算验证
   pm4 反例（4-环）正是被它杀掉（4 坏边 > 6 − 4）。

## ④ kit + apply-check + 闸 + commit 草案

- kit：`kit-planemiss5-incremental.diff`（332 ln，单一 hunk：基线 :3253
  上下文后**纯插入** 322 ln = 8 个 private 新件；规范化
  `--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/…`）。
- apply-check：一次性 git 仓 /tmp/applycheck_repo_pm5（基线 stack17 作
  LocalAuto35.lean）**PASS**；apply 后 roundtrip `cmp` 与草案**逐字节一致**；
  reverse-check **PASS**。
- 闸命令（编排者执行）：`cd lean && bash scripts/auto_gate.sh
  Kepler/Text/LocalAuto35.lean TECOXBMv2_p35`
- commit 草案：`pmPlaneCrowding_p35 ladder rungs A-core: in-plane azimuth
  sign bridge (pmAzimPlanePos/Neg_p35) + double-face cone packaging
  (pmTwoFaceCone_p35) + below-pi sector collapse (pmPlaneAzim0OfLtPi_p35) +
  axis-line pair kill (pmAxisPairKill_p35) + flat-run normal parallelism
  (pmFlatRunNormal_p35) + plane coordinate uniqueness, all standard-three;
  residual unchanged (lane lkgrqui-planemiss5-w3)`

## ⑤ 纪律

- 主仓 tracked 文件零改动；`git status --short` 原文：`??
  lean/Kepler/A2QITNPEAGlue.lean`（唯一 untracked，未触碰）；`git diff
  --stat` 空；未跑 lake、未触 lean/.lake/（探针只读
  LEAN_PATH=$(cat /tmp/leanpath.txt)）；无 worktree/symlink；driver/watch
  进程未碰。
- 探针单进程串行：probe1_pm5（头部 3,255 ln + 8 件，6 次迭代编译）→
  pm5_full1（全文件 run 1, exit 0）。**全文件直译共 1 次（≤2 限额内）**。
- 草案零新增 sorry/admit/native_decide（新件区 0 命中实测；裸 sorry 行
  5 处全数基线既有）；陈述冻结逐字（diff 纯插入单一 hunk，上下文行零
  改动）；禁 `open Classical` 未违反；case split 全走 rcases/by_cases/
  omega/linarith/nlinarith/field_simp/module。
- 调用数/墙钟/token：见编排者计量（本车道 ≈50 次调用 / 墙钟 ≈2.0h，
  含 1 次全文件编译 ≈10 min 与 6 次 probe 迭代）。
