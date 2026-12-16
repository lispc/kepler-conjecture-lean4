# DELIVERY — lane `jv23-w1`（LA29 续棒：JCYFMRP_V2 ∉-叉 + PROPERTIES_GENERIC 壳）

- 日期： 2026-11-12
- 车道： `jv23-w1`（工作区 `/tmp/jv23-w1/`；岛协议编译——主仓 tracked 与主仓 .lake **零写入**）
- 基线： 主仓 `90c8b9c2` 的 LA29；经核实 LA29 在 `90c8b9c2..ffc74162`（现行 HEAD）零变动，
  patch 对现行 HEAD 有效。任务前主仓曾有 defix 车道的未落账改动（LA16/LA20/LocalConcl），
  与本科文件不相交；该车道工作现已全部落库。
- 任务： JCYFMRP 波 LA29 续棒两件（均 cone 外资产）：
  1. `JCYFMRP_V2_p29` 的 ∉-scsM 叉真证（∈-叉不碰：TFITSKCv1-w1 活动边界）；
  2. `PROPERTIES_GENERIC` 声明壳（矩阵 row 11 注记，HOL NKEZBFC.hl:460）。

## 0. 结论（一句话）

**两件全部落地并真证：** ∉-叉 private 件与 PROPERTIES_GENERIC 壳的
`#print axioms` 均 = 标准三（零 sorryAx）；交付主本岛编译 **RC=0 / error 0**；
`JCYFMRP_V2_p29` 陈述逐字节冻结、sorry 净计数不变（5→5，∈ 叉保留）；patch 单文件
+72/−4，`git apply --check` 对现行 HEAD `ffc74162` **PASS**。∈-叉 sorry 等 TFITSKC 波。

SORRIED 口径：删除面 = 0 条。本 patch 为**纯新增 + V2 证明体部分填充**：
LA29 的 5 条 sorry 原样保留（V2 的 sorry 从"整定理"收缩为"∈ 叉分支"）。

## 1. patch 内容（`patch.diff`，1 文件 +72/−4）

唯一文件 `lean/Kepler/Text/LocalAuto29.lean`：

1. **+`private theorem jcyfmrp_v2_not_mem_p29`**：∉-scsM 叉真证（39 行）。
2. **`JCYFMRP_V2_p29` 证明体**：纯 `sorry` → `by_cases` 双叉（∈ 叉 `sorry` 保留，
   ∉ 叉调私件）。陈述行逐字节未动。
3. **+`theorem PROPERTIES_GENERIC_p29`**：两行推论壳（16 行含文档）。
4. 零 import 改动。

## 2. 证明路线

### 2.1 ∉-scsM 叉（HOL HIJQAHA.hl:3420 第二分支的 Lean 化）

HOL 该分支：`EXISTS_TAC i` 后用 `SCS_M_EQ_0`（CARD=0 情形）/ `SCS_M_EQ_1`（CARD=1，
singleton 情形）给出全边紧界。Lean 化时发现 **`SCS_M_EQ_0_p27` 带额外前提
`∀ i, s.a i (i+1) = 2`**（Lean 移植改 statement 时加的，V2 无此假设），直引不可行；
改走更短的等价路线（agent-0"此叉现在就能证"判词不变，仅 lemma 组合不同）：

- `hi : i % s.k ∉ scsM s` 直拆定义（`rw [scsM, Set.mem_setOf_eq]`）——`i % s.k < s.k`
  恒真，剩下就是残基处 `b ≤ 2*h0` 与 `a ≤ 2` 两界（by_contra + push_neg 收）；
- `SCS_A_2_p27 s hs (i % s.k)` 给 `2 ≤ a`，`le_antisymm` 合成 `a (i%k) (i%k+1) = 2`；
- transport 回边 `(i, i+1)`：`mod_add_c_p27`（`(i+1)%k = (i%k+1)%k`）+
  `Nat.mod_mod`（`i%k = i%k%k`）喂 `CHANGE_A/B_SCS_MOD_p28`（LA28，LA29 已 import），
  一次 rw 各完成 `s.f i (i+1) = s.f (i%k) (i%k+1)`；
- witness = `i`，dist 条件直接用假设。

### 2.2 PROPERTIES_GENERIC 壳（HOL NKEZBFC.hl:460）

HOL 两行：`u ∈ {v,w}` 拆 `u=v ∨ u=w`，分别 ASM_MESON 自
`PROPERTIES_GENERIC_LOCAL_FAN`。Lean：`u ∈ {v,w}` 由 rcases 定义级拆分（**本树无
`Set.mem_pair`**，包内探针实证；曾因此炸一轮），两叉各
`exact PROPERTIES_GENERIC_LOCAL_FAN_p9 hlf2 (fun _ _ => True.intro) hg2 v h2 u1 hu1 (Ne.symm huu1)`。
桥：`LocalFan→localFan_p2` 用 `localFan_p2.of_localFan_p3 (localFanEquiv_p35.mp h1)`
（LA27:1034 同款；`w5cA7_localFan_p2` 是 LA14 私件不可用）；`Generic→generic_p2`
同形定义，lambda 直通（`_rw_ at huu1 ⊢` 避 subst 方向歧义）。

## 3. 验证矩阵

| 项 | 结果 |
|---|---|
| 交付主本岛编译（=patch 字节） | RC=0 / **error 0**（logs/compile_island_plain.log） |
| probe 变体（+3 行 #print axioms） | RC=0 / error 0；两遍 olean md5 一致 `88c1ef66…` |
| `#print axioms PROPERTIES_GENERIC_p29` | **标准三** |
| `#print axioms jcyfmrp_v2_not_mem_p29` | **标准三** |
| `#print axioms JCYFMRP_V2_p29` | 标准三 + `sorryAx`（恰 = ∈ 叉保留，预期） |
| SIG/SORRY/DEF 面 | +2/0、5→5、0——删除面恰 0（SORRIED 口径 0） |
| V2 陈述冻结 | 基线 vs patch 逐字节相等（STATEMENT_FROZEN） |
| `git apply --check`（净 worktree @ffc74162） | **PASS**（+72/−4，单文件） |
| 主仓零改动 | `git status` 净；LA29 md5 = 基线 |

（逐项命令见 Evidence.md；全部编译前 pressure = 1。）

## 4. 与 w2 检查点判词的差异说明

- w2 建议 ∉ 叉走 `SCS_M_EQ_0_p27 + SCS_A_2_p27`；实测 `SCS_M_EQ_0_p27` 的 Lean 陈述
  带 V2 没有的额外前提（见 §2.1），不可直引。改直拆 `scsM` + `SCS_A_2_p27` +
  `CHANGE_A/B_SCS_MOD_p28` 路线，更短且完全在既有闭包。判词"此叉现在就能证"成立。
- ∈ 叉维持 w2 判词：需 `SCS_M_EQ_1_p27`（在）+ `TFITSKC_p27`（不在，TFITSKCv1-w1
  活动边界），本车道按任务边界不碰；V2 的 sorry 因此保留在 ∈ 叉，sorryAx 面经 V3
  注下游的现状不变。

## 5. 施工勘误（本轮 grind 实录，供后续车道避坑）

1. **`Set.mem_pair` 本树不存在**（Mathlib v4.32.2 包内零命中）——`u ∈ {v,w}` 分解
   用 rcases 定义级拆（insert/singleton 即 `∨`），或 `Set.mem_insert_iff` +
   `Set.mem_singleton_iff` 自搭。
2. **`#print axioms` 探针必须位于 `end Kepler.Text` 之前**——文件尾（命名空间外）
   全报 unknownIdentifier；private 件只能同文件内探（跨模块不可见）。
3. **岛协议最小配方**（pit 9 修正版）：岛 = lake env LEAN_PATH **全部 entry**（含
   toolchain lib/lean）顶层 symlink + `Kepler/` 逐文件 farm；`env LEAN_PATH=<岛>
   lean -R . Kepler/Text/<F>.lean -o <岛>/Kepler/Text/<F>.olean`。漏 toolchain 会
   以 `object file '<岛>/Init/Prelude.olean' does not exist` 秒败。
4. `.lake` 多车道在飞瞬态：开工期 LA35/LkgrquiKernel/LocalAnchors/LA21/LA24/PackingAuto1
   olean 齐缺属正常 churn；源干净的缺件可自行 `-o` 补建（基线内容，披露即可）。
5. 本轮曾违反"主仓 tracked 零改动"（把 patched 源 cp 进主仓直编），被编排者纠正并
   落账（续1027）；正确姿势 = 本 DELIVERY 的岛协议。**主仓与 .lake 自岛协议起零写入。**

## 6. 产物清单

- `patch.diff`（+72/−4，apply-check PASS @ffc74162）
- `DELIVERY.md` / `Evidence.md` / `MILESTONES.md`
- `logs/`：compile_island_plain.log（交付主本 RC=0/error 0）、compile_island_p3.log
  （probe 变体 + 三行 axioms 输出）、compile_p1/p2.log 与 driver.log（纠偏前的
  主仓直编尝试全记录）、baseline_md5.txt、LocalAuto29_patched_final.lean.txt
- 工作区 `/tmp/jv23-w1/`：island/（shadow farm）、src/ src_plain/、driver.sh、
  backup_LocalAuto29.{lean,olean}、probe_axioms_tail.lean
