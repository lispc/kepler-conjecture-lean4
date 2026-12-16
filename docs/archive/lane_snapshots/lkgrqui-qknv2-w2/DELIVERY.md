# DELIVERY — lkgrqui-qknv2-w2（施工图 C3③a：V/E/F trio + QKNVMLB2_p35）

基线主仓 HEAD `cde2138d`；kit：`kit-c3a-qknv2.diff`（633 行 / 6 hunks）。
补丁版全文副本：`/tmp/LA35_c3a.lean`（1849 行）。

## ① 逐件/逐步状态表

**trio（LA35 :543-598 区；HOL QKNVMLB.hl:4180-4838）**

| 件 | LA35 位（补丁后） | HOL 锚 | exit | axiom 面 | 残根 |
|---|---|---|---|---|---|
| TRIO_V_OF_FACE_p35（新，V 的集合代数层） | :543 前 | 4290-4406 EXTENSION 尾 | 0 | `[propext, Classical.choice, Quot.sound]` **净** | 无 |
| TRIO_E_OF_FACE_p35（新，E 的集合代数层） | :543 前 | 4406-4622 EXTENSION 尾 | 0 | 标准三 **净** | 无 |
| V_PRIME_EQ_V_vv_p35（冻结陈述逐字，填体） | 区内 | 4290-4406 | 0 | `[propext, sorryAx, Classical.choice, Quot.sound]` | sorryAx **恰经 F_PRIME_EQ_F_vv_p35 单根**（对照法：同式取 hF 为假设即净） |
| E_PRIME_EQ_E_vv_p35（同上） | 区内 | 4406-4622 | 0 | 同上 | 同上（F 单根） |
| F_PRIME_EQ_F_vv_p35（根，**不闭**） | 移至 V 前 | 4622-4838 | — | sorryAx | 需 Nkezbfc.COMPATIBLE_BW_TWO_LEMMAS + Local_lemmas1.PROVE_THE_SLICE_ASSUMPTION 的 LA35 可达重证；两者现居 LocalAuto2-importing 世界（LA9:103 import LA2；LA35 import 面 {Polytope,LA1,LA3,LA4,LA23,PackingAuto2} 与 LA2 冲突 atn2PA18）→ **桥接波车道**，估 ≈600-900 行 |

关键结构发现：三件 20 条假设逐一相同；V/E 结论是 F 结论（面 = k'-窗 dart 集）
的纯集合代数推论（E 的 E'-成员分循环边支 hE + 对角边支 W_EW_K_SCS_ADD_P_p35）。
**trio 3 根 → F 单根**。

**QKNVMLB2 步进节（LA35 :873 前；HOL :5522-7735）**

| step | 件 | HOL 锚 | exit | axiom 面 |
|---|---|---|---|---|
| 01 | QKNVMLB2_step01_dsv_p35（+step01_notEar） | 5590-5600 | 0 | 标准三 |
| 02 | QKNVMLB2_step02_cornerSplit_p35 | 5650-5724 (SUM_INCL_EXCL) | 0 | 标准三 |
| 03 | QKNVMLB2_step03_p35（J-项非负） | 5923-5980 (SUM_POS_LE) | 0 | 标准三 |
| 04 | QKNVMLB2_step04_corner_p35（半片角旗 = mkj + 角 b = bm p q） | 5898-5917+6289 | 0 | 标准三 |
| 05 | QKNVMLB2_step05_reindex_p35（内 J-和换底到 s-框） | 5725-5830 (SUM_EQ_GENERAL) | 0 | 标准三 |
| 06 | **QKNVMLB2_step06_mkjFalse_p35（mkj=false 支总装 = 真实分支定理）** | 5600-6135 | 0 | **标准三净** |
| — | （开口）q2g step07_mkjTrue + q2h 装配体 | 6135-7735 | — | 见 PLAN.md §7（陈述 + 输入链 + 估行 500-700） |

private setSum 五件（congr/nonneg/union/GeUnion2/singleton）为 HOL SUM_* 库的
Lean 渲染，全部本车道证明、`private`、零 sorry。

## ② 根集收敛影响账（probes/probe_wiring.log 实测，import 补丁版模块）

```
V_PRIME_EQ_V_vv_p35      : [propext, sorryAx, Classical.choice, Quot.sound]  -- sorryAx = F 单根（原：自身 sorry 根）
E_PRIME_EQ_E_vv_p35      : 同上
F_PRIME_EQ_F_vv_p35      : [propext, sorryAx, ...]                            -- 不变（开口根，已具名化）
TRIO_V/E_OF_FACE_p35     : [propext, Classical.choice, Quot.sound]            -- 新净件 ×2
QKNVMLB2_step01..06      : [propext, Classical.choice, Quot.sound]            -- 新净件 ×6（step06 = QKNVMLB2 的真实分支定理）
QKNVMLB2_p35             : [propext, sorryAx, ...]                            -- 面不变（:887 sorry 保留），债形收窄：mkj=false 支已闭，余 mkj=true 支（q2g）+ 装配（q2h）
QKNVMLB3_LE4/Eq4/p35、QKNVMLB1_p35、SCS_HALF_SLICE_IS_A_SCS_p35：
                          面与 engine-w1 probe3 基线逐一相同，无回归。
```

m1asm B 批出口影响：`QKNVMLB2_discharged` 根（LA35:878 区）仍在，闭 q2g+q2h 后
随装配体自愈；E3 债图 13 根中本车道消形 2 根（V_PRIME/E_PRIME 独立根收敛进
F 单根）+ QKNVMLB2 债体减半（6/13 支路已净）。

## ③ 剩余工作量与下一车道输入

1. **q2g（QKNVMLB2 mkj=true 支）**：陈述冻结草案 + 输入链 + HOL 行锚已写入
   PLAN.md §7（ear 半 d=0.11、bm p q=cstab 链、SCS_J_DIAG_EQ、k=4 角支不可直引
   DIST_DIAG_LE_CSTAB_p35——冻结陈述无 hj）。估 500-700 行。
2. **q2h（:887 装配体）**：旗↔mkj 桥（hsl 第一合取项 vs hs'，≈20-30 行）+
   `Classical.em` 双支装配（step06 已可直接用）。依赖 q2g。
3. **F_PRIME 桥接波**：COMPATIBLE_BW_TWO_LEMMAS + PROVE_THE_SLICE_ASSUMPTION 的
   `_p3`/`IsHypE_p35` 世界重证（现为 sorried 且 LA35 不可达）；闭后 V/E 自动
   标准三（TRIO_V/E_OF_FACE 已就位）。估 600-900 行，独立车道。
4. E3 其余（③b SUM_AZIM 对/V_SLICE/CARD_FF 对；③c/d LE4/Eq4）不受本车道影响。

## ④ kit 路径 + 闸命令 + commit message

- kit：`~/c17_backup/lane_snapshots/lkgrqui-qknv2-w2/kit-c3a-qknv2.diff`
  （`git apply --check` 在主仓通过；apply 后与 /tmp/LA35_c3a.lean 字节一致）。
- 复核命令（禁 lake）：
  `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean /tmp/LA35_c3a.lean`
  （exit 0；另有 /tmp/Kepler 补丁版 olean 阴影树 + probes/probe_wiring.lean 可复跑 axiom 面）
- 闸：`cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean QKNVMLB2_p35`
- commit message 草案：
  ```
  lkgrqui-qknv2-w2 (C3③a): trio 根收敛 3→1 (V/E real-form 填体=面描述的集合代数
  推论, sorryAx 恰经 F_PRIME 单根; TRIO_V/E_OF_FACE 净) + QKNVMLB2 step 节
  (setSum 库×5 + step01-06 全净标准三; mkj=false 支总装 QKNVMLB2_step06_
  mkjFalse_p35 真实分支定理净); F_PRIME 块移至 V 前 (Lean 禁前向引用, 源序
  F/V/E); 残根具名: F_PRIME (Nkezbfc 桥不可达, 桥接波) + QKNVMLB2 mkj=true
  支+装配 (PLAN §7); :887 sorry 保留; sorry 22→20 (Δ−2)

## ⑤ 纪律披露

- **token/时间量级**：主会话约 28 万 token 上下文级；lean 直调探针 ~20 次
  （每次 1-4 分钟，全部 nice -n 19 串行，无并行探针）。
- **禁区**：零 `lake` 子命令；未触 `lean/.lake/`；未触 A2 构建锁与相关进程；
  零 worktree/symlink 进主仓（/tmp/Kepler 为 olean 阴影树，建于 /tmp，不涉主仓）。
- **主仓 tracked 零改动**：`git status --short` 原文（终检）：
  ```
  ?? lean/Kepler/A2QITNPEAGlue.lean
  ```
- **重排披露**：F_PRIME_EQ_F_vv_p35 定理块整体移至 V_PRIME 之前（Lean 禁前向
  引用；V/E 经 F 闭合的唯一方式）。仅动 trio 区（:543-598）内部行，与兄弟车道
  ffbf-w2 的 :238-303 区、SF-64/65/66 W2/W3 排队区零交集；hunk 上下文唯一，
  `git apply --check` 实测通过。
- **sorry 口径**：LA35 `  sorry` 体 22 → 20（Δ=−2；brief 预算全闭 −4 未达：
  F_PRIME 与 QKNVMLB2 :887 按计划保留为具名开口根）。草案文件零
  sorry/admit/native_decide；`#print axioms` 全部 namespace 外/全名；未 open
  Classical（drafts 内 `open Classical` 为 LA35 同款文件级 open，case split 用
  by_cases/Classical.em 等价形，与先例一致）。
- QKNVMLB RULING 2026-09-21 IV 索引约定未动；三件 + QKNVMLB2 陈述逐字冻结
  （草案中 `_BODY`/新名与 `import Kepler.Text.LocalAuto35` 共存）。
- **陈述冻结实测**：V/E/F_PRIME + QKNVMLB2 + QKNVMLB3_LE4/Eq4 六件
  `theorem … : = by` 头逐字节比对补丁前后 UNCHANGED（python 脚本比对，见
  PROGRESS 末条）。
