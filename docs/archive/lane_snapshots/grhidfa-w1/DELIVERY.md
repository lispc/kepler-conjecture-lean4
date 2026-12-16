# DELIVERY — GRHIDFA W1（Lane BK 续波）：PA3 OXLZLEZ2 shared kit（28 行真证）

日期：2026-10-23。车道任务书：`docs/scouts/grhidfa-waves.md` §4 W1（17 项清单）+
`docs/scouts/grhidfa-dep-map.tsv`。前次运行在约 22 分钟处被并发上限中断，本波为其续波：
恢复 /tmp/p4pO 现场后修复 3 处红点/禁词，补齐收尾验收。

- 基线：/tmp/p4pO 克隆 HEAD `2104703e`（GRHIDFA 拆波测绘侦察入档，Lane BJ）；
  基线 PA3 md5 `427d3170efeb61124a07fa9042a99215` / 722 行。
- 主仓核对：开波时主仓 HEAD 已推进至 `46123716`（池C edge-first），但主仓 PA3 md5
  与基座逐字一致（PA3 无人动过）→ **无需 diff3 对齐/重定基线**。
- 交付：`lean/Kepler/Text/PackingAuto3.lean` md5 `898bae825ba60b45dbab653a41a2044b`
  / **1034 行**（+312/−0，纯追加；`git diff` 零删除行）。
- 零 git 操作；全程 lock_build 编译。

## 1. 件清单（28/28 真证；区块 :722-:1033，`end Kepler.Text` :1034 之前自有区块）

模块头 `/-! ## OXLZLEZ2: shared kit (OXLZLEZ2.hl:183-3451; GRHIDFA wave plan W1) -/`（:722）。
全部行带 HOL 锚 docstring；WAVES §4 十七项 → 28 行映射全对位（(2)/族×5/包装对扩行）：

| # (WAVES 项) | 件 | HOL 锚 | PA4 参考 | 证法摘要 |
|---|---|---|---|---|
| 1 | `p3g_QU_OR_QXY` | OXLZLEZ2.hl:183 | PA4:257 真证 | 双层 by_cases（4cell→qu）三支析取 |
| 2 | `p3g_QX_NN00` / `p3g_QY_NN00` | :1740 / :1745 | PA4:374/:380 | ∀i 包装，内部 `QX_NN`/`QY_NN`（PA3:546/:553） |
| 3 | `p3g_SUM_POS_LT_NUMSEG` | :193 | PA4:266 | `Finset.sum_pos` 一行式 + 存在项 ⟨m,…⟩ |
| 4 | `p3g_SUM_BETA` | :398 | PA4:273 | `rfl`（β-收缩定义等价） |
| 5 | `p3g_CC_4CELL_QUQX` | :1735 | PA4:362 | 定义展开 + by_cases |
| 6 | `p3g_NUMSEG_SET_VER` / `p3g_FINITE_INITIAL_SEG` / `p3g_FINITE_INITIAL_SEG2` | :1752 / :1758 / :1761 | PA4:390/:396 | ext+omega；`Finset.finite_toSet`；`Set.Finite.subset` |
| 7 | `p3g_CARD_MOD_NUMSEG` | :1768 | PA4:402 **sorried**（唯一无参考大件） | 见 §3，本波从零证 |
| 8 | `p3g_MOD_NUMSEG` | :1805 | PA4:406 | 直接 ext（PA4 同款），消费 cc_eps 界 |
| 9 | `p3g_THREE_MOD_CONSECUTIVES` / `p3g_MOD_PERIOD_BOUNDED` / `p3g_MOD_PERIOD_BOUNDED2` | :1255 / :1281 / :1293 | PA4:321/:336/:344 | `Nat.modEq_iff_dvd'` + `Nat.le_of_dvd` + omega（PA4 逐字照抄改名） |
| 10 | `p3g_MOD_INJ11` | :2803 | 无行 | MOD_INJ1 柯里化 |
| 11 | `p3g_PI_BOUNDS` | :2806 | 无行 | `3.14159 < Real.pi ∧ Real.pi < 3.1416`，norm_num |
| 12 | `p3g_periodic_mod1` | :3354 | 无行 | `periodic` Eq 版特例（PA3 periodic 定义等价替代 periodicPropP4 Iff） |
| 13 | `p3g_MOD_ADD_CANCEL` | :3373 | 无行 | `Nat.add_mod_right` |
| 14 | `p3g_LEAST_BOUND_CC_GG` | :3341 | PA4:548 | QU_OR_QXY 三支 + norm_num |
| 15 | `p3g_LITTLE_CC_GG3BB` / `p3g_LITTLE_CC_GG3AA` | :3361 / :3379 | PA4:559/:576 | 照抄改名；AA 版 periodic 移位 |
| 16 | `p3g_SUM_NUMSEG2` / `p3g_SUM_NUMSEG33` / `p3g_SUM_NUMSEG3` / `p3g_SUM_NUMSEG44` / `p3g_SUM_NUMSEG4` | :3431 / :3434 / :3438 / :3442 / :3445 | 无行 | Icc 平移和：`Finset.sum_insert` + 链式消费，尾两件 = 前件别名 |
| 17 | `p3g_QX_NN0` / `p3g_QY_NN0` | :186 / :187 | 无行 | 0.0=&0 重述在 Lean 无字面量问题 → 单行 alias |

编码替代（模块 docstring 已记）：`cc.reals k i` → `cc_azim_v11`/`cc_gg_v11`/`cc_gg3a_v11`/
`cc_gg3b_v11` getD 访问器；`cc.bools k i = true` → Prop 型谓词（`cc_qu_v11` 等）；
`periodicPropP4`（Iff）→ `periodic`（Prop 上 Eq）。

## 2. 三分类

- 机械可填：17/17 项（28 行）——**全部闭合，零缺口**。
- 卡具名桥/外部锚：0。
- 疑似假陈述：0（陈述层观察见 §5；零误植）。

## 3. `p3g_CARD_MOD_NUMSEG`（唯一无 PA4 真证参考的大件）

- PA4:402 同名行是 sorried 桩；本波按 HOL :1768-1804 语义从零证（约 30 行）。
- 路线：残数集 = `Finset.range m` 在 `fun k => (i+k)%n` 下的 `Finset.image`（ext+simp 对齐
  `∃ k < m` 形）；`Set.InjOn` 由 `Nat.modEq_iff_dvd'` + `m ≤ n` 双向 omega；
  势 = `Nat.card_coe_set_eq` → `Set.ncard_eq_toFinset_card` → `Set.Finite.toFinset_eq_toFinset`
  → `Finset.toFinset_coe` → `Finset.card_image_of_injOn` → `Finset.card_range`。
- 施工备注（给复刻者）：`Set.ncard_eq_toFinset_card` 首个显式参 `s : Set α` **不可**
  把 Finite 证明按位传入（会落错槽），必须 `Set.ncard_eq_toFinset_card _ hfin` 让 s 由目标
  统一；`Fintype.card_coe` 对 `↑↑s`（Finset→Set→Type 双 coe）不匹配，须走 ncard 链绕开。

## 4. 构建与记账

- 终验（最后一次编辑之后）：`source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake build Kepler.Text.PackingAuto3`（/tmp/p4pO/lean）→ **EXIT=0 自然退出，0 error，
  "Build completed successfully (8687 jobs)"**（日志快照 build_final.log）。
- 中途三轮红（前作遗留）：(a) 模块 docstring 含字面 `sorry`（违反"连注释都不许"）→ 改写
  为 "no unproved placeholders"；(b) :840 `le_of_lt hi` 不吃 Set 成员（未折叠 setOf）→
  `le_of_lt (Set.mem_setOf_eq.mp hi)`；(c) :869/:871 card 链双 coe 失配 → §3 路线重写。
- `grep -c sorry` PA3 = **9**（不多不少，全为 :668-:721 九行既有结论桩；WAVES §4 验收值一致）。
  **本波零 SORRIED 计分变化**（零消费、零新增；六波计划已知属性，如实记录）。
- 新增行禁词（sorry/admit/native_decide，含注释）：diff `+` 行 grep = 空。
- 公理审计（/tmp 探针 `import Kepler.Text.PackingAuto3` + `open Kepler.Text`，已删）：
  28/28 落在标准三 `propext`/`Classical.choice`/`Quot.sound` 之内，无任何非标准公理、
  无 sorryAx。其中 25 件 = 完整标准三；3 件为标准三真子集：
  `p3g_MOD_ADD_CANCEL` = [propext]、`p3g_MOD_INJ11` = [propext, Quot.sound]、
  `p3g_periodic_mod1` = [propext]。

## 5. 陈述层观察（只记录不修）

1. **插入位偏差**：WAVES 顶部注记建议新行插在 PA3:665（`OXLZLEZ1: main conclusions`
   小节头）之前；实际（前作定位，本任务书明文许可）为文件尾自有区块 :722-:1033
   （九桩之后、`end Kepler.Text` 之前）。无功能影响：Lean 无前向引用限制，28 件与九桩
   零耦合（公理审计实证桩债未流入 kit）。W2+ 沿同一尾部区块续插即可；九桩留 W5 回填。
2. `p3g_MOD_PERIOD_BOUNDED`/`p3g_MOD_PERIOD_BOUNDED2` 保留 PA4 参考行同名假设
   `hn : n ≠ 0` / `hnn : nn ≠ 0`（证明体未用到，linter unused-variable 警告）——为忠实
   照抄与 W2 命名参调用法而保留，与 PA4 同款噪音。
3. HOL `SUM_POS_LT_NUMSEG`(:193) 对 numseg 求和；Lean 版对 `Finset.Icc m n` 求和，
   同读法。`p3g_SUM_BETA` 对 `Finset` 陈述（HOL :398 为 set-sum），β-收缩定义等价，
   模块 docstring 已注记。
4. 九行结论桩（IPVICGW_concl :693 / UTEOITF_concl :705 / GRHIDFA_concl :717 等九处）
   逐字未动，W4/W5 的事。

## 6. 给 W2 的接口说明

1. **可消费件**（均 public，PA3 内直接引用；全带 HOL 锚 docstring）：
   - W2 处方点名 `UNPNFVW ← MTMLSRF + WKR_COMPTED + THREE_MOD kit(W1)`：
     kit 件 = `p3g_THREE_MOD_CONSECUTIVES`、`p3g_MOD_PERIOD_BOUNDED(2)`、`p3g_MOD_INJ11`。
   - 章内小结求和件：`p3g_SUM_NUMSEG2/3/4` 族（33/44 为中间件，消费 3/4 即可）+
     `p3g_SUM_POS_LT_NUMSEG` + `p3g_SUM_BETA`。
   - 结论梯底座：`p3g_QU_OR_QXY`（三支析取总闸，LEAST_BOUND/LITTLE 已示范 rcases 用法）、
     `p3g_LEAST_BOUND_CC_GG`、`p3g_LITTLE_CC_GG3BB/AA`、`p3g_QX_NN00/QY_NN00`（∀i 包装）。
   - 计数/有限性：`p3g_CARD_MOD_NUMSEG`、`p3g_MOD_NUMSEG`、`p3g_FINITE_INITIAL_SEG(2)`、
     `p3g_NUMSEG_SET_VER`；实数常数 `p3g_PI_BOUNDS`；周期件 `p3g_periodic_mod1`、
     `p3g_MOD_ADD_CANCEL`；包装 `p3g_QX_NN0/QY_NN0`。
2. **行号漂移**：W1 落库后 PA3 722 → 1034 行（+312）；WAVES 波次总表 W2 的行数栏
   是新区块累计估计而非既有行号，无既有行漂移需换算（W1 区块全在文件尾 :722-:1033）。
3. **零消费声明**：W1 未消费任何 PA3 桩、未动 PA4；PA4:402（CARD_MOD_NUMSEG 桩）
   仍留原状，PA3 版已是真证可作其参考（若 W6 想顺手转净 PA4 该行，可直接镜像）。
4. **getD 记账**已由 PA3 既有 QUARTER1/CC_CARD2 趟路，本波 28 件沿用同一访问器拼写，
   W2 照抄即可，无新编码分歧。
