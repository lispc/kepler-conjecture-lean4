# DELIVERY — ejrcfjd-landing-w1（LA35 落仓手术收尾）

日期：2026-10-28　车道：`ejrcfjd-landing-w1`　仓：`kepler-conjecture-lean4`（未触 tracked 文件，终稿在本目录）

## 结果

| 项 | 值 |
|---|---|
| 终稿 | `LA35_landed.final.lean`（33,755 行 = HEAD 16,756 + 净增 16,999） |
| 编译 | **EXIT=0，0 error**（`probe.log`；LEAN_PATH + lean v4.32.2 `-M 16000`，nice 19，pty 探针） |
| `#print axioms Kepler.Text.EJRCFJD_p35` | **`[propext, Classical.choice, Quot.sound]`，无 sorryAx**（`axioms.log`） |
| `#print axioms Kepler.Text.pmPlaneCrowding_p35` | `[propext, sorryAx, Classical.choice, Quot.sound]`（根不动 ✓） |
| 代码 sorry | 恰 **1**（:7583 `pmPlaneCrowding_p35`；HEAD 原为 2，根 :9910 已填） |
| 陈述零改动 | 10 迁位件逐字（根 sorry→exact 唯一例外）＋ 96 插入件逐字 ＋ 28 去重件陈述逐字 ＋ HEAD 其余 473 单元逐一在位（前缀逐字核对，见下） |
| 禁词 | 新增内容代码位无 `sorry`/`admit`/`native_decide`/`open Classical`（注释/docstring 内的既有文字提及不算）；文件级 `maxHeartbeats 5000000` 未动 |
| HEAD axiom 面 | 文末 22 个 `#print axioms` 中 21 个逐一同面；唯一变化 = EJRCFJD_p35 甩掉 sorryAx（7 个仍带 sorryAx 的件为 HEAD 原有传递依赖，全部逐字未动，见 `head_axioms.log` 对照） |

## 手术摘要

新文件 = `HEAD[:14768]`（去掉 10 迁位件，含挂载 docstring）＋ 闭包块 ＋ 10 迁位件（根已填）＋ `HEAD[14768:]`。

1. **闭包块**（:14264 起）：96 件前段（`_pre_raw.lean` 逐字、原 private 照抄）＋ 后段（`LA35Sfx31u.lean` 剥 10 行头；28 个仓内同名件按名跳过，其陈述已程序化比对逐字同）。插在 `azimSumCore_le4` 声明单元结束后（HEAD :14768 之后），是闭包对仓内依赖的最深位。
2. **迁位 10 件**（原相对顺序，陈述逐字、挂载 docstring 随迁）：`q1_norm_diag_p35`、`EJRCFJD_p35`、`QKNVMLB1_LE4F_p35`、`QKNVMLB1_p35`、`INTER_SLICE_SCS_EMPTY_p35`、`QKNVMLB2_step06_mkjFalse_p35`、`q2flagEq`、`QKNVMLB2_p35`、`NUMSEG_3_p35`、`CARD_FF_EQ_SCS_K_3_p35`。
3. **根填充**：`EJRCFJD_p35` 的 `  sorry` → `  exact EJRCFJD_p35_CLOSED_p35 V E FF v w hfan hv hw hwv hsub hEE2`；docstring 与尾注（`-- DISCHARGES: …`）逐字不动。

## ★ 对规格的唯一偏离（必须知会编排者）：孪生件处置（+2 插入件、+6 行包裹）

编排者的 94 件是**按名**对 HEAD 求差的。勘验发现 pre 与 HEAD 存在 9 对同名不同述的孪生件，其中 **`kchPeriodMod_p35`（pre: explicit-f 三参调用形 vs HEAD:12745 implicit-f 二参形）与 `kchNoTwoV_p35`（pre: `∀ z, z ∈ V → ρ²z ≠ z` 供体形 vs HEAD:13103 `{z}` 隐式形）** 被按名排除在插入集外，导致闭包消费者（6+6 处调用，全部 pre 形）消解到 HEAD 形而类型错——这正是编排者残稿「若干类型错＋级联」的根因（v1 复现 13 错，全部此类）。其余 7 对孪生仅 binder 名/`:= by` 排版差，位置应用不受影响；`SUM_AZIM_EQ_ANGLE_EQ4`/`CARD_FF_*`/`CARD_SLICE_FF_LE_3` 闭包零调用；`EJRCFJD_p35` pre 形无人消费。

Lean 4 实验否决了两条捷径：private+public 同名共存被禁（"a private declaration has already been declared"）；子命名空间 + `open` 的备选会被当前命名空间匹配**遮蔽且不回退**。故采用唯一零文本改动方案：

- **+2 插入件**：pre 的两孪生件 verbatim（private 照抄）插入 Kepler.Text 层，占住裸名；
- **+6 行**：HEAD 的两 private 孪生件**原位**包进 `namespace LandingKchTwin … end LandingKchTwin` + `open Kepler.Text.LandingKchTwin`（终稿 :12338/:12699）。HEAD 消费点（13078–13740，全在 open 之后、闭包之前）经 open 拿 HEAD 形；闭包消费点因 Kepler.Text 层已有精确匹配（闭包内声明在前）拿 pre 形。逐位确定性，无歧义、无回退依赖。两包裹件文本逐字未动（仅外面包了 3+3 行）。

若不接受该偏离：需改 12 处闭包调用点文本或 HEAD 8 处调用点文本，违反「陈述零改动/其余行不动」，不可行。

## span 方法（自研，全部坑已验防）

1. 先剥字符串字面量（`"(?:[^"\\]|\\.)*"` → `""`）再做块注释深度计数（坑 ii）；`--` 行注释与 `/-!` 横幅单独立类。
2. 单元边界 = 声明头行；**回溯**收集前缀：逐行吸收 blank/`@[...]`/`set_option … in`/docstring；遇 `incomment` 尾行跳到其**外层 opener**，仅当 opener 是 `/--` 才整块吸收（坑 i/iii），横幅/`--`/代码即停（坑 iv 的根源是恒真回溯，此处天然免疫）。单元名扫 span 内首个声明头行。
3. 10 迁位件边界与编排者锚线（:9851/:9899/:9915/:10015/:10253/:10569/:11091/:11127/:11723/:14665）逐一吻合；step06 上方为 `/-!` 节横幅（非 docstring），按规格留原地；q2flagEq 的 `/-! ## q2h` 横幅同样留原地。
4. 标记注释均以 `-/` 闭合（坑 v）；无任何 blind replace（坑 vi 未触）。

## 剩余坑（后来者注意）

- 闭包插入集是 **96**（94 按名 + 2 孪生）；下游对账时勿按 94 对数。
- `QKNVMLB1_LE4F_p35`/`SUM_AZIM_EQ_ANGLE_EQ4_p35` 等 7 件 axiom 面含 sorryAx 是 HEAD 原有传递依赖（源头 `pmPlaneCrowding_p35` 的 :7583），非本次引入。
- 后段材料自带 2 处内联 `set_option maxHeartbeats 10000000/400000 in`（逐字随件，stv 编译所需）；文件级 5000000 未提升。
- `kchKOMWBWC_face_p35` 是 96 插入件的最后一件，其「单元尾」吸收了闭包接缝注释——对账用前缀比对即可（校验脚本已如此处理）。
- diff.stat 中 `HEAD[14723..14767]` 的「删除」是 difflib 对齐伪影：`azimSumCore_le4` 在终稿原位逐字在（前缀已核），只是被并进大插入 opcode。

## 交付清单（本目录）

- `LA35_landed.final.lean` — 终稿（33,755 行）
- `probe.log` — 终稿编译：EXIT=0，0 error
- `axioms.log` — `#print axioms` EJRCFJD_p35 / pmPlaneCrowding_p35 / kchPeriodMod_p35
- `head_axioms.log` — HEAD 同点对照（axiom 面比对基准）
- `diff.stat` — 相对 HEAD 增删统计（+17449 / −450，逐 opcode）
- `DELIVERY.md` — 本文件

## 预算自报（2× 口径）

实际用量 ≈ 47 次调用 / 约 55 分钟 wall time；2× 自报 ≈ 94 调用 / 1h50m，均在 ≤110 调用、≤2h 限额内。三次全量编译（v1 19 错定位、v3 绿、HEAD 对照）+ 一次 axioms 附加编译，单次 ≈ 60–95 s，nice 19 串行。
