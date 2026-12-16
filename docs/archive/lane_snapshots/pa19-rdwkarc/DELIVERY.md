# DELIVERY — lane pa19-rdwkarc（2026-11-03，HEAD 1c0b328f）

车道目标（工单）：把 `lean/Kepler/Text/PackingAuto19.lean` 的 `RDWKARC`（:1067，
体 :1071 `sorry`）填成与 F1 `rdwkarcConcl_p25` 同款的装配 —— PA19 `UPFZBZM`
（真证）+ 公开 `PACKING_TRANS` / `RADV_TRANS_EQ` / `JGXZYGW_KY` + 3 枚本地
私助件（`hlPairAdd_p19` / `setSumCongr_p19` / `setSumImage_p19`，从 F1 kit
逐字移植、`_p25` → `_p19`）。陈述逐字冻结；零新 import；禁 `open Classical`。

**结论：代码侧全部达成。** 整文件 RC=0、0 error、`sorry` 声明 1 → 0；陈述逐字
未动；kit `git apply --check` PASS。`RDWKARC` 公理面 =
`[propext, sorryAx, Classical.choice, Quot.sound]`（sorryAx 来自上游真债，
不是标准三）；3 枚私助件均标准三。**PA19 不在 129 源树内（树外孤儿），本波
不改变 e2e K-SORRIED / K-REACH / COVERAGE / SHIMS；只清 M1 孤儿，不声称树减少。**

---

## 1. 改动文件与 kit

- 改动文件：**仅** `lean/Kepler/Text/PackingAuto19.lean`（+141 / −1；1073 → 1213 行）。
- import 区零改动（7 条 import 与 HEAD 逐字相同）。
- 唯一删除行 = 目标体原来的 `  sorry`（kit 中 `-  sorry`）。
- kit 头形（仓相对双头）：

```
 lean/Kepler/Text/PackingAuto19.lean |  142 +++++++++++++++++++++++++++++++++++
 1 file changed, 141 insertions(+), 1 deletion(-)
```

两个 hunk：
1. `@@ -1051,6 +1051,44 @@`：3 枚私助件（+38 行），插在 `RADV_TRANS_EQ` 证明之后、
   `RDWKARC` docstring 之前（首个消费者之前，同一 `namespace Kepler.Text`）。
2. `@@ -1068,6 +1106,108 @@`：`RDWKARC` 体（+103 行 / −1 行 `sorry`）；
   签名 4 行逐字作为上下文出现，脚本比对 `STATEMENT_FROZEN = True`。

`Work.lean`（$S 根）= HEAD 全文 + kit（1213 行）。对 HEAD 副本 `patch -p1`
后与 `Work.lean` **cmp 一致**（`logs/apply-cmp.log`）；对主仓 HEAD
`git apply --check` **PASS**（只读，未 apply）。

## 2. 证法（每件一句）

| 件 | Work.lean 行 | 证法 |
|---|---|---|
| `hlPairAdd_p19`（private） | 1057 | `setOfList` 二元展开为 `{x,y}`，用 PA19 `RADV_TRANS_EQ (0,a,u)` + `zero_add` 得 `hl [0,a] = hl [u,a+u]`（`a ≠ 0`） |
| `setSumCongr_p19`（private） | 1070 | `by_cases Set.Finite s`，两侧 `unfold setSum` + `dif_pos/dif_neg` + `Finset.sum_congr` |
| `setSumImage_p19`（private） | 1082 | `classical`；`dif_pos` 两侧 + `Set.Finite.toFinset_image` + `Finset.sum_image`（`Set.InjOn`） |
| `RDWKARC`（public，原 sorry） | 1105–1211 | F1/PA2 装配逐字：unpack `¬keplerConjecture` 反例 → `¬lmfunInequality`（`UPFZBZM` + `JGXZYGW_KY` 与密度上界矛盾）→ 取边和 >12 的 `u` → witness `{v | v+u ∈ V} ∩ ballAnnulus`（`PACKING_TRANS` + `Set.inter_subset_right`）→ annulus 和沿 `v ↦ v+u` 重编（`setSumImage_p19` / `setSumCongr_p19` / packing 分离 `Packing.dist_ge_two` / `hlPairAdd_p19`）→ `linarith` |

- 移植来源：F1 `kit-f1-upfzbzm.diff` 的 `rdwkarcConcl_p25` 块；并以树内同体
  孪生 `PackingConcl.rdwkarcConcl_pc`（c1 落库，证明项逐字同构）交叉核对。
- 目标体与 `rdwkarcConcl_pc` 的唯一差异是私助件名（`_pc` → `_p19`）；消费的
  PA19 公开件（`UPFZBZM` / `PACKING_TRANS` / `RADV_TRANS_EQ` / `JGXZYGW_KY`）
  同名同签名。
- 新件零 `sorry` / `admit` / `native_decide`；新增行无 `open Classical`
  （`setSumImage_p19` 用 `classical` tactic，合规）。
- 私件名不与 PA19 既有件冲突（既有 `p19_setSumCongr` 为不同名；本文件另有
  `p19_setSum*` 家族，均未动）。

## 3. 公理面（实测，`#print axioms` 原文见 Evidence.md §2）

| 声明 | 公理面（打印原文） | 判读 |
|---|---|---|
| `Kepler.Text.RDWARC` | `[propext, sorryAx, choice, Quot.sound]` | = `[propext, sorryAx, Classical.choice, Quot.sound]`（本 Lean 4.32 打印短名 `choice`）。**不是标准三**；sorryAx 为上游 7 源真债 |
| `hlPairAdd_p19` | `[propext, choice, Quot.sound]` | 标准三 |
| `setSumCongr_p19` | `[propext, choice, Quot.sound]` | 标准三 |
| `setSumImage_p19` | `[propext, choice, Quot.sound]` | 标准三 |

组件对照（同次 probe）：`UPFZBZM` = `[propext, sorryAx, choice, Quot.sound]`；
`JGXZYGW_KY` / `PACKING_TRANS` / `RADV_TRANS_EQ` = 标准三。故 `RDWKARC` 的
sorryAx 全部经 `UPFZBZM` 流入（其余组件与 3 枚私助件均标准三）。

**上游 7 源**（与 F1 DELIVERY §2 一致；本波在树内同体孪生
`Kepler.Text.rdwkarcConcl_pc` 上用仓内仪器 `e2e_reach_map.lean` 复测，K_SORRIED
恰 7、K_AXIOM 0）：

| 模块 | 声明 | 首次命中父边 |
|---|---|---|
| PackingAuto15 | `BOUNDS_VGEN_klemma` | `_private…p18_sum_gammax_main` |
| PackingAuto15 | `CARD_MCELL_CONTAINS_POINT_klemma` | `_private…p18_sum_gammax_main` |
| PackingAuto15 | `MCELL_SUBSET_BALL_4` | `_private…p16_step8` |
| PackingAuto15 | `PACKING_BALL_BOUNDARY` | `_private…p18_sum_gammax_main` |
| PackingAuto15 | `SUM_PAIR_2_SET` | `Kepler.Text.KIZHLTL4` |
| PackingAuto16 | `QZYZMJC` | `Kepler.Text.KIZHLTL2` |
| PackingAuto2 | `GRUTOTI1_concl` | `Kepler.Text.KIZHLTL4` |

说明：直接对**新** olean 跑 reach map 未成 —— Lean 的 import 解析被 scratch
根下的 `Kepler/` 目录整体遮蔽，找不到 `Kepler.Assembly`（`logs/reachmap-rdwkarc-new.log`，
error 原文见 Evidence §4）。孪生体与目标体证明项同构、私助件均标准三，故源集
相同；此为本波可给出的最强实测口径，未把孪生读数冒充成新件读数。

## 4. 孤儿说明（e2e 口径，勿误读）

- `docs/e2e-reachability-map.tsv` 中 `PackingAuto19` 行数 = **0**
  （`grep -c PackingAuto19 … → 0`）；`RDWKARC` 不在 129 源树内。
- 全仓唯一 `import Kepler.Text.PackingAuto19` = `PackingConcl.lean:115`；
  而 `PackingConcl` 自身也不在 map 的源表（grep 0 行），且它消费的是自己的
  `rdwkarcConcl_pc`，**不引用** `Kepler.Text.RDWKARC`（全文件仅 docstring
  :702 提及）。
- 因此本波**不可能改变**根锥指标：K-SORRIED / K-REACH / COVERAGE / SHIMS /
  ORPHANS 均不变；e2e 123/129 口径不动。只是 PA19 文件 own-sorry 1 → 0，
  清掉一枚树外（M1）孤儿 sorry。**不要声称树减少。**
- 落库后 PA19 `RDWKARC` 仍无编译消费者；PA2 `RDWKARC_concl` /
  `UPFZBZM_concl` 与 PA25 / PackingConcl 的既有边全部未动。

## 5. 验收对照

| 验收项 | 结果 |
|---|---|
| standalone 整文件 RC=0、0 error | ✅ `logs/work-r1.log`（`RC=0`；`grep -c ': error:'` = 0） |
| `sorry` 声明计数 | ✅ 1 → 0（基线 `PA19base.lean:1067:8`；终稿无 `declaration uses \`sorry\``）；tactic `sorry` 行 = 0 |
| `RDWKARC` 公理面 | ✅ `[propext, sorryAx, choice, Quot.sound]`（= 工单期望的含 `Classical.choice` 四元组；如实报非标准三） |
| 3 私助件公理面 | ✅ 均 `[propext, choice, Quot.sound]`（标准三） |
| 陈述逐字冻结 | ✅ 脚本 `STATEMENT_FROZEN = True`（4 行签名逐字） |
| 零新 import | ✅ import 区 7 条逐字相同；diff 无 `+import` |
| 禁 `open Classical` / 新件零 sorry | ✅ 新增行 grep 零命中 |
| kit apply check | ✅ `git apply --check` PASS；`--stat` 仅仓内路径 |
| Work.lean 重建 | ✅ HEAD + `patch -p1` 后 `cmp` PASS |
| 主仓 tracked / 未跟踪 | ✅ `git status --porcelain` 空 |
| warning 谱面 | ✅ 基线/终稿同为 3 条既有 unused-variable 警告（590/590/591，逐字一致）；基线的 sorry 警告 1 条消失，无新增 |
| e2e / 树指标 | ✅ 不动（孤儿，见 §4） |

## 6. 预算自报

- 调用：约 35 / 120；墙钟约 35 min。
- 未用 `lake`；未改主仓 tracked；未在仓内留任何未跟踪文件；未触其它车道
  scratch（全部草稿在 `/tmp/pa19-rdwkarc/`，交付在 `$S`）。
- 无残件：3 件私助 + 目标体全部 RC=0，未生成 `Kit-draft-pa19-rdwkarc.lean`。
