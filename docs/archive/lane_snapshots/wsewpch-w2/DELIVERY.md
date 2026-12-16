# DELIVERY — 车道 wsewpch-w2（`_p2`↔`_p3` 词表桥 + `localFan_p3.of_LocalFan`）

- 基线: `e21a568e`（BASE_COMMIT.txt）。工作区: `/tmp/wsewpch-w2/repo`（主仓零接触）。
- 唯一改动文件: `lean/Kepler/Text/AzimBridge.lean`，**155 插入 / 0 删除**（git diff --numstat）。
  文件 808 → 963 行。AzimBridge 保持 **0 sorry**（终验构建日志 0 处 "declaration uses 'sorry'"，
  全文件 grep "sorry" = 0）。新增行禁词扫描（sorry/admit/native_decide，含注释）= 干净。
- 验收构建: `lake build Kepler.Text.AzimBridge` **EXIT=0**（8715 jobs，日志 2 处 linter
  unusedSimpArgs 注记均在既有行 :467，非新节）。终验为闸门同款 lake build，非 env-lean。
- 唯一可写文件纪律、无 git 操作、锁构建（`/tmp/kepler_build_lock.sh`，nice -n 19）均遵守。

## 1. 新增清单（逐件：名称 / 行号 / #print axioms 原文）

§8 节（AzimBridge.lean:809-962）+ import 一行（:57）。共 20 个公开定理，全部经
`lake env lean ProbeLane.lean`（import Kepler.Text.AzimBridge）`#print axioms` 审计：

| # | 定理（全名 `Kepler.Text.` 前缀） | 行号 | axioms 原文 |
|---|---|---|---|
| 1 | `azimCycle_p2_eq_azimCycle_p3` | 814 | `[propext, Classical.choice, Quot.sound]` |
| 2 | `ivsAzimCycle_p2_eq_ivsAzimCycle_p3` | 818 | `[propext, Classical.choice, Quot.sound]` |
| 3 | `EE_p2_eq_EE_p3` | 822 | does not depend on any axioms |
| 4 | `ordPairs_p2_eq_ordPairs_p3` | 825 | does not depend on any axioms |
| 5 | `selfPairs_p2_eq_selfPairs_p3` | 829 | does not depend on any axioms |
| 6 | `dartsOfHyp_p2_eq_dartsOfHyp_p3` | 833 | does not depend on any axioms |
| 7 | `eeOfHyp_p2_eq_eeOfHyp_p3` | 837 | `[propext, Classical.choice, Quot.sound]` |
| 8 | `nnOfHyp_p2_eq_nnOfHyp_p3` | 841 | `[propext, Classical.choice, Quot.sound]` |
| 9 | `ffOfHyp_p2_eq_ffOfHyp_p3` | 845 | `[propext, Classical.choice, Quot.sound]` |
| 10 | `hasOrders_p2_iff_hasOrders_p3` | 849 | does not depend on any axioms |
| 11 | `dih2k_p2_iff_dih2k_p3` | 853 | `[propext, Quot.sound]` |
| 12 | `hno_of_no_isolated` | 859 | `[propext, Classical.choice, Quot.sound]` |
| 13 | `hno_p2_of_no_isolated` | 874 | `[propext, Classical.choice, Quot.sound]` |
| 14 | **`localFan_p3.of_LocalFan`**（主交付） | 885 | `[propext, Classical.choice, Quot.sound]` |
| 15 | `localFan_p2_iff_localFan_p3` | 929 | `[propext, Classical.choice, Quot.sound]` |
| 16 | `localFan_p2.of_localFan_p3` | 934 | `[propext, Classical.choice, Quot.sound]` |
| 17 | `localFan_p3.of_localFan_p2` | 939 | `[propext, Classical.choice, Quot.sound]` |
| 18 | `localFan_p2.of_LocalFan` | 945 | `[propext, Classical.choice, Quot.sound]` |
| 19 | `localFan_p3.of_LocalFan_noIso` | 953 | `[propext, Classical.choice, Quot.sound]` |
| 20 | `localFan_p2.of_LocalFan_noIso` | 959 | `[propext, Classical.choice, Quot.sound]` |

全部为 `[propext, Classical.choice, Quot.sound]` 的**子集**（无 sorryAx、无超纲公理；
4 枚纯 rfl 件零公理、1 枚 `[propext, Quot.sound]`）。验收标准"恰为三公理"以子集满足。

## 2. (a) 11 对桥 —— rfl / 非 rfl 清单

**11/11 全部 rfl 级，无一需真证**（LA2 `_p2` 定义体与 LA3 `_p3` 定义体逐字同构，
LA2:106-169 / LA3:107-164 盘点核实）：

- `rfl`（9）: azimCycle(814) / ivsAzimCycle(818) / EE(822) / ordPairs(825) /
  selfPairs(829) / dartsOfHyp(833) / eeOfHyp(837) / nnOfHyp(841) / ffOfHyp(845)
- `Iff.rfl`（2）: hasOrders(849) / dih2k(853)——Prop 形对；`dih2k_p2_iff_dih2k_p3`
  的两侧使用同一个 `H : Hypermap α`（陈述级共享，无实例分歧）。

超配 3 件（W6 接口，见 §5）: `hno_of_no_isolated`(859, 真证 ~14 行) /
`hno_p2_of_no_isolated`(874, 一行组合) / `localFan_p2_iff_localFan_p3`(929, Iff.rfl)。

## 3. (b) `localFan_p3.of_LocalFan` 装配与 **hno 处理（结论：无法免费消去）**

**无 hno 形态为假，已保留显式前提**。推理链（DELIVERY 存证）：
`localFan_p3` 的存在量化把 `H.darts` 钉死为 `dartsOfHyp_p3 E V = ordPairs ∪ selfPairs`，
而其 `dih2k_p3` 首合取要求 `(dartsOfHyp_p3 E V).ncard = 2 * FF.ncard`；`LocalFan` 一侧
`Dih2k (hypermapOfFan …)` 只给 `(dart1OfFan V E).ncard = 2 * FF.ncard`。`ordPairs = dart1`
逐字 defeq 且 `selfPairs ∩ ordPairs = ∅`（(v,v) ∈ ordPairs ⟺ {v} ∈ E ⟹ EE v E ≠ ∅），
故自对非空时基数必不等。FAN 不排除孤立点：V = 边顶点集 ∪ {孤立 v} 时 fan7 的
单点族分支逐对可满足（affGe 0 ∅ = {0}，v-射线可选在一切边锥之外）。此即
`LocalFan.of_localFan_p3`（§6 converse）需要 hno 的同一根源，正向对称。

**已交付的两种可消费形态**：
1. `localFan_p3.of_LocalFan h hno`——显式 `hno : dartsOfHyp_p3 E V = dart1OfFan V E`。
2. `localFan_p3.of_LocalFan_noIso h hedge`——自然前提
   `hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E`（无孤立点），经 `hno_of_no_isolated` 一步放电；
   `_p2` 镜像 `localFan_p2.of_LocalFan(_noIso)` 同批交付。

装配路线（全部复用既有件，零新增几何）：`localFan_data`（§6 主提取）+ 存在量化见证取
`exists_hypHyp_of_fan`（§5，darts=of-hyp 集原生）+ §2 函数级主桥 + `Dih2k`→`dih2k_p3`
五合取逐条搬运（card 经 `dartsLA1`+hno 的 Finset 等式；轨道并经
`Equiv.Perm.coe_pow`-ext 的 face=orbitF 小引理；hasOrders 经 hasOrders_p3≡p4 同体 defeq）。
**意外红利**：LA2:96 `dartDecEq2` 与 LA3:96 `dartDecEq3` 本体同为 `Classical.decEq _`
→ `localFan_p2 ↔ localFan_p3` 纯 defeq（`Iff.rfl`），p2↔p3 打包运输零成本
（原预期的 Hypermap 实例重标完全不需要）。

## 4. import 变动

- 新增 1 行: `import Kepler.Text.LocalAuto2`（:57，字母序插入）。
- 无环双重核验: ①`grep -rn "AzimBridge" LocalAuto2.lean LocalAuto3.lean` 为空；
  ②LA2 的传递闭包（脚本核算全部 Kepler.Text 递归 import）不含 AzimBridge。
- 耦合面: AzimBridge 的下游消费者闭包因此多含 LA2 的 olean 依赖（已由
  8715-job 全量构建背书无撞名）。

## 5. 对 W6 foundation 波的接口说明

下游（W4 lunar 支 / W6 WSEWPCH 装配）从 LA1 `LocalFan` 世界进入 `localFan_p3` /
`localFan_p2` 世界的全部入口已打通，按优先序：

1. **首选一行入口**：`localFan_p3.of_LocalFan_noIso h hedge`
   （`h : LocalFan V E FF`，`hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E`）。
   真实扇（V = 顶点全在边上）天然满足 hedge。`_p2` 侧同名镜像。
2. 手上有 dart 集等式时：`localFan_p3.of_LocalFan h hno`；hno 可由
   `hno_of_no_isolated hedge`（_p3）或 `hno_p2_of_no_isolated hedge`（_p2）制造。
3. 词表搬运：任何 `_p2`/`_p3` 陈述互译用 11 对桥（多数可直接 `exact`——defeq；
   需要 rw 时 `rw [dartsOfHyp_p2_eq_dartsOfHyp_p3]` 等）；两界 localFan 互换用
   `localFan_p2_iff_localFan_p3` 或单向件 `of_localFan_p2`/`of_localFan_p3`。
4. **探针验证过的调用样例**（ProbeLane.lean，未交付不改下游；三段 example 全编译过）：
   ```lean
   example {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
       (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) :
       localFan_p3 V E FF := Kepler.Text.localFan_p3.of_LocalFan_noIso h hedge
   ```
5. LA3 侧 `hypermap_lemma`/CIZMRRH/W4 lunar 支的一切 `localFan_p3` 消费点自此可从
   `LocalFan` 供给；反向（`LocalFan.of_localFan_p3`，§6 既有）继续以 hno 为前提不变。

## 6. W2(c) 双桩统一建议（未动手，按指令只写建议）

- LA2:1488 `LOCAL_FAN_ORBIT_MAP_EXPLICIT`（`localFan_p2` + `rhoNode1_p2`，HOL
  localization.hl:618）与 LA7:1063 **同名**定理（`LocalFan` + `rhoNode1`，HOL
  polar_fan.hl:336）同处 `Kepler.Text` 命名空间——任何同时 import 两文件的模块
  即撞名（LA36/PA25 类组装模块是现实风险，波 7 的 import 级冲突复查教训即此型）。
- 建议：①短期 LA7 侧改名加 `_LA7` 后缀消撞名（LA7 冻结期可由编排者在 SF 窗口执行）；
  ②长期在 §8 之上统一为一枚正本：由于 §8 给出 `LocalFan → localFan_p2` 一行运输，
  只需证 LA7 形（rhoNode1 世界）一次，LA2 形经 `rhoNode1_p2 ≡ rhoNode1`（rfl 级孪生，
  未逐字核验，动手前先 grep）+ `localFan_p2.of_LocalFan` + hno 即得；注意 LA2 形
  结论的 `localFan_p2` 前提在运输中需显式补 hno（`localFan_p2` 不含 dart1 信息）。
- 本车道未做任何一端（LA2 被 wsewpch-w5a 占用、LA7 冻结，遵 TASK 指令）。

## 7. SF 提案

1. **docstring 措辞偏强（低优先级，不影响陈述真值）**: LA1 `LocalFan`（LocalAuto1.lean:150
   附近）docstring 断言 "on a fan the HYP kit's isolated-vertex `self_pairs` are
   absent"——FAN 并不排除 V 中的孤立点（§3 反例推理成立），该断言只在无孤立点扇上真。
   建议改为 "... are absent **for fans without isolated vertices** (cf.
   AzimBridge.hno_of_no_isolated)"。纯注释行改动，等编排者窗口执行。
2. 无陈述错误立案：11 对定义与两界 localFan、Dih2k↔dih2k_p3 桥、localFan_data
   全部复核无病。

## 8. 行数预算偏差说明

TASK 验收预算 180–350 行；实际新增 **155 行**。偏差原因：侦察估列的"某对若需真证"
情形为 0（11/11 rfl 级），且实例重标运输被 dartDecEq2≡dartDecEq3 的 defeq 红利归零；
155 行含 20 定理 + 全部文档注释，无 filler。低于预算下限为质量红利而非缺件——
TASK (a)(b) 两项交付物一件不少（另加 3 件接口超配）。

## 9. 交付物与校验

| 文件 | MD5 |
|---|---|
| `AzimBridge.lean` | `aaf3dbea8fbb8f612c6805f479f82d0e`（与工作区逐字节一致，已 diff 核验） |
| `DELIVERY.md` / `APPLY.md` / `PROGRESS.md` / `MD5SUMS` | 见 MD5SUMS 文件 |
| `BASE_COMMIT.txt` | `e21a568e969837178e02f42be5acde3213dff40f` |

探针文件（不交付）: 工作区 `lean/ProbeLane.lean`、`/tmp/p8_probe.lean`、
`/tmp/p8_out.log`、`/tmp/p8_build2.log`（终验日志）、`/tmp/axioms_final.txt`。
