# DELIVERY — lane `jcyfmrp-w1`

- 日期: 2026-11-12
- 车道: `jcyfmrp-w1`（工作区 `/tmp/jcyfmrp-w1/`；主仓 tracked 零改动）
- 开工 HEAD: `0a1ff76d06655875ea64bd6aeba829e79fe0668e`
- 交付时 HEAD: `aeb13e89dfe7c1bfaf1662cf52977daca929195a`（期间并发落库
  `6af779c2`..`aeb13e89`；源码只动了 `LocalAuto15.lean`/`LocalAuto22.lean` +
  docs，**LA21/LA27/LA31/LA34/LA38 blob md5 与 `0a1ff76d` 逐字节相同**，未漂移）
- 目标: `lean/Kepler/Text/LocalAuto27.lean:495` `JCYFMRP_p27`
  （HOL `JCYFMRP.hl:256-608`）

## 0. 结论（一句话）

**BLOCKED（0/1），`patch.diff` = 0 字节，没有任何落库动作。**
`CUXVZOZ_p21` / `CJBDXXN_p21` 的证明面本轮实测确为标准三，但**工单的 import
决策在现 DAG 上不成立**：`import Kepler.Text.LocalAuto21` 会给 LA27 造成
**真 import 环**（`LA21 → LA16 → LA26 → LA27`，另有
`LA21 → LA38 → LA18 → LA27`）；`LA28` / `LA31` / `LA34` 也全部经
`LA18`/`LA34` 反向 import LA27。**LA27 现有闭包内不存在任何 acyclic 供体**
能提供 `CUXVZOZ`/`CJBDXXN`；直接在 LA27 内私有复制 general_482 的证明面需要
**100 个 LA21 声明 / 3,948 行源码**（还不含外部桥），远超 AGENTS §7 的 ~450 行
止损线。因此本车道按 §7 止损。

**但 blocker 已可廉价拆除（新情报，shadow 实测）**：两条环边各自只有
**1 个 def（10 行）** 和 **~150 行小引理**；在 shadow 里做两处 DAG 切割后，
`LA27 + import LocalAuto21` **RC=0 编译通过**（§3.2）。另补一块原扫描漏掉的
门：`ODXLSTCv2_p31` 的 antecedent `ZLZTHIC_concl_p31`/`MHAEYJN_concl_p31`
有**标准三已证孪生**（LA14 `ZLZTHIC_p14` / LA37 `MHAEYJN_p37`），两个
~5 行 wrapper 已 typecheck（§3.3(1)），不需要补证 Lunar_deform 章节。
该修法要动 `LocalAuto21.lean`/`LocalAuto38.lean`（import + 声明归属，属
DEF-FIX/编排级），超出本车道「只动 LA27、删除面恰 1 行 sorry」的边界，
故本车道不落地，只交机器验证过的解锁配方与全量日志。

## 1. 机器证据（全部可复跑，日志在 `logs/`）

### 1.1 基线岛编（新 olean 纪律：模块级 shadow farm）

```
$ cd lean && lake env printenv LEAN_PATH > /tmp/jcyfmrp-w1/logs/lean_path.txt
$ cp -al .lake/build/lib/lean/Kepler /tmp/jcyfmrp-w1/farm/      # 7,240 oleans 硬链接
$ git show HEAD:lean/Kepler/Text/LocalAuto27.lean \
    > /tmp/jcyfmrp-w1/shadow/Kepler/Text/LocalAuto27.lean       # md5 ce8a81b3…
$ rm -f /tmp/jcyfmrp-w1/farm/Kepler/Text/LocalAuto27.olean      # 防硬链接写回 .lake
$ cd /tmp/jcyfmrp-w1/shadow && \
  LEAN_PATH=/tmp/jcyfmrp-w1/farm:$LP nice -n 19 lean Kepler/Text/LocalAuto27.lean \
    -o /tmp/jcyfmrp-w1/farm/Kepler/Text/LocalAuto27.olean
```

RC=0，0 error，`declaration uses sorry` = **4**（`:311/:331/:495/:559`），
无其它警告类型；olean md5 `ddf26a6b870c4f43ad1232fdbad40353`
（与 `la27wire-w1` / `tfitskcv1-w1` 基线逐字节相同）；7.50 s / 5.96 GB RSS。

### 1.2 探针（`logs/ProbeAll.lean` → `logs/probe_axioms.log`，RC=0）

路线 24 件全部标准三，包括本轮关键件：

```
general_482_deformation_p21  [propext, Classical.choice, Quot.sound]
CUXVZOZ_p21                  [propext, Classical.choice, Quot.sound]
CJBDXXN_p21                  [propext, Classical.choice, Quot.sound]
SYNQIWN_p22 / JKQEWGV2_p23 / MMS_IMP_BBS_p28 / MMS_IMP_BBPRIME_p28
CHANGE_{A,B,W}_*_p28 / ODXLSTCv2_p31 / SUC_MOD_NOT_EQ_p31
AURSIPD_p18 / BB_RHO_NODE_IVS_p26 / DIST_EDGE_IN_BB_LE_2_p26
BBS_IMP_CONVEX_LOCAL_FAN_p34 / EQ_W_L_IN_BBS_p34 / CIZMRRH
CVLF_LF_F / IN_V_IMP_AZIM_LESS_PI / IMP_SUC_MOD_EQ_p25   全 = 标准三
```

（`SCS_A_2_p27` / `SCS_M_LE_1_p27` / `DIST_EDGE_LE_CSTAB_CASE_LE3_p27`
不回归；`JCYFMRP_p27` 基线含 `sorryAx`，符合预期。）
⇒ **工单关于证明面的情报正确；错的只是「LA21 可 import」。**

### 1.3 import 环（决定性，`logs/import_cycles.log`）

递归 `^import` 闭包（HEAD 0a1ff76d，`lean/Kepler/**/*.lean`）：

```
LA21 -> LA16 -> LA26 -> LA27
LA28 -> LA34 -> LA18 -> LA27
LA31 -> LA18 -> LA27
LA34 -> LA18 -> LA27
LA16 -> LA26 -> LA27     (直接边：LocalAuto16.lean:103)
LA18 -> LA27             (LocalAuto18.lean:105)
LA26 -> LA27             (LocalAuto26.lean:102)
```

`LA21Kit` / `LA11` / `LA14` / `LA37` / `SphereKit` 闭包均**不含** LA27
（所以问题只在 LA16 与 LA38 两条边，见 §3）。

### 1.4 加 import 后的实测（两种失败形态都跑了）

在 HEAD 源上仅插入一行 `import Kepler.Text.LocalAuto21`：

- **farm 无 LA27.olean**：RC=1，
  `error: object file '…/LocalAuto27.olean' of module Kepler.Text.LocalAuto27 does not exist`
  （`logs/cycle_test.log`）——编译 LA27 时经 LA21→LA16→LA26 **加载 LA27 自己**。
- **.lake 旧 LA27.olean 在场**：RC=1，**43 条 `has already been declared`**
  （`:145 periodic_mod_p27` …；`logs/cycle_test_with_stale_olean.log`）——把上一版
  自己的 olean 当依赖读入，正是新 olean 纪律要防的假绿方向。

两种形态都证明：这是**源级 import 环**，不是 LEAN_PATH/ole 安装问题；
`lake build` 的模块 DAG 会直接判 SCC，编排者的「无环」审计也必然红。

### 1.5 私有复制成本（`logs/dependency_cost.log`）

`general_482_deformation_p21` 本体 LA21:4489-5272（784 行）的直接本地依赖
26 件；其**传递闭包 = 100 个 LA21 声明 / 3,948 行源码**。闭包还要吃：

- `periodic_mod_p18`（LA18，环内）——直接出现在 g482 证明体；
- `taum_dih_y_p16` + `taum_dih_y_aux_p16` + 2 个私有前置（LA16，环内，~93 行）；
- `tau_fun_azim` 等 **8 个 LA38 声明**（LA38，环内；直接声明跨度 ~209 行，
  其私有 kit 传递闭包实测 **85 声明 / 1,766 行**）；
- `FSQKWKK_p16` 可从 `XivphksKit:346` 取（该模块在 LA27 闭包内，无环）。

⇒ 即使只求 `CUXVZOZ` 一条，私有复制也 **>4,200 行**；加 JCYFMRP 其余 donor
（AURSIPD 310 / ODXLSTCv2 160 / BB_RHO_NODE_IVS 76 / DIST_EDGE 21 / CHANGE_*
5×3 / EQ_W_L_IN_BBS 9 / BBS_IMP_CONVEX 10 / MMS_IMP_* 5+6，直接跨度 ~630 行，
另有各自私有 kit 传递）**>5,000 行**。既超 §7 450 行止损线，也撞本仓
「复制进下游是新增孪生（>1000 行，禁令）」判例（`pq:290` `vas-nhx-w1`）。

## 2. 其余 planned donor 也全部成环（工单「逐个核环」结果）

`MMS_IMP_BBS_p28` / `MMS_IMP_BBPRIME_p28` / `CHANGE_{A,B,W}_SCS_MOD_p28`
（LA28）、`ODXLSTCv2_p31` / `SUC_MOD_NOT_EQ_p31`（LA31）、
`EQ_W_L_IN_BBS_p34` / `BBS_IMP_CONVEX_LOCAL_FAN_p34`（LA34）
**全部不可 import**（路径见 §1.3），只能 private 复制或按 §3.3 切小边；
`AURSIPD_p18` / `BB_RHO_NODE_IVS_p26` / `DIST_EDGE_IN_BB_LE_2_p26`
工单已预判为环内。所以工单「300–430 行」只是 HOL 装配面，
**不含 donor 私有复制附加费**（§3.3 已量到 ~1,500–2,000 行 / 5–6 文件）。

## 3. 解锁配方（编排级；已在 shadow 机器验证，**本车道不越权落地**）

**根因**：CUXVZOZ 的证明面在 LA21，而 LA21 经 **两条小边** 反向依赖 LA27：
`LA21 → LA16 → LA26 → LA27` 与 `LA21 → LA38 → LA18 → LA27`。
两条边的“声明面”都很小（§3.1），因此**不需要 4,000 行 kit 抽取**；
一个小 DAG 波即可让 `import Kepler.Text.LocalAuto21` 成立（§3.2 已端到端跑绿）。
之所以仍判 BLOCKED：该修法要动 `LocalAuto21.lean` / `LocalAuto38.lean` 的
import 与声明归属（DEF-FIX / 陈述冻结面），属编排级授权，超出本车道
「只动 LA27、删除面恰 1 行 sorry」的工单边界。

### 3.1 两条边的最小切割面（实测）

| 边 | 被用声明 | 体量 | 环内传递 |
|---|---|---|---|
| `LA38 ← LA18` | 仅 `azimCycle_p18`（`noncomputable def`，LA18:130） | 10 行 | 无 |
| `LA21 ← LA16` | `taum_dih_y_p16` + 3 个私有前置 | ~93 行 | 另需 `periodic_mod_p18`、`coplanar_delta_y_zero_p18`、`w5cC_lf2_of_LocalFan`、`FSQKWKK_p16` |

`FSQKWKK_p16` 在 `XivphksKit:346`（无环，已实测标准三）；
`coplanar_delta_y_zero_p18` 的依赖 `PackingAuto18` / `LocalAuto38Bridge`
均无环；`w5cC_*` 两件来自 LA31（环内）但只有 ~20 行；
`scs_lb_2_p22` / `LEMMA_4828966562_p22` 来自 LA22（无环，现成 import）。
（`LA38` 的 8 个声明看似也要处理，但**只要切断 `LA38→LA18`，LA21 就可以
继续 import LA38**，无需搬那 1,766 行的 LA38 闭包。）

### 3.2 shadow 端到端验证（`logs/dag_*.log`，全部 `nice -n 19` 单文件）

1. **LA38 去 LA18**：删 `import Kepler.Text.LocalAuto18`，本地放
   `azimCycle_p18` 的逐字副本（shadow 用改名 `azimCycle_p38` + 改 3 处引用）⇒
   岛编 **RC=0 / 0 error / 45 sorry-decls = 基线 45**（7.86 s；
   `logs/baseline_la38.log` 为 HEAD 基线对照）。
   **生产版注意**：改名会动到 `PRIOR_TO_LESS_THAN_PI_LEMMA_ALT`（LA38 的
   sorry 定理）陈述行的一个常量；建议改走 **DEF-FIX**：把
   `azimCycle_p18` 移到 LA18/LA38 共同的下游基座（如 `SphereKit` 或新
   `AzimCycleBase`），从 LA18 删除该 def，LA18/LA38 都 import 基座 ⇒
   陈述逐字不变、全局仍只有一个 `azimCycle_p18`。
2. **LA21 去 LA16**：删 `import Kepler.Text.LocalAuto16`；加
   `import Kepler.Text.XivphksKit` / `PackingAuto18` / `LocalAuto38Bridge` /
   `LocalAuto22`；本地复制 8 件 **139 行**（`dihY222222_p16`、`const1_eq_p16`、
   `taum_dih_y_aux_p16`、`taum_dih_y_p16`、`coplanar_delta_y_zero_p18`、
   `periodic_mod_p18`、`w5cC_hedge_of_LocalFan`、`w5cC_lf2_of_LocalFan`）⇒
   岛编 **RC=0 / 0 error / 2 sorry-decls**（= LA21 基线 2；52 s）。
3. **LA21 新 olean 确实无 LA27**：删掉 farm 的 `LocalAuto27.olean` 后跑
   `import Kepler.Text.LocalAuto21` 探针 ⇒ **RC=0**，且
   `CUXVZOZ_p21` / `CJBDXXN_p21` / `general_482_deformation_p21`
   **全 = 标准三**（`dag_probe_la21.log`）。
4. **LA27 + import**：在 HEAD 源上只加 `import Kepler.Text.LocalAuto21`
   （body 仍 sorry）⇒ 岛编 **RC=0 / 0 error / 4 sorry warnings**（7.46 s，
   `dag_la27_import.log`）。⇒ **import 环已解除，下一步就是 300 行证明搬运。**

### 3.3 其余 donor 的解锁图（实测补全；原工单漏了一块）

**(1) `ODXLSTCv2` 的 antecedent 门（原扫描只写“antecedent-gated”，未列缺口）**：
`ODXLSTCv2_p31 (hz : ZLZTHIC_concl_p31) (_hm : MHAEYJN_concl_p31)`。
这两个 Prop 的**已证孪生就在 LA14/LA37，且实测标准三**：
`ZLZTHIC_p14`（LA14:7848）、`MHAEYJN_p37`（LA37:5111）。p31 的 curried 陈述与
p14/p37 的 `t ∈ Icc a b` 合取陈述只差命题形状，两个 ~5 行 wrapper 已 `example`
typecheck（`logs/GateProbe.lean` + `logs/gate_probe.log`，RC=0）：
`ZLZTHIC_concl_p31` 与 `MHAEYJN_concl_p31` 均可用标准三孪生干净关闭。
⇒ 不需要补证 ZLZTHIC/Lunar_deform 章节。

**(2) donor 模块的环边同样是小面（LA34/LA31 已在 shadow 跑绿）**：

| 边 | 被用声明 | 体量 | 处理 / 实测 |
|---|---|---|---|
| `LA34 ← LA18` | `periodic2_mod_p18`（+其依赖 `periodic_mod_p18`） | 12 行 | 本地复制 ⇒ 岛编 **RC=0 / 0 err / 0 sorry-decls**（66 s） |
| `LA31 ← LA18` | `periodic_mod_p18` + `periodic2_mod_p18` | 28 行 | 本地复制 **+ 补直接 import LA1/LA5/LA9/AzimBridge/LA23/LA35**（LA18 原是这些的 gateway）⇒ 岛编 **RC=0 / 0 err / 0 sorry-decls**（8 s） |
| `LA28 ← LA34` | 9 声明 | 722 行 | **不用复制**：LA34 切开后保留 import；删 farm LA27.olean 后
  `import LA28/LA31/LA34` 探针 **RC=0**，donor axioms 全标准三（`dag_probe_donor.log`） |
| `LA28 ← OdxlstcBridge` | — | — | OdxlstcBridge→LA31，LA31 切开后随之无环 |
| `LA26 ← LA27` | `SGTRNAF_p27`/`UXCKFPE2_p27`/`ne_step_mod_p27` | 72 行跨度 | 二选一：切 LA26→LA27，或在 LA27 内 private 复制 `BB_RHO_NODE_IVS_p26`+`DIST_EDGE_IN_BB_LE_2_p26`（5 声明 / **182 行**） |
| `LA18 ← LA27` | `FEKTYIY_p27`/`LKGRQUI_p27`/`mm_BBs_taustar_p27` | 234 行跨度（前两件本身仍 sorry；LA18 现有 5 处 `LKGRQUI_p27` 实例 + 2 处 `FEKTYIY_p27`） | 二选一：切 LA18→LA27（要搬 2 个 sorry 声明的位置，属编排级），或在 LA27 内 private 复制 `AURSIPD_p18` 闭包（25 声明 / **874 行**） |

**(3) proof 波现实体量**：DAG 小切 ≈ 250 行（LA38 10 + LA34 12 + LA31 28 +
LA21 139 + LA31 的 6 条直接 import + 4 条 LA21 import）；门 wrapper ~10 行；
两个大 donor = AURSIPD 874 或 LA18 切 / BB_RHO_NODE_IVS 182 或 LA26 切；
HOL 装配 ~300 行。**合计 ~1,500–2,000 行、跨 5–6 文件**，
建议拆两波（DAG+门波 → 证明波），不是单车道一笔。工单的「300–430 行」只覆盖
最后一波。

## 4. 验收点对照

| 验收点 | 结果 |
|---|---|
| 闭件数 | **0 / 1（BLOCKED）** |
| 整文件岛编 | 基线 RC=0 / 0 error / **4** sorry-decls / 无新增警告类型 |
| `declaration uses sorry` | 4（未动；无删除面） |
| 探针 | 24 件 donor 全标准三；目标仍 `sorryAx`（基线） |
| DAG 解锁可行性 | **shadow 端到端 RC=0**：LA38 去 LA18、LA21 去 LA16、LA27+import 均编译通过（§3.2） |
| 删除面 | **零**（无 patch，0 字节） |
| 陈述/签名/docstring | 逐字未动（blob md5 `ce8a81b3…` = 工作树 md5） |
| 主仓 tracked | 本车道只读、未写；期间编排者并发落库 docs/`LocalAuto15`/`LocalAuto22`（11-12 08:43–08:52），与目标/路线源无关（LA21/27/31/34/38 blob 未变） |
| `patch.diff` | 0 字节；`git apply --check` RC=128「No valid patches in input」（空补丁 git 自身拒绝） |
| 预算 | ~55 调用 / ~90 min（限 120 / 3h） |

## 5. 交付物

- `patch.diff`（0 字节，不落库）
- `dag_wave_demo.diff`（**NOT FOR LANDING**，326 行，`git apply --check` PASS）：
  §3.2/§3.3 的 DAG 切割已打成本补丁（LA38 去 LA18+本地 `azimCycle_p38`、
  LA21 去 LA16+8 件 139 行、LA34 去 LA18、LA31 去 LA18+直接 import、
  LA27 加 `import LocalAuto21`）。**不含 JCYFMRP 证明体**，且 LA38 的改名版
  会动一个 sorry 定理的陈述行（生产版应走 §3.2 的 DEF-FIX 移 def 方案）；
  仅供编排者评估/授权后改造，不要直接落库。
- `DELIVERY.md`（本文）、`Evidence.md`
- `logs/`：`baseline_la27.log`、`baseline_la27.time.log`、`probe_axioms.log`、
  `ProbeAll.lean`、`import_cycles.log`、`cycle_test.log`、
  `cycle_test_with_stale_olean.log`、`LocalAuto27_with_LA21_import.lean.txt`、
  `dependency_cost.log`、`route_scan.txt`、`mainrepo_state.log`、
  `git_apply_check.log`、`lean_path.txt`、`KitStub.lean`/`kitstub.log`、
  `GateProbe.lean`/`gate_probe.log`、`donor_copy_cost.log`，
  以及 DAG 解锁验证全套：`dag_la38.log`/`.time.log`、`dag_la21c.log`/`.time.log`、
  `dag_probe_la21.log`、`dag_la27_import.log`/`.time.log`、
  `LocalAuto21_cut_shadow.lean.txt`、`LocalAuto38_cut_shadow.lean.txt`、
  `baseline_la38.log`。
