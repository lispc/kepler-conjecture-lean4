# DELIVERY — 车道 `m1a-root-w6`（M1a 第六波：FEKTYIY 真证 + OCBICBY/UAGHHBM 侦察止损）

- 开工 HEAD：`4931f82f2bc028c75afeb515d0faafe72c57032c`；收工/打包 HEAD：**`a66781fa026cf3a9472f5b1822a039538e03db03`**（飞行中推进多次，含 la6-slice-w6 的 `4931f82f`、LA34 W7 的 `ed9c0ee1` 等）
- **kit 基座 = 开工 HEAD `4931f82f`**；`git diff --stat 4931f82f..a66781fa -- lean/Kepler/Text/LocalAuto27.lean` **为空**；kit 在 `a66781fa` 上 `git apply --check -p1` **通过**（见 Evidence §4）
- 施工目录 `/tmp/m1a-root-w6/`（27G hardlink 影子库 + 影子源码）；**本车道对主仓零写入**（收工时工作树唯一 ` M` 是并发车道的 `lean/Kepler/Text/LocalAuto6.lean`）；只用 standalone lean（toolchain 二进制 + `nice -n 19`），未跑 `lake build` / `auto_gate.sh` / 官方地图仪器；自有并发 = 1；2-strike = 0

---

## 0. 一句话结论

**闭 1 个 35 根件：`FEKTYIY_p27`（LA27）——`#print axioms` 恰 `[propext, Classical.choice, Quot.sound]`，statement `#check` 新旧逐字节相同；新增 1 条 import（`Kepler.Text.LocalAuto14`，无环，闭包 +7 模块）。** OCBICBY_p22 侦察结论：**不是浅根**，是 `Terminal.hl` 14 条 `empty_*T*` 数字空性银行 + `SCS_6I1_IMP_SCS_6T1`/`PEDSLGV2` 的塔顶；UAGHHBM_p30 按工单止损（HOL ~1595 行 RESA_TAC fork；第一步 21 合取 isScs 改写 + 四分支装配在本预算内不可靠）。

---

## 1. 闭件表

| # | 件名（35 根件表序） | 文件:行（收工文件） | 证明路径 | axioms（实测） |
|---|---|---|---|---|
| 1 | `FEKTYIY_p27`（表 #10） | `lean/Kepler/Text/LocalAuto27.lean:935` | `MMs→BBs`（asymmetry/taustar）+ `ConvexLocalFan`→`LocalFan`；`VV_SUC_EQ_RHO_NODE_PRIME_p35` 给 `ρ^[m](v p)=v(m+p)`；`CARD_V_EQ_SCS_K_p35` + `ITER_CARD_MINUS1_EQ_IVS_RN1` 定 `ivs=v(i+k-1)`；`DETER_RHO_NODE` 定 `rho=v(i+1)`；`LOFA_IMP_INANGLE_EQ_AZIM_p14` 把 `azimInFan` 化为 `interiorAngle1`；LA37 `AZIM_PI_ITER_LOCAL_FAN_p37` 在共面平面 `P` 上给每步 `azim=π`，`AZIM_COMPL_EXT` 翻转得 `azimInFan e E=π`（∀e∈FF）；`setSum` 归零 ⇒ `solLocal=2π`，与 `JKQEWGV1_p23`（`solLocal<π`）矛盾 | propext, Classical.choice, Quot.sound |

证明体 = `Work_LocalAuto27.lean:935-1094`（≈160 行，含注释）。**零新 sorry、零 sorry 搬移**；LA27 的 tactic `sorry` 5 → 4（Work 行号 311/331/495/559 的 4 处警告均非本件；基座行号为 306/326/490/554）。

### 依赖引擎实测（全部标准三，见 Evidence §6）

`AZIM_PI_ITER_LOCAL_FAN_p37`、`VV_SUC_EQ_RHO_NODE_PRIME_p35`、`CARD_V_EQ_SCS_K_p35`、`JKQEWGV1_p23`、`LOFA_IMP_INANGLE_EQ_AZIM_p14`、`AZIM_COMPL_EXT`、`DETER_RHO_NODE`、`ITER_CARD_MINUS1_EQ_IVS_RN1`、`localFan_p2.of_LocalFan_noIso`、`coplanar_eq_coplanar_alt` 均 `[propext, Classical.choice, Quot.sound]`；`range_periodic_image_p23` 为 `[propext, Quot.sound]`。

### 数学骨架（给复核者）

共面 ⇒ 存在过 0 的平面 `P` 含全部顶点（`Coplanar ↔ CoplanarAlt`，`Plane` 即 `PlaneP_p37`）。`AZIM_PI_ITER_LOCAL_FAN_p37`（l = k+1）给
`azim 0 (v(i+1)) (v i) (v(i+2)) = π`（i<k）。以 `AZIM_COMPL_EXT` 换向得 `azim 0 (v i) (v(i+1)) (v(i+k-1)) = π`。而 `azimInFan (v i, v(i+1)) E = interiorAngle1 0 FF (v i) = azim 0 (v i) (v(i+1)) (ivs) `，且 `ivs = v(i+k-1)`（轨道 + ncard=k）。故所有 dart 的 `azimInFan = π`，`solLocal E FF = 2π + Σ(π−π) = 2π`，与 `JKQEWGV1_p23` 的 `< π` 矛盾。索引先按 `i<s.k` 证明，再用 `i % s.k` 折叠（`setSum` 只需在 FF 上逐点为零）。

---

## 2. 侦察工单

### 2.1 `FEKTYIY_p27` — 已闭（w3 估计 ~150 行，实际 164 行）

w3 的判断成立：引擎 `AZIM_PI_ITER_LOCAL_FAN_p37`（LA37）标准三，LA37 闭包不含 LA27，可无环 import。实际用了**一个 import**：`Kepler.Text.LocalAuto14`（它已 import LA37，并额外提供 `LOFA_IMP_INANGLE_EQ_AZIM_p14`）。LA14 闭包（71 模块）不含 LA27/LA25/LA35/LocalConcl；LA27 闭包 79 → 86（+7：LA14、LA37、LA6、ConicCapVolume、PolyAuto1、V3Coe、V3CoeAttr）。LA14 在本车道施工期间被并发车道 `la14-boundary-w13` 修改并已随 HEAD 落库，所用引理声明未变（见 §5 风险）。

### 2.2 `OCBICBY_p22`（LA22）— 侦察：**tower，不是可攻根**

- 语句 = 14 路合取 `scsArrowV39 {scs_6T1/5T1/4T1..4T5/3T1..3T7} ∅`（`LocalAuto22.lean:2674`）。
- HOL 证法（OCBICBY.hl:4755-4778）只有两步：`REPEAT (GMATCH_SIMP_TAC pos_imp_scs_arrow_empty); BY(REWRITE_TAC arrow_rewrite_list)`。本文件已有等价已证 `pos_imp_scs_arrow_empty_p22`（`MMsV39 s = ∅ ↔ arrow {s} ∅` 方向的 `scs_arrow_sing_empty_p22` 也已证），所以**装配面是便宜的**；真正的缺口是 `arrow_rewrite_list` 的 14 个输入：
  - `Terminal.empty_3T1..empty_3T7`、`empty_4T1..empty_4T5`（12 条）在 `reference/flyspeck/text_formalization/local/terminal.hl:2558-3331`，**Lean 全仓无对应声明**；
  - `empty_5T1_p22` / `empty_6T1_p22` 在 LA22 内已声明但**都是 sorry**（`LocalAuto22.lean:2102/2107`）；
  - 同章还有 `scs_6T1_generic_p22` / `scs_5T1_generic_p22`（sorry）、`SCS_6I1_IMP_SCS_6T1`（NEEDS `SCS_6M1_IMP_SCS_6T1` + `PEDSLGV2`）。
  - 每条 `empty_*T*` 的 HOL 体是 `taustar_taum(_dfun)` + `FUNLIST_EXPLICIT` + `get_main_nonlinear "<idv>"` 的数字不等式（例如 `empty_3T1` 用 `get_main_nonlinear "3603097872"`，`empty_3T7` 用 `"2468307358"`），依赖 Terminal/nonlinear 车道；LA38 的 `taustar_taum` 自身仍有 `tau3_taum` hole（`LocalAuto38.lean:3107` BLOCKED 注记）。
- **结论**：单独闭 OCBICBY 不可能绕开 Terminal 银行；建议作为「Terminal.empty_*T* 银行 + `taustar_taum_dfun` 桥」独立车道，先按 3T1→3T7→4T1..4T5 顺序出 12 条 `0 ≤ taustar` 件，再一行装配 OCBICBY。**本波未消耗证明预算**。

### 2.3 `UAGHHBM_p30`（LA30）— 止损（未尝试证明）

- 语句（`LocalAuto30.lean:1204`）：`scsArrowV39 {s} {t | t ∈ subdivV39 s i j c}`，含 `¬s.J i j`、`a≤c≤b`、adjacent-hedge、`c≠am`、`3<k`。
- HOL 体 `UAGHHBM.hl:2501-4095`（**~1595 行**）：四分支 fork（`c≤a` / `c≤am` / `c<bm` / `c<b` / else）+ 两支 restriction 的 `is_scs_v39` 重写（2537-2545 起是单段 `RESA_TAC` 大 bash，含 `override`/`PERIODIC_PSORT`）。
- 缺口（实测）：
  1. **21 合取 isScs 改写**：`isScsV39 (restrictionCs1V39 s i j c)` / `(restrictionCs2V39 …)` **全仓不存在**（`grep` 只有 NEEDS 注记）。cs2 只动 `a`/`am`，但 `Periodic2`/对称/对角/ncard 预算四类仍要 `override` 簿记（psort 周期/对称/对角、hedge 保 ncard 不增）；cs1 还要动 `b`（k=3 `<4`、k>3 `≤cstab`、`J` 的 b 值、ncard）。
  2. **四分支装配**：LA30 Sections D-G 的索引引理已在位（`BBINDEX_EQ_SUBDIVISION_p30`、`MM_IS_NOT_2EMPTY_*` 等），但 fork 装配尚未写。
- 成本估计：两条 restriction isScs ≈ 300–600 Lean 行（含 5–8 个 psort/override 私助件），fork 装配 ≈ 100–250 行；在 120 调用/3h 的剩余额度内不可靠 ⇒ **如实止损**（2-strike = 0，未起证明）。给下一手的最小第一步：
  1. `psort k (i,j) = psort k (j,i)`、`Periodic2 f k → Periodic2 (override f k u d) k`、`psort k u = psort k (i,i) → u.1%k = u.2%k`；
  2. `isScsV39 (restrictionCs2V39 s p q c)`（假设 `hs`、`p%k≠q%k`、`¬s.J p q`、`s.a p q ≤ c`、`c ≤ s.bm p q`、adjacent-hedge）；
  3. cs1 同构（额外 `c < s.bm p q` 分支给 `bm` override 的 `a≤am≤bm≤b` 链）。

### 2.4 余量候选（按 m1a-twin 表逐条排掉，均非浅件）

| 候选 | 排除理由（实测） |
|---|---|
| `SCS_6I1_BERAK_BY_CSTAB`（LA20:1647） | 依赖 `SCS_6I1_IMP_SCS_6T1`（同文件 sorry）← `SCS_6M1_IMP_SCS_6T1` + `PEDSLGV2`（LocalAuto1, proof pending） |
| `LFLACKU_p23`（LA23:303） | `scs3I1→∅` 需 `taustar_taum_dfun`/`FUNLIST_EXPLICIT` 桥 + `TAUM_STD_POS_p23`（LA23:292 sorry） |
| `SCS_5M2_IMP_SCS_5T1_p29`（LA29:3651） | HOL「terminal-nonlinear inequality machinery」（5M2 全 diag `>cstab` 实现 5T1 负 taustar） |
| `MM_4I2_IMP_4T2_4T1_p33` / `SCS_4I1_IMP_SCS_4I2_p33`（LA33） | ARDBZYE 叶子：前者需 `EDGE_EQ_2_4I2_*` 全 sorry；后者需 `RRCWNSJ`/`JCYFMRP_V3`/`JLXFDMJ`/`XWNHLMD_MM` + `FUNLIST_EXPLICIT` |
| `SCS_4I2_IMP_SCS_4T1_p33` | 工单已勘：空真 |
| `JCYFMRP_p27` / `TFITSKC*_p27` | `CUXVZOZ` 链（`p21_anchor` + general_482） |
| LA28 三件 / LA32 三件 / `URRPHBZ2` | 前波已勘 tower/阻塞 |

---

## 3. 失败件与原因

**无「试了没过」件**（2-strike = 0）。OCBICBY / UAGHHBM / 余量候选均为侦察后主动止损，未消耗证明重试。

---

## 4. per-file kit 与删除面核对

| kit | 增/删（git diff --stat） | 删除面（逐行核对） | apply-check |
|---|---|---|---|
| `kit-LocalAuto27.diff` | **+169 / −4** | 仅 4 行：① 头部 FILE MAP 过时行 `Section G (FEKTYIY): FEKTYIY_p27 (sorry).`；② `  sorry`（被闭件 body 行）；③–④ 两行过时 `-- DISCHARGES: NEEDS …` 注释。**无其它删除，无 sorry 搬移** | ✅ `git apply --check -p1` @ `a66781fa` |

- roundtrip：kit 应用到 `4931f82f` 的 `LocalAuto27.lean` 后与 `Work_LocalAuto27.lean` **逐字节相同**（Evidence §4）。
- 新增声明：1 条 import（`Kepler.Text.LocalAuto14`，附 4 行说明注释）+ 证明体；**无新公共/私有声明名**，无新 `sorry`。
- statement 冻结：`#check @FEKTYIY_p27` 新旧输出**逐字节相同**（Evidence §5；仅 axioms 行不同）。
- **双环境 axioms 复核**：① 影子库（开工时 olean 快照）编译 + probe；② **当前 HEAD `a66781fa` 的新鲜 olean 全集**（27G hardlink 镜像，`-o` 输出到 /tmp）重编 Work + probe。两处 `FEKTYIY_p27` 均恰 `[propext, Classical.choice, Quot.sound]`。
- **端到端锥出口验证**：当前 HEAD 源码的 `LocalAuto18`（EXIT=0，17s，直接消费者）与 `LocalConcl`（13969 行，EXIT=0，55s）均在新 LA27 olean 上全量重编通过；`LocalConcl` 内建 `#print axioms FEKTYIY_discharged` 实测 **`[propext, choice, Quot.sound]`**（改前 sorryAx）——锥出口已翻标准三。

---

## 5. 预算自报

- 工具调用：约 **90 次**（侦察/读 ≈35，FEKTYIY 证明迭代 6 次编译，probe ≈10，kit/roundtrip/镜像/文档 ≈20，其余 git/grep/python）。
- 墙钟：约 **1 小时 30 分**（01:38–02:05 CST）。
- 自有并发：1（lean 前台串行）；未跑 `lake build` / `auto_gate.sh` / 官方地图仪器；主仓写入 0。
- 2-strike：**0 次**（FEKTYIY 的 6 轮编译均为机械修正：Section-H 辅助件声明顺序、`obtain` 消费 hBB、`_p2` defeq 桥、`periodic_mod_eq_p23` 方向，无证明路线重试）。

---

## 6. 风险与交班

1. **LA14 是活跃车道**：施工期间 `lean/Kepler/Text/LocalAuto14.lean` 被 `la14-boundary-w13` 修改并已随 HEAD 落库；本件依赖的 `LOFA_IMP_INANGLE_EQ_AZIM_p14`（LA14:3578）声明与证明仍在。若该车道日后改名/删此引理，`kit-LocalAuto27.diff` 的证明需同步（statement 不受影响）。可选替代：把该恒等式（或 `localFan_p2` 桥 + `interiorAngle1` 展开）作为 LA5/LA23 的上游件重证，去掉 LA14 依赖。
2. **import 面加宽**：LA27 闭包 79 → 86 模块（+LA14、LA37、LA6、ConicCapVolume、PolyAuto1、V3Coe、V3CoeAttr）。已实测无环（LA14 闭包不含 LA27/LA25/LA35/LocalConcl）。代价：LA27 单独构建要先建 LA14/LA37/LA6（均在 HEAD 已建）。
3. **影子库新鲜度**：FEKTYIY 的两个 axioms 证据分别基于开工快照与收工 HEAD 镜像；两者一致。集成后建议在 `lake build` 后对 `FEKTYIY_p27` 与 `FEKTYIY_discharged` 再各跑一次 `#print axioms`（后者应随本件从 sorryAx 翻为标准三）。
4. **`_p2` defeq 依赖**：证明依赖 `rhoNode1 = rhoNode1_p2`、`ivsRhoNode1 = ivsRhoNode1_p2`、`interiorAngle1 = interiorAngle1_p2` 的 `rfl`  defeq（LA1 与 LA2 的同构定义）。若上游统一/改写这些定义，需把 `hivs`/`hrho`/`hin` 三处桥改为显式引理。
5. **HEAD 漂移**：收工 HEAD `a66781fa`；`LocalAuto27.lean` 自 `4931f82f` 起零改动。若集成前再推进，只需重跑 `git apply --check -p1`（目标文件当前无并发车道占用）。
