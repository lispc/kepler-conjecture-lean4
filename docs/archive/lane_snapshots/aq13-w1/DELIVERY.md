# DELIVERY — 车道 aq13-w1（LA33 ARDBZYE 箭头链收口）

- 主仓：`~/repos/kepler-conjecture-lean4`
- 工单 HEAD：`6bad5c20`；实测会话期间编排者 docs 落库 `c229e6ea`（续996，**仅 docs/priority-queue.md +19/−5**）。
- 代码区未漂移：`lean/Kepler/Text/LocalAuto33.lean` 在 `6bad5c20..c229e6ea` 无改动；工作副本与仓内文件逐字节相同（`cmp` 通过）。
- 结论：**0/4 闭合；四件全部 BLOCKED（上游 terminal 形变债），另交 6 件/188 行零 sorryAx 备料（不入 kit）。**
- 主仓 tracked 零改动、仓内零未跟踪文件（`git status --porcelain` = 0 行）。

---

## 1. 逐件表（件名 / HOL 行段 / HOL 证法 / 状态 / 精确缺口）

| # | 件（LocalAuto33 @HEAD） | HOL（`scripts/local/ARDBZYE.hl`） | HOL 证法一句 | 状态 |
|---|---|---|---|---|
| 1 | `EDGE_EQ_2_4I2_p33`（theorem :2396，`:= sorry` :2399） | :1965-2116 | 为 `CUXVZOZ` 备全部前提（`MMS_IMP_BBS` / `BB_VV_FUN_EQ` / `BB_RHO_NODE_IVS` / `SCS_4I2_3_LE_A` / `SCS_4I2_STRAIGHT` / `SCS_DIAG_4_CASES` / `EXPAND_DIAG_4` 等）后在 **:1984 `MP_TAC CUXVZOZ`**，`p1 = i+1`、`k = 4`、`s = scs_4I2` 实例化；结论即 `dist(v(i+1),v(i+2)) = 2` | **BLOCKED** |
| 2 | `EDGE_EQ_2_4I2_ALL_p33`（:2442，`:= sorry` :2445） | :2282-2337 | 四个实例：`EDGE_EQ_2_4I2_3/2/1`（:2289/:2292/:2295）+ `EDGE_EQ_2_4I2`（:2297），再用 4-周期把 `∀ i'` 的四条边归到这四个读数 | **BLOCKED** |
| 3 | `MM_4I2_IMP_4T2_4T1_p33`（:2450，`:= sorry` :2453） | :2339-2437 | `MATCH_MP_TAC ASSUME_MIN_DIAG` 后二分：`=3` 支 → `DIST_DIAG_2_CASES_EQ_3` → 两对角都 3 → `BBs 4T2` → `XWNHLMD_MM`；`3<` 支 → **:2446 `MP_TAC EDGE_EQ_2_4I2_ALL`** → 全边 =2 → `BBs 4T1` → `XWNHLMD_MM`（:2448） | **BLOCKED（唯一缺口 = #2）** |
| 4 | `SCS_4I2_IMP_SCS_4T1_p33`（:1817，`:= sorry` :1820） | :1357-1437 | `RRCWNSJ`（generic）+ `JCYFMRP_V3`（∃ 紧边）+ `JLXFDMJ`（紧边沿环传播，`scs_M = ∅`）+ `XWNHLMD_MM`（:1373/:1376/:1379/:1382） | **BLOCKED** |

### 精确缺口（逐件）

**#1 `EDGE_EQ_2_4I2_p33`**
- 目标（逐字）：`dist (v (i + 1)) (v (i + 2)) = 2`（`v ∈ MMsV39 scs4I2`、`scsDiag 4 i j`、`3 ≤ dist (v i) (v j)`、`3 < dist (v (i+1)) (v (j+1))`）。
- 缺 API：`CUXVZOZ`（Lean `Kepler.Text.CUXVZOZ_concl`，`LocalAuto1.lean:4967`，body = `sorry`）。实测：
  `'Kepler.Text.CUXVZOZ_concl' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`。
- 真孪生 `CUXVZOZ_p21`（`LocalAuto21.lean:2071`）**不在 `LocalAuto33` 的 import 闭包**（probe：`Unknown identifier 'Kepler.Text.CUXVZOZ_p21'`），且其 body 仅调用 `general_482_deformation_p21`（`LocalAuto21.lean:2046`，body = `sorry` @:2066；HOL `CUXVZOZ.hl` 640 行；归档 triage 记其 7 条前置全 sorry）。`CUXVZOZ_discharged`（LocalConcl）同样不在闭包且经该债。
- 非空洞性证据（归档 `docs/archive/lane-archives/la33-straight-w1/DELIVERY.md` §2.5，本波未重跑）：随机搜索存在满足 4I2 a/b 表、`d02 ∈ [3,3.01] < d13` 的四点构型（边 2.42/2.05/2.31/2.24，对角 3.008/3.356）⇒ 纯度量约束推不出「边 = 2」，该支确需 terminal 形变（`BBprime` 极小性）内容。

**#2 `EDGE_EQ_2_4I2_ALL_p33`**
- 目标：`∀ i', dist (v i') (v (i' + 1)) = 2`。
- 缺 API：`EDGE_EQ_2_4I2_1_p33`（:2421，sorry）、`_2_p33`（:2428，sorry）、`_3_p33`（:2435，sorry）与 #1。其中 `_1` 的 HOL 证明在 :2140 用 `CJBDXXN`（与 `CUXVZOZ` 同根 `general_482`）；闭包内 grep `EDGE_EQ_2` / `CJBDXXN` / `general_482` 无 clean 孪生。
- 实测（基线）：四条均 `depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`。

**#3 `MM_4I2_IMP_4T2_4T1_p33`**
- 目标：`MMsV39 scs4T1 ≠ ∅ ∨ MMsV39 scs4T2 ≠ ∅`。
- 其余前置实测全 standard three（与工单侦察一致）：`ASSUME_MIN_DIAG_p33`、`SCS_4I2_3_LE_A_p33`、`SCS_4I2_STRAIGHT_ALL_p33`、`DIST_DIAG_2_CASES_EQ_3_p33`、`SCS_DIAG_ADD1_p33`、`BB_VV_FUN_EQ_p26`、`XWNHLMD_MM_p33`、`MMs_imp_BBs_p33`、`diag_pair_cases_p33`、`SCS_4I2/4T1/4T2_IS_SCS_p33`、`SCS_4I2/4T1/4T2_BASIC_p33`。
- 唯一缺口：`EDGE_EQ_2_4I2_ALL_p33`（HOL :2446）⇒ 随 #2 阻塞。

**#4 `SCS_4I2_IMP_SCS_4T1_p33`**
- 目标：`MMsV39 scs4T1 ≠ ∅`（`v ∈ MMsV39 scs4I2`、`∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)`）。
- 缺 API（实测原文）：
  - `'Kepler.Text.JCYFMRP_V3_p29' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`（`LocalAuto29.lean:3601` body = `sorry`）；
  - `'Kepler.Text.JLXFDMJ_p27' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`（`LocalAuto27.lean:559` body = `sorry`；其 HOL 证明吃 `CQAOQLR`，Lean `CQAOQLR_concl` = `LocalAuto1.lean:3684` body = `sorry`，实测带 sorryAx）；
  - `'Kepler.Text.RRCWNSJ_p26' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`（`LocalAuto26.lean:833`）——**但这一件可绕**：k=4 用 clean 的 `GSXRFWM1_p33`（实测 standard three）。
- 剩余数学内容 = 「全对角 > cstab ⇒ 全边 = 2」的 `JCYFMRP_V3`（∃ 一条紧边）+ `JLXFDMJ`（紧边传播）两段；备料 2/4（见 §2）已把「全边 =2 ⇒ MMs 4T1 ≠ ∅」整段证掉。

---

## 2. 备料（`Kit-draft-aq13-w1.lean`，**不入 kit、未改仓**）

188 行，6 个公开件 + 5 个 private 助手，整文件岛编 **RC=0 / 0 error**，全部 `#print axioms = [propext, Classical.choice, Quot.sound]`（零 sorryAx；文件内无 `:= sorry`）。

| 备料件 | 行 | 作用 |
|---|---|---|
| `la33aq13_BBs_4T2_of_diag3` | 70 | 两对角都 =3 ⇒ `BBsV39 scs4T2 v`（表值 `4T2.b` 在 diag=3 / edge=2h0 / same=0） |
| `la33aq13_BBs_4T1_of_edges2` | 97 | 全边 =2 ⇒ `BBsV39 scs4T1 v`（`4T1.b` 在 edge=2 / diag=6 / same=0） |
| `la33aq13_MM_4T2_of_diag3` | 137 | 上一件 + `XWNHLMD_MM_p33` ⇒ `MMsV39 scs4T2 ≠ ∅` |
| `la33aq13_MM_4T1_of_edges2` | 145 | 上一件 + `XWNHLMD_MM_p33` ⇒ `MMsV39 scs4T1 ≠ ∅` |
| `la33aq13_MM_4I2_eq3_branch` | 153 | #3 的 **`=3` 支整支**（min-diag 归约 + `DIST_DIAG_2_CASES_EQ_3` + 备料 3） |
| `la33aq13_MM_4I2_of_ALL` | 168 | #3 的**整件归约**：把 `EDGE_EQ_2_4I2_ALL` 作为唯一具名孔（`hALL`）代入，`ASSUME_MIN_DIAG` 后两支全闭 |

private 助手：`la33aq13_per_mod4`（4-周期取模）、`la33aq13_b_same`、`la33aq13_b_diag`、`la33aq13_b_edge`（`csAdj` 三分类表值）、`la33aq13_diag_dist`（对角距离读数）。

**用法（下一波）**：`general_482`/`CUXVZOZ` 债一旦清掉（或 #1/#2 以任何方式闭合），#3 直接由 `la33aq13_MM_4I2_of_ALL` 实例化 `EDGE_EQ_2_4I2_ALL_p33` 得到；#4 只需再补 `JCYFMRP_V3`+`JLXFDMJ` 产生 `∀ i, dist (v i) (v (i+1)) = 2`，其余由 `la33aq13_MM_4T1_of_edges2` 收口。

---

## 3. 搬债审计（新证明/备料引用的每个件）

新增引用（备料内）逐个 `#print axioms` 实测，**全部 = `[propext, Classical.choice, Quot.sound]`**：
`MMs_imp_BBs_p33`、`SCS_4I2_3_LE_A_p33`、`SCS_DIAG_ADD1_p33`、`DIST_DIAG_2_CASES_EQ_3_p33`、`diag_pair_cases_p33`、`SCS_4I2_IS_SCS_p33`、`SCS_4T1_IS_SCS_p33`、`SCS_4T2_IS_SCS_p33`、`SCS_4I2_BASIC_p33`、`SCS_4T1_BASIC_p33`、`SCS_4T2_BASIC_p33`、`XWNHLMD_MM_p33`、`ASSUME_MIN_DIAG_p33`、`b_diag_4I2_p33`。
**没有一个 sorried 件被备料消费**（目标四件本身除外，且备料不引用它们）。

被判定不可引用的 sorried 件（搬债闸）：`CUXVZOZ_concl` / `CJBDXXN_concl` / `general_482_deformation_p21` / `RRCWNSJ_p26` / `JCYFMRP_V3_p29` / `JLXFDMJ_p27` / `CQAOQLR_concl` / `EDGE_EQ_2_4I2_1/2/3_p33`。

地图核查（`docs/e2e-reachability-map.tsv`）：`MM_4I2_IMP_4T2_4T1_p33` 与 `SCS_4I2_IMP_SCS_4T1_p33` 在锥内（工单已注）；`EDGE_EQ_2_4I2*` 为新增名字，未新增任何 sorried 声明（本波零改动）。

---

## 4. 勘误（工单/台账 vs 机器证据）

1. **工单 §1.3 的侦察只覆盖 #3 的即时前置**：五件（`XWNHLMD_MM`、两条 `STRAIGHT`、`ASSUME_MIN_DIAG`、`DIST_DIAG_2_CASES_EQ_3`）确为 standard three，但 #3 的 `3<` 支唯一外部依赖是 `EDGE_EQ_2_4I2_ALL_p33`，而该件 = #2，卡 `CJBDXXN → general_482_deformation_p21`。
2. **目标文件自述已记该判断**（`LocalAuto33.lean:148-152`）：“`MM_4I2_IMP_4T2_4T1_p33` stays: its `3 < dist` branch needs `EDGE_EQ_2_4I2_ALL_p33`, i.e. the `CJBDXXN`/`general_482_deformation` check-completeness leg (LocalAuto21, outside this file's import closure)”。
3. **工单 §1.4 的 “#4 消费 ear_acute_p33 + #1/#2” 与 HOL 实引不符**：`ARDBZYE.hl:1373-1382` 实引 `RRCWNSJ` / `JCYFMRP_V3` / `JLXFDMJ` / `XWNHLMD_MM`；`ear_acute` 只经 `SCS_4I2_STRAIGHT` 进入 #3，不进入 #4。归档 triage `docs/archive/lane-archives/cone-text-triage-w1/RANKED.md:44` 已记同一勘误。
4. **`docs/priority-queue.md` 续996 ② “MM_4I2 真实可发”**：仅在 `EDGE_EQ_2_4I2_ALL` 已闭的前提下成立；本波实测该前提卡 `general_482` 债，故 #3 实际不可发（前置就位 ≠ 整件可发）。
5. 工单行号 `:2396/:2442/:2450/:1817` 与 HEAD 一致（分别是四个 theorem 的起始行；`:= sorry` 在 :2399/:2445/:2453/:1820）。

---

## 5. 交付清单与自检

`$S = ~/c17_backup/lane_snapshots/aq13-w1/`

- `LocalAuto33-fixed.lean`：与 HEAD 逐字节相同（本波零闭合、零改动；`cmp` 通过）。
- `patch.diff`：**单 hunk 自替换 no-op**（旧/新行文本相同），`git apply --check` PASS；`patch -p1` 应用后文件与 HEAD 逐字节相同（已在 `/tmp/aq13-w1/applytest/` 验证）。之所以不用 0 字节文件：`git apply --check` 对空文件报 `No valid patches in input`。
- `Kit-draft-aq13-w1.lean`：备料（§2），RC=0，未入 kit。
- `Evidence.md`：全部读数/探针原文。
- `logs/`：`base.log`、`final.log`、`probe1-5.log`、`draft1-4.log`、`draftprobe*.log`。

自检读数：
- 整文件岛编：**RC=0 / 0 error / 9 条 `declaration uses \`sorry\`` / 9 条 `:= sorry`**（与基线一致，未动任何 sorry 面）。
- 目标四件基线 `#print axioms`：全部 `[propext, sorryAx, Classical.choice, Quot.sound]`（未改善，如实）。
- `git status --porcelain`：0 行；`git diff --stat`（代码区）：空。

---

## 6. 预算自报

- 工具调用约 60 次（≤120）；墙钟约 35 min（≤3h）。
- 未做任何 `lake build` / `auto_gate.sh` / 地图仪器；仅 `lake env lean` 单文件岛编，串行一次一进程。

## 7. 下波工单建议（按杠杆排序）

1. **清 `general_482_deformation_p21`**（`LocalAuto21.lean:2046`，640 HOL 行；或先做 k=4 专用的 terminal-edge 引理：`scs4I2` + 显式 side conditions → `dist(v p1)(v(p1+1)) = 2`）。这是 #1/#2/#3 的共同唯一根；`LocalAuto28` 的形变引擎库（`DEFORMATION_*`/`V3_DEFOR_*`，含大量已证引擎，全文 8 处 sorry）与 `CUXVZOZ_p21` 的接线已就位，只差 giant 本体。
2. **清 `JCYFMRP_V3_p29` + `JLXFDMJ_p27`（+`CQAOQLR_concl`）**，或只做 k=4 的「∃ 紧边 + 紧边传播」两段；RRCWNSJ 用 clean 的 `GSXRFWM1_p33` 替代。
3. 上述任一到位后，直接复用本包 `Kit-draft-aq13-w1.lean` 的 6 件收口 #3/#4，无需重写粘合。
