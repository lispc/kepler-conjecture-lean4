# DELIVERY — 车道 `la34-hm2-w1`（LA34 TWO_CASES 去污 + W2 续波）

- 日期：2026-11-04 · 工作区：`/tmp/la34-hm2-w1/` · 产物：`~/c17_backup/lane_snapshots/la34-hm2-w1/`
- 基线：开工 HEAD `7eca6658`，LocalAuto34 内容与 `4ffbb13a`（W1 落库）逐字一致；收工时
  HEAD 已前移到 `13b47924`（期间他车道仪器/la14 波 7/LA7 落库，未触碰 LocalAuto34：
  `git log -1 -- lean/Kepler/Text/LocalAuto34.lean` = `4ffbb13a`，工作区该文件与 HEAD 零 diff）。
- 纪律：零 `lake build` / 零 `auto_gate` / 零官方地图；全程 `nice -n 19 lean`（standalone，
  `LEAN_PATH = lake env printenv LEAN_PATH` 11 项）；自有 lean 并发 1；主仓本车道零 tracked 改动。

## 0. 一句话结论

`HYPER_MM_COLLINEAR_TWO_CASES_p34` **已闭**（#print axioms 恰标准三），LA28 四支 baseline
公开件由 `sorryAx` 污染面 **实测转净**（恰标准三）；W2 续波闭 **4 件** dist-le 底座
（并连带 5 支既有下游证明件转净），own-sorry **49 → 44**；`kit-hm2.diff` +90/−10
（删除面 = 5 条 sorry + 5 行过时 NEEDS 注记），apply-check PASS @HEAD `13b47924`，
应用到干净 base 与 `WorkClean.lean` 逐字节一致，终态编译 RC=0 / 0 error。

## 1. 波 1：TWO_CASES 去污（最高优先）

### 1.1 HYPER_MM 族清册（grep 实测，`logs/hyper_mm_grep.txt`）

全树 `HYPER_MM` 仅两条定理声明，均在 `lean/Kepler/Text/LocalAuto34.lean`：

| 件 | 状态 |
|---|---|
| `HYPER_MM_COLLINEAR_p34`（:1231） | W1 已闭（`4ffbb13a`） |
| `HYPER_MM_COLLINEAR_TWO_CASES_p34`（:3621） | **本波闭** |

其余命中均为 LA28 注释/私助件的说明文字（不是定理，无需处理）。

### 1.2 闭法（index shift + periodicity）

由已闭 `HYPER_MM_COLLINEAR_p34` 以 `l ↦ l+k-1` 重索引，交换 `(v1,x1) ↔ (v2,x2)`：

- `hper : w ((l+k-1)+1) = w l` 由 `MMs_periodic_p34`（`hBB.2.1` 包装）得到；
- 调用 `HYPER_MM_COLLINEAR_p34 s k (l+k-1) w v2 v1 x2 x1 x6 hkk hs hmw hk hlk (by rw [hper, hl]) hx2 hx1 (by rw [norm_sub_rev]; exact hx6)`；
- 取回的 `¬Collinear {0, v2, v1}` 经集合交换转回 `{0, v1, v2}`；顺序/正性分量交换。

与 LA28 早已使用的私助件 `w5cD_hyperMM_collinear_TWO_CASES_p28`（LocalAuto28:1102）
同一构造，本波把它落到 LA34 公表面。

### 1.3 公理面原文（`logs/final_work.log` / `logs/ax_w2_final.log`）

```
'Kepler.Text.HYPER_MM_COLLINEAR_TWO_CASES_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2. LA28 4 支污染面：实测可解

验证口径（不经 `lake build`，直接内核公理面）：

1. 把本车道 `Work.lean` 以模块名 `Kepler.Text.LocalAuto34` 编译成临时 olean
   （`lean -o root/Kepler/Text/LocalAuto34.olean`；其余 27G Kepler olean 用 symlink 影子根，
   不写主仓 `.lake`）；
2. 对**未改动的** `lean/Kepler/Text/LocalAuto28.lean`（来自主仓 HEAD）用该影子根重编译为
   `LocalAuto28.olean`；
3. `#print axioms` 四支 baseline 公开件（探针源：`Axioms.lean`）。

| 件 | 打补丁前（主仓 .lake olean，`logs/ax_la28_4_baseline.log`） | 打补丁后（`logs/ax_la28_4_final.log`） |
|---|---|---|
| `DEFORMATION_DIST_LE_MK_A_p28` | `[propext, sorryAx, Classical.choice, Quot.sound]` | **`[propext, Classical.choice, Quot.sound]`** |
| `DEFORMATION_DIST_LE_V3_DEFOR_B_MK_p28` | 同上（带 sorryAx） | **恰标准三** |
| `DIST_V3_DEFOR_EDGE_SUC_p28` | 同上（带 sorryAx） | **恰标准三** |
| `DEFORMATION_V3_DEFOR_NOT_IN_V_MK_p28` | 同上（带 sorryAx） | **恰标准三** |

归因：四支的源码直接消费 `HYPER_MM_COLLINEAR_TWO_CASES_p34`
（LA28:741 / 895 / 947 / 1183）；本波 W2 的 4 个 p34 定理名在 LocalAuto28 全文 **0 命中**，
且 LA28 源未改动。故 4 支的 sorryAx 唯一来源就是该件；闭掉后四支全部恰标准三，
污染面 **完整可解**。

## 3. 波 2：W2 dist-le 族 4 件（scout W2 波，锥 0 底座层）

| # | 件 | 锥 | 状态 | 公理面 | 本轮闭法 |
|---:|---|---:|---|---|---|
| 1 | `DEFORMATION_DIST_LE_V3_DEFOR_A_p34` | 0 | **闭** | 恰标准三 | `HYPER_MM_COLLINEAR_p34` 取 `0<x1,x2,x6,¬Collinear` → `EXISTS_SMALL_LE_CONST_p34`（c = s.a l j）|
| 2 | `DEFORMATION_DIST_LE_V3_DEFOR_A_SUC_p34` | 0 | **闭** | 恰标准三 | 同上（hbound 仅换 `(l+1)%k` 写法）|
| 3 | `DEFORMATION_V3_DEFOR_NOT_IN_V_p34` | 0 | **闭** | 恰标准三 | 分 residue 情形：等 residue 用 `modFold` 把 `w i` 折成 `v2`，再用 `UPS_X_POS_SEG_C_p34 + EYYPQDW_NORMV3_p17`（若 `deform = v2` 则 `x2 - t = x2`，矛盾）；不等 residue 用 `w5cC2_w_inj_p34` 得 `w i ≠ v2`，再由 `EXISTS_SMALL_LE_CONST_p34`（c=0）|
| 4 | `DEFORMATION_V3_DEFOR_NOT_IN_V_V1_p34` | 0 | **闭** | 恰标准三 | 同 #3 的不等 residue 支，用 `EXISTS_SMALL_LE_CONST_V1_p34`（对称区间）|

公理面原文（`logs/final_work.log`）：

```
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_A_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_A_SUC_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_V3_DEFOR_NOT_IN_V_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_V3_DEFOR_NOT_IN_V_V1_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.1 连带转净（既有已证件的 sorryAx 链被切断，5 支）

这些件本身体已证，但此前经父件吃 `sorryAx`；本波后 `#print axioms` 恰标准三
（`logs/ax_downstream_final.log`，5/5，零 sorryAx）：
`DEFORMATION_DIST_LE_V3_DEFOR_A_COM_SUC_p34`、
`DEFORMATION_V3_DEFOR_NOT_IN_V_COM_p34`、`..._COM_V1_p34`、`..._COM_EQ_p34`、`..._COM_EQ_V1_p34`。

### 3.2 W2 未取 4 件（诚实定位，未烧预算）

`DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_p34`（球壳三角不等式 + `EXISTS_SMALL_LT_CONST`，机械）、
`DEFORMATION_DIST_LE_2_p34`（`2 ≤ s.a l i` + `EXISTS_SMALL_LE_CONST` c=2）、
`DEFORMATION_V3_DEFOR_EDGE_p34`（骑 DIST_LE_2 的大件）、
`DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_p34`（L 级）。建议下一波先清前两件（已无新前置），
再上 EDGE/BLL_COM；TWO_CASES 塔 19 件维持 scout W6 序。

## 4. own-sorry 账

| 文件 | bare sorry |
|---|---:|
| base（= HEAD `13b47924` 的 LocalAuto34，内容自 `4ffbb13a` 未变） | **49** |
| `WorkClean.lean`（本 kit 应用后） | **44** |
| 删除面 | 5 条 `sorry` + 5 行过时 NEEDS 注记（A_p34 的「still sorried」注释） |
| 新增行含 sorry | 0 |

## 5. 验收清单（全部实测）

| 项 | 结果 |
|---|---|
| `git apply --check kit-hm2.diff` @ HEAD `13b47924` | **PASS** |
| apply 到干净 base 后 vs `WorkClean.lean` | **逐字节一致**（`diff -q` 静默） |
| 陈述冻结 | 179/179 原定理签名逐字同（脚本比对；公共 120 件零变） |
| import 面 | 3 行不变（LocalAuto1 / LocalAuto17 / Mathlib） |
| 新增公开声明 | **0**；新增 1 条 private 助件 `w5cC2_w_inj_p34`（铁律前缀） |
| diff 规模 | +90 / −10（删除面恰 5 sorry + 5 注记行） |
| `WorkClean.lean` 编译 | RC=0 / 0 error（`logs/final_workclean.log`） |
| `Work.lean`（+10 条 axioms probe）编译 | RC=0 / 0 error，10/10 恰标准三，零 sorryAx（`logs/final_work.log`） |
| `Work.lean` / `WorkClean.lean` | 4582 / 4566 行 |
| sha256 `kit-hm2.diff` | `44752d65f93bedaed44c76ef6cace98a4f4e65ed909fa4c60edfe018a611d29c` |
| sha256 `Work.lean` | `84fe612534c286392c7ef4a6e5bcf8f1d8e29814fbcb31148a98c6b5d5967160` |
| sha256 `WorkClean.lean` | `ff8efa3017479d80406fadc231fcbabbb2ff61f015a24d2a00c26a8e1d448f94` |
| 主仓 tracked（本车道） | **零改动**；收工 `git status --porcelain` **空**（期间他车道 LA7 落库前曾短暂出现 `M LocalAuto7.lean`，19:50 已随 `243bf8f5` 入库） |

## 6. 预算自报

- 工具调用 ~55 / 上限 120；墙钟 ~50 min / 上限 3 h。
- standalone lean 编译约 15 次（每次 8–11 s），自有并发 1，全部 `nice -n 19`。
- 零 `lake build`、零 `auto_gate`、零官方地图；临时 olean 只在 `/tmp` 影子根，主仓 `.lake` 未写。

## 7. 风险 / 诚实边界

1. **W2 只取 4/8**：按工单上限取 dist-le 底座层 4 件；两件 L（EDGE/BLL_COM）未动，
   B_SUC/DIST_LE_2 已勘明为机械件（前置全亮），但未计入本波绿账。
2. **LA28 验证口径**是「源码 + 临时 olean + `#print axioms`」，不是 `lake build`/e2e 仪器；
   但它直接检查内核公理面，足以证明 sorryAx 清除；未做 K_REACH/ORPHANS 数值承诺。
3. **私有助件重复**：为不移动 W1 既有 `w_inj_p34`（避免删除面越界），在其前新增
   `w5cC2_w_inj_p34` 早拷贝（同证明，`w5cC2_` 前缀）；原 `w_inj_p34` 原址零变。
4. **陈述冻结**脚本比对的是 `theorem NAME … := by` 逐字串；private 体、注释、空行不计。
5. 收工 HEAD 已前移到他车道提交；本 kit 的 apply-check 已在新 HEAD 复跑 PASS，
   LocalAuto34 内容自 `4ffbb13a` 起未被他车道触碰。
