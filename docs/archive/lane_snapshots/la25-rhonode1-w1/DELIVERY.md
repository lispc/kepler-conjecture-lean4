# DELIVERY — la25-rhonode1-w1

日期：2026-10-28 ｜ 车道：la25-rhonode1-w1 ｜ 目标：`exists_vv_FF_p25`（LA25）与 `exists_vv_p25`（e2e 直源，ZITHLQN_p25 根）

## 0. 一句话结论

**两目标全部闭合（零 sorryAx）**。`exists_vv_p25` / `exists_vv_FF_p25` 现为真证，`#print axioms` = `[propext, choice, Quot.sound]`。零 SF 需求。只动 `lean/Kepler/Text/LocalAuto25.lean`（import +1、私有 kit + 两目标体内），两目标冻结陈述逐字未动（含 `_hlf` 等形参名，已机检）。

## 1. 勘定结论（第一段）

### ① dart 层桥在树内的已证件

头注所称"FF→rhoNode1 动力学桥未移植、非空证明不可能"**已过时**：

- **AzimBridge（公开）**：`localFan_p2.of_LocalFan_noIso : LocalFan V E FF → (∀ v ∈ V, ∃ w, {v,w} ∈ E) → localFan_p2 V E FF`（AzimBridge:1251）；同件 `localFan_p3.of_LocalFan_noIso`/`localFanEquiv_p35`（α2 receipt，LocalFan↔p3 等价）。
- **LocalAuto2（公开）**：`WRGCVDR_BIJ : localFan_p2 V E FF → Set.BijOn Prod.fst FF V`（LA2:1258）、`WRGCVDR_ORBIT : ∀ v ∈ V, orbitF_p2 (rhoNode1_p2 FF) v = V`（LA2:1321）、`orbitF_p2`、`dartsOfHyp_p2 = ordPairs_p2 E ∪ selfPairs_p2 E V`、`FAN_EDGE_EL_V`/`FAN_EDGE_SUBSET_V`。
- **LA7 的 w6a kit**（`w6a_to_p2`/`w6a_deter`/`w6a_rho_pros_left`/`w6a_orbit_cycle` 等）是该桥的**私有**包装；其注记证实 LA5（`LOCAL_FAN_RHO_NODE_PROS`/`LOCAL_FAN_IN_FF_IN_ORD_PAIRS` 所在）与 LA1 不可共存 import，故必须重建——但 LA5:186 自注"`LOCAL_FAN_RHO_NODE_PROS` 仅 15 行可导（WRGCVDR_BIJ cascade）"，`w1rhoPro_p2`/`w1deter_p2` 照录即得。
- **导入安全**：LA36 已 import `LA1+LA3+LA4+LA8+LA23+AzimBridge` 并在闸内编译 → {LA1, LA23, AzimBridge} 共存有既有见证；LA25 的两个下游（LA27、LocalConcl）经 LA24→LA36 **早已含 AzimBridge 传递环境**，本次 import 对下游零新增环境风险。BFS 核验：AzimBridge 闭包 50 个 Text 模块，不含 LocalAuto25，无环。
- LA25 自带的 `zithlqnRot_w1` rotation kit 是**重排**工具（对已周期枚举换锚），不构造枚举本身，对本桥无用（其 docstring 所指 `LOFA_IN_E_IMP_IN_FF` dart 桥由本 kit 补齐）。

### ② vv 环迭代核三条款的最少引理清单

HOL 链（local_lemmas/local_lemmas1/Wrgcvdr）→ Lean 落点（本 kit 全部重建或引用公开件）：

| HOL 件 | 作用 | Lean 落点 |
|---|---|---|
| `LOCAL_FAN_ORBIT_MAP_V`（经 WRGCVDR） | orbit(rho)=V | `WRGCVDR_ORBIT`（LA2，公开） |
| `BIJ_BETWEEN_FF_AND_V` | dart↔V 双射 | `WRGCVDR_BIJ`（LA2，公开） |
| `DETER_RHO_NODE` | (v,w)∈FF ⟹ rho v = w | `w1deter_p2`（自 `w1epsFixed`+BijOn inj，7 行） |
| `LOCAL_FAN_RHO_NODE_PROS` | (x,rho x)∈FF ∧ dart=(fst,rho fst) | `w1rhoPro_p2`（15 行照录 LA5:186） |
| `LOCAL_FAN_IN_FF_IN_ORD_PAIRS`(+`_2`/`LOCAL_RHO_NODE_PAIR_E`) | dart→边 | `w1ffEdge_p2`（self-pair 支由 `w1noFix`+`3≤ncard V` 杀，绕开 LA5 的 `LOCAL_FAN_IN_FF_DISTINCT`） |
| `LOFA_IMP_ITER_RHO_NODE_ID(2)`、`LOOP_SET_DETER_FIRTS_ELMS`、`LOFA_IMP_DIS_ELMS23`、`LT_CARD_MONO_LOFA`、`LOFA_IMP_LT_CARD_SET_V`、`POWER_TO_ITER`、`power_map_fix_point` | 周期/单射/铺满 | 泛化环核 `w1cycMul`/`w1cycMod`/`w1orbitKey`/`w1orbitCycle`（照录 LA7 私有 `w6a_*`，Nat.find 最小周期） |
| `ITER_CARD_MINUS1_EQ_IVS_RN1`/`IVS_RHO_IDD`/`RHO_IVS_IDD`/`LOCAL_E_SUB_V`/`LOFA_IMP_EE_TWO_ELMS_INS_ND` | E-range 前驱分析 | 不需要 ivs-epsilon：由BijOn（rho 在 V 上单射→满射）+ ncard(ee u E)=2 + w1noFix pigeonhole（`{rho u, a} = ee u E`，`Set.eq_of_subset_of_ncard_le`+`Set.ncard_pair`）直接推出 w ∈ {rho u, 前驱 a} |

装配核（`exists_vv_aux_p25`，对基点 x 泛化）： witness `vv i := (rhoNode1 FF)^[i] x`；
- 周期：`w1cycMod` + `ncard V = p`（hcard）；单射：mod 落 `[0,p)` + hdis 三分；range：hset 双向；
- E-range：⊇ w1ffEdge∘(x,rho x)∈FF；⊆ Graph E（每边基数恰 2）拆 {u,w}，u=vv k，ee u E 恰含 {rho u, 前驱 a}（a 由 `f^[p-1]`/`f^[m]` 给出），pigeonhole 后 w = rho u（i:=k）或 w = a = 前驱（i:=m，`Set.pair_comm` 收尾）；
- FF-range：⊇ (vv i, vv(i+1)) ∈ FF；⊆ `w1rhoPro` 右半 + BijOn maps-to + range；
- `h3 : 3 ≤ ncard V` 的唯一用途：杀 rho 不动点/2-环（`w1noFix`/`w1orbit2`），排除 self-pair dart 与 `ee` 基数 2 的第三邻居。

### ③ 行数与波次

实际 **+378 行 / −2 行**（kit 段 LA25:292–505 ≈ 214 行；`exists_vv_aux_p25` 513–669 ≈ 157 行；两 wrapper 体内各 7–8 行；import 1 行）。编译 5 波收敛（见 Evidence §1）；单车道单提交即可，无需分波。

## 2. 闭合状态

- `exists_vv_p25`（LA25:692 起）：**CLOSED**（原 sorry :327 区）。
- `exists_vv_FF_p25`（LA25:672 起）：**CLOSED**（原 sorry :305 区；同 kit，wrapper 加 `vv 0 = v`/`vv 1 = w` 锚，后者由 `w1deter_p2`）。
- 整文件 `lean LocalAuto25.lean`：**0 error**；余留警告仅两个 **pre-existing** sorry（`ASSWPOW_p25` :1948、`TUAPYYU1_p25` :2062，均非本车道范围、本车道未触）。
- 新件零 `sorry`/`admit`/`native_decide`/`open Classical`（机检 0 命中）；无新增 `set_option … in`。

### `#print axioms` 原文（EV32：整文件+尾追 6 行，exit=0，0 error）

```
'Kepler.Text.exists_vv_p25' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.exists_vv_FF_p25' depends on axioms: [propext, choice, Quot.sound]
'_private.…Kepler.Text.exists_vv_aux_p25' depends on axioms: [propext, choice, Quot.sound]
'_private.…Kepler.Text.w1orbitCycle' depends on axioms: [propext, choice, Quot.sound]
'_private.…Kepler.Text.w1ffEdge_p2' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.exists_point_in_V_p25' depends on axioms: [propext, choice, Quot.sound]
```

（`choice` = `Classical.choice`，经 epsilon/rhoNode1 定义性使用；**无 `sorryAx`**。）

## 3. SF 提案

**无。** 全部由公开件（LA2/AzimBridge/Hypermap/Mathlib）+ LA25 文件内私有引理推出；未新增任何 def/结构/陈述。

## 4. kit 内容（kit-la25w1.diff）

`git apply --check` OK、`--stat`：
```
 lean/Kepler/Text/LocalAuto25.lean | 380 +++++++++++++++++++++++++++++++++++++
 1 file changed, 378 insertions(+), 2 deletions(-)
```
（只许此一文件 ✓；对 pristine HEAD 副本 apply 后与工作副本 **byte-identical**。）改动明细：
1. `import Kepler.Text.AzimBridge`（+1 行，:115）；
2. 新私有段 `The rhoNode1 dart-cycle kit`（:292–505）：`rhoNode1_p2_eq`(rfl)、`w1hedge`、`w1fstMem`、`w1epsFixed`、`w1deter_p2`、`w1rhoPro_p2`、`w1cycMul`、`w1cycMod`、`w1orbitKey`、`w1orbitCycle`、`w1orbit2`、`w1noFix`、`w1ffEdge_p2`；
3. `exists_vv_aux_p25`（:513–669，私有）；
4. 两目标体内 `sorry` → 装配（:672–716；**陈述行逐字冻结**，机检 `awk` 抽取 diff 为空）。

## 5. 缺口清单 / 建议

- **头注/docstring 未更新**（文件边界只许"新件+两目标体内"）：LA25 头注的 DISCHARGES 段（"the only three sorries are the two rhoNode1-cycle enumerators…"）与 `exists_vv_FF_p25`/`exists_vv_p25` 的 NEEDS docstring 现已过时，建议编排者下一个 wave 顺手更新（属陈述外文字，不影响编译）。
- `ASSWPOW_p25`、`TUAPYYU1_p25` 仍为 pre-existing sorry（各有 NEEDS 注记，非本车道）。
- **e2e 影响**：`exists_vv_p25` 是 2026-11-02 地图重生成的 corpus 级真根（parent=ZITHLQN_p25）；本闭合消除其 sorryAx，ZITHLQN_p25 若仅继承此根则随之脱 taint——建议编排者闸重建后复核 e2e 污染链。
- 下游（LA27/LocalConcl）环境不变（AzimBridge 已在其传递闭包），但 LA25.olean 需闸重建。

## 6. 预算

- 调用 ~66 / 上限 110；墙钟 ~1.6h / 上限 2.5h。中期简报已于 ~50 调用发出。
- 探针纪律：单进程串行、`nice -n 19`、`script` pty 日志（`tr -d '\r'` 读）、LEAN_PATH 只读自 `/tmp/lfainteg/asm_check/leanpath.txt`、未触 `lake`/`lean/.lake/`/其它车道 scratch。
- 工作副本 `/tmp/la25w1/`；主仓 tracked 零改动（`git status` 仅编排者的 LocalAuto32.lean 修改，非本车道）。
