# DELIVERY — 车道 `la31-tower-w1`（LA31 参数链：`IMJXPHR_p34` 的深层前置）

- 日期：2026-11-05 · 工作区：`/tmp/la31-tower-w1/` · 产物：`~/c17_backup/lane_snapshots/la31-tower-w1/`
- 基线：**开工 HEAD `7cc506477e85cee09ef6be88736159defd1d1417`**；收工 HEAD `7fc5add40df26ab9faf71ecdf720b8e499b3ebc1`
  （他车道推进，LA31 未被改动）。
- 收工复核：`git show HEAD:lean/Kepler/Text/LocalAuto31.lean` 的 sha256 =
  `366ed968ad0f72a6944ffaf9787519777e80b05fac148d0497c41af2007edc84` = `base_LocalAuto31.lean`
  = 开工 base → **`APPLY_CMP_OK`**（字节级）。主仓 `git status --porcelain` = **空**（零 tracked/untracked 改动）。
- 纪律：只用 standalone `nice -n 19 lake env lean`（自有并发 1）；零 `lake build` / `auto_gate.sh` / 官方地图仪器；
  零新 sorry、零 sorry 搬移、零陈述修正；kit 删除面只含被闭件的 sorry 行与过时注释（见 §7）。

## 0. 一句话结论

**LA31 三件全部闭件，LA31 own-sorry 3 → 0。** 关键在于：`ZLZTHIC_concl_p31` / `MHAEYJN_concl_p31`
是 LA31 本文件内的 `def : Prop`（参数位），三件都是**条件式**，因此**不受 LA14/LA37 的 SF-99 拖动**——
交班文档的「ODXLSTCv2 是 5 件塔、LA31 三件被 SF-99 硬挡」口径对**参数链不成立**。
三件 `#print axioms` 均恰为 `[propext, Classical.choice, Quot.sound]`（standalone kernel 实测）。

## 1. 三件的陈述 · HOL 锚 · 依赖 DAG

### 1.1 陈述（逐字冻结，本轮未改一字）

| Lean 件 | 行（base → work） | 陈述 |
|---|---|---|
| `WW_DEFORMATION_CONVEX_LOCAL_FAN_p31` | 1958 → 1958 | `(hz : ZLZTHIC_concl_p31) (_hm : MHAEYJN_concl_p31) : LEMMA1_concl_p31` |
| `TAUSTAR_WW_DEFOR_p31` | 2667 → 2774 | `(hz : ZLZTHIC_concl_p31) (_hm : MHAEYJN_concl_p31) : TAUSTAR_WW_DEFOR_concl_p31` |
| `ODXLSTCv2_p31` | 2679 → 2924 | `(hz : ZLZTHIC_concl_p31) (_hm : MHAEYJN_concl_p31) : ODXLSTCv2_concl_p31` |

五个 `Prop` 定义（LA31）：`MHAEYJN_concl_p31` :1879、`ZLZTHIC_concl_p31` :1897、`LEMMA1_concl_p31` :1913、
`ODXLSTCv2_concl_p31` :1929、`TAUSTAR_WW_DEFOR_concl_p31` :1942（均未动）。
机器核对：8 个名字（3 定理 + 5 定义）的陈述段 base vs work **逐字节相同**（`STATEMENTS_FROZEN_OK`，Evidence §5）。

### 1.2 HOL 锚

| Lean 件 | HOL 定理 | HOL 行 | HOL 形 |
|---|---|---|---|
| `WW_DEFORMATION_CONVEX_LOCAL_FAN_p31` | `WW_DEFORMATION_CONVEX_LOCAL_FAN` | `ODXLSTC.hl:1758–1957` | `ZLZTHIC_concl → MHAEYJN_concl → LEMMA1_concl` |
| `TAUSTAR_WW_DEFOR_p31` | `TAUSTAR_WW_DEFOR` | `ODXLSTC.hl:2557–2684` | `ZLZTHIC_concl → MHAEYJN_concl → TAUSTAR_WW_DEFOR_concl` |
| `ODXLSTCv2_p31` | `ODXLSTCv2`（参数版） | `ODXLSTC.hl:2692–3078` | `ZLZTHIC_concl → MHAEYJN_concl → ODXLSTCv2_concl` |

HOL 源：`lean/scripts/local/ODXLSTC.hl`（3689 行），与 `reference/flyspeck/text_formalization/local/ODXLSTC.hl`
md5 相同 = `26428138e9136744d4f25134f1eb2750`。
**注意**：这不是 `NUXCOEA.hl:7723` 的 premise-free `ODXLSTCv2` v2 形态——后者对应 LA28 的
`ODXLSTCv2_p28`，仍 sorry，本轮未触碰。

### 1.3 依赖 DAG（HOL 证明体 → Lean 件 → 状态）

**`WW_DEFORMATION_CONVEX_LOCAL_FAN`（HOL 1758–1957）**

| HOL 件 | Lean 现名 | 位置 | axioms |
|---|---|---|---|
| `JKQEWGV2` | `JKQEWGV2_p23` | LA23:4759 | std-3 |
| `WW_DEFOR_DEFORMATION` | `WW_DEFOR_DEFORMATION_p31` | LA31:120 | std-3 |
| `Wrgcvdr_cizmrrh.CIZMRRH` | `CIZMRRH` | LA3:2734 | std-3 |
| `WW_DEFOR_AFFINE_HULL` | `WW_DEFOR_AFFINE_HULL_p31` | LA31:1839 | std-3 |
| `AZIM_DEFORMATION_GENERIC` | `AZIM_DEFORMATION_GENERIC_p31` | LA31:1763 | std-3 |
| `V_/E_/F_DEFORMATION_WW_DEFOR` | `..._p31` | LA31:1786/1798/1820 | std-3 |
| `JKQEWGV3`（lunar 支，`interior_angle1 < pi/2`） | `JKQEWGV3_p23` | LA23:5165 | std-3 |
| `Deformation.XRECQNS` | **不需要**（见下） | —— | —— |
| `ZLZTHIC_concl` | `ZLZTHIC_concl_p31` | LA31:1897 | **参数 `hz`（def，非 sorry）** |
| `MHAEYJN_concl` | `MHAEYJN_concl_p31` | LA31:1879 | **参数 `_hm`（def，非 sorry）** |

上游桥（LA1 `LocalFan` → LA3 `localFan_p3`）：`w5cC_hedge_of_LocalFan`（LA31:878，std-3）×
`hno_of_no_isolated`（AzimBridge:1156，std-3）× `localFan_p3.of_LocalFan`（AzimBridge:1182，std-3）。

**`TAUSTAR_WW_DEFOR`（HOL 2557–2684）**

| HOL 件 | Lean 现名 | 位置 | axioms |
|---|---|---|---|
| `JKQEWGV2` | `JKQEWGV2_p23` | LA23:4759 | std-3 |
| `WW_DEFOR_DEFORMATION` | `WW_DEFOR_DEFORMATION_p31` | LA31:120 | std-3 |
| `CARD_FF_EQ_WW_DEFORMATION` | `CARD_FF_EQ_WW_DEFORMATION_p31` | LA31:2045 | std-3 |
| `DSV_WW_DEFOR_EQ` | `DSV_WW_DEFOR_EQ_p31` | LA31:2200 | std-3 |
| `Qknvmlb.SUM_AZIM_EQ_ANGLE_LE4` | `SUM_AZIM_EQ_ANGLE_LE4_p35` | LA35:18316 | std-3 |
| `INTERIOR_ANGLE_SAME_WW_DEFOR0/1` | `..._p31` | LA31:2414 / 2651 | std-3 |
| `rho_fun_decreasing` | `rho_fun_decreasing_p31` | LA31:1853 | std-3 |
| `Local_lemmas.INTERIOR_ANGLE1_POS` | `INTERIOR_ANGLE1_POS` | LA5:6435 | std-3 |
| `CARD_V_EQ_SCS_K1` | `CARD_V_EQ_SCS_K1_p31` | LA31:1975 | std-3 |
| `Qknvmlb.VV_SUC_EQ_RHO_NODE_PRIME` | `VV_SUC_EQ_RHO_NODE_PRIME_p35` | LA35:18295 | std-3 |
| `Local_lemmas.LOFA_IMP_DIS_ELMS23` | `LOFA_IMP_DIS_ELMS23` | LA5:7256 | std-3 |
| `Local_lemmas.LOFA_IMP_V_DIFF` | **未移植**（本轮路线不需要） | —— | —— |

**`ODXLSTCv2`（HOL 2692–3078）**

| HOL 件 | Lean 现名 | 位置 | axioms |
|---|---|---|---|
| `DEFORMATION_IN_BALL_ANNULUS` | `DEFORMATION_IN_BALL_ANNULUS_p31` | LA31:146 | std-3 |
| `DEFORMATION_DIST_LE_ALL_COM` | `DEFORMATION_DIST_LE_ALL_COM_p31` | LA31:371 | std-3 |
| `DEFORMATION_DIST_LE_BLL_COM` | `DEFORMATION_DIST_LE_BLL_COM_p31` | LA31:614 | std-3 |
| `WW_DEFORMATION_CONVEX_LOCAL_FAN` | `..._p31` | LA31:1958 | **本轮闭** |
| `TAUSTAR_WW_DEFOR`（`ODXLSTC.hl:3042`） | `..._p31` | LA31:2774 | **本轮闭** |
| `Qknvmlb.VV_INJ` | `VV_INJ_p31` | LA31:308 | std-3 |
| `is_scs_v39` 的 periodic2 / 对称 / `a i i = 0` 面 | `isScsV39_periodic2_a/b_p31`（258/262）、`isScsV39_symm_a_p31`（266） | LA31 | std-3 |

**DAG 关键事实（交接口径的更正）**：
- `TAUSTAR_WW_DEFOR` 的 HOL 体**完全不引 `ZLZTHIC`/`MHAEYJN`**（`hz`/`hm` 仅为签名保真）。
- `WW_DEFORMATION` 的两支**各引一次**：非 lunar 支用 `ZLZTHIC_concl`（`ODXLSTC.hl:1859`），
  lunar 支用 `MHAEYJN_concl`（`ODXLSTC.hl:1947`）。
- `ODXLSTCv2` **确实消费 `TAUSTAR_WW_DEFOR`**（`ODXLSTC.hl:3042` `MP_TAC TAUSTAR_WW_DEFOR`）——
  la34-odxlstc-w13 交班里的「TAUSTAR 不被 ODXLSTCv2 消费」是**错的**，`Work.lean` 内的旧注释已改正。
  这也是「先闭 TAUSTAR 才能闭 ODXLSTCv2」的硬序。

## 2. `ZLZTHIC_concl` / `MHAEYJN_concl` 判定（本轮定案项）

| 层 | 名字 | 位置 | 形态 | 状态 |
|---|---|---|---|---|
| LA1 registry | `MHAEYJN_concl` | `LocalAuto1.lean:2232` | `theorem`，premise-free，合取窗口 `-ε < t ∧ t < ε` | **sorryAx** |
| LA1 registry | `ZLZTHIC_concl` | `LocalAuto1.lean:2251` | `theorem`，premise-free，合取窗口 | **sorryAx** |
| LA31 参数位 | `MHAEYJN_concl_p31` | `LocalAuto31.lean:1879` | **`def : Prop`**（箭头窗口 `-e < t → t < e`） | **纯定义，无 sorryAx** |
| LA31 参数位 | `ZLZTHIC_concl_p31` | `LocalAuto31.lean:1897` | **`def : Prop`**（箭头窗口） | **纯定义，无 sorryAx** |
| LA14 | `ZLZTHIC_p14` | `LocalAuto14.lean:5086` | 同名**独立声明** | sorry（LA14 余 6） |
| LA37 | `MHAEYJN_p37` / `MHAEYJN_CONVEX_LOCAL_FAN_p37` | `LocalAuto37.lean:4177 / 4139` | 同名**独立声明** | sorry（LA37 余 2） |

**结论**：
1. LA31 三件**不消费任何 sorry**——`hz`/`hm` 是传进来的 `Prop` 参数，`def` 不产生证明义务。故三件可推进；
   交班的「SF-99 硬挡」只对 **premise-free 的 LA28 v2 形态**成立，对 LA31 参数链**不成立**。
2. LA14/LA37 的同名件是**不同声明**，只被 `LocalConcl` 的 `ZLZTHIC_discharged` / `MHAEYJN_discharged`
   shim 消费；LA31 不 import LA14/LA37，也不引用它们。
3. **窗口形状**：LA1 registry 是合取窗口，LA31 是箭头窗口；两者**非 defeq**（la34-w13 已实测），
   跨层必须走 propositional 桥（§6）。
4. 消解 LA1 registry 的 `ZLZTHIC_concl`/`MHAEYJN_concl` 仍需 premise-free 真证（LA14/LA37），与本轮无关。

## 3. 已闭件（3 件，全 std-3）

### 3.1 `WW_DEFORMATION_CONVEX_LOCAL_FAN_p31`（HOL 1758–1957，107 行）

`Work.lean:1961–2067`。与 LA34 的 `V3_DEFOR` 孪生 `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_TWO_CASES_p34`
（LA34:7639–7790，152 行）**同构**：

1. `BBsV39` 的第 4 合取支 + `3 < k` 直接给 `ConvexLocalFan`（不靠 `JKQEWGV2` 造 fan）；
2. `JKQEWGV2_p23` 给 `¬ Circular`；
3. **三分**：`localFan_p3.of_LocalFan`（经 `hno_of_no_isolated` + `w5cC_hedge_of_LocalFan`）× `CIZMRRH`；
4. generic 支 → `hz (-1/2) (1/2)`，interior-angle 传递用 `AZIM_DEFORMATION_GENERIC_p31`
   （**替代了 HOL 的 `Deformation.XRECQNS`，无需移植 XRECQNS**）；
5. circular 支 → `absurd` 对 `JKQEWGV2_p23`；
6. lunar 支 → `_hm (-1/2) (1/2)`；`interiorAngle1 0 FF v < π` 来自 `JKQEWGV3_p23`（给 `< π/2`），
   hull pin 来自 `WW_DEFOR_AFFINE_HULL_p31`，`u = w l`；`u ≠ v`/`u ≠ w'` 由 `hlunar` + `Lunar` 对称性反证；
7. 两支都用 `V_/E_/F_DEFORMATION_WW_DEFOR_p31` 把像集换成 `Set.range` 形。

**窗口**：`(-1/2, 1/2)`（HOL 用 `e1 = min e 1 / 2`）——`AZIM_DEFORMATION_GENERIC_p31` 需 `t < 1`，
而 `_concl_p31` 的窗口是闭区间 `Icc a b`；最终 `e = min eX (1/2) / 2` 保证落两窗交集。

### 3.2 `TAUSTAR_WW_DEFOR_p31`（HOL 2557–2684，145 行）

`Work.lean:2776–2920`。**`hz`/`hm` 未被消费**（HOL 同），实质无条件闭件。

1. `MMsV39` 拆包 → `BBsV39` / `Periodic` / annulus（`MMsV39_annulus_p31`）→ `w l ≠ 0`；
2. `dsv` 不动（`DSV_WW_DEFOR_EQ_p31`）、dart 数不动（`CARD_FF_EQ_WW_DEFORMATION_p31`）；
3. 两处 `SUM_AZIM_EQ_ANGLE_LE4_p35` 把 `tauFun` 的 `setSum FF` 折成 `Σ_{i<k}`（本地 `setSum → Finset.range`，5 行）；
4. 逐项：`i = 0` 是唯一动点（`rho_fun_decreasing_p31` 严格 + `INTERIOR_ANGLE1_POS` 正性 →
   `mul_lt_mul_of_pos_right`）；`i ≥ 1` 用同文件 private `w5cC2_mod_shift_ne` 证 `wd (i+l%k) = w (i+l%k)`，
   再用 `INTERIOR_ANGLE_SAME_WW_DEFOR1_p31` 得项相等 → `Finset.sum_lt_sum`；
5. `tauFun` 装配（`ncard` 相等）→ `sub_lt_sub_right` → `taustarV39` 两臂 `if_neg`。

### 3.3 `ODXLSTCv2_p31`（HOL 2692–3078，157 行）

`Work.lean:2926–3082`。

1. 四个窗口：`eA`（annulus，`DEFORMATION_IN_BALL_ANNULUS_p31` + `2 ≠ ‖w l‖`）、
   `eB`（a 下界，`DEFORMATION_DIST_LE_ALL_COM_p31`）、`eC`（b 上界，`DEFORMATION_DIST_LE_BLL_COM_p31`）、
   `eD`（凸性，`WW_DEFORMATION_CONVEX_LOCAL_FAN_p31 hz _hm`）；
2. `e1 := min (min (min (min eA eB) eC) eD) 1 / 2`；
3. `hbbs : ∀ t, 0 < t → t < e1 → BBsV39 s (fun i => wwDefor (w l) (w i) t)`，四个合取支：
   - **annulus**：`w i = w l` 时 `(1-t)•w l`（`hannA`），否则原位（`hann`）；
   - **Periodic**：`rw [hbb.2.1 i]`；
   - **a/b 距离**：按 `i % k = l % k` / `j % k = l % k` **四情形**（用 `hwliff` 把 `w i = w l` 翻成模等式）：
     双固定 → `dist = 0` 且 `s.a i j = 0`（`ham`+`hdiag0`）、`0 ≤ s.b i j`（`hchain`）；
     仅 `i` 固定 → `s.a/ s.b i j = s.a/ s.b l j`（`ham`/`hbm` + `hi`），再用 `hAll`/`hBll`；
     仅 `j` 固定 → 用 `hsym` 的 a/b 对称 + `dist_comm` 归约到上一情形；
     双自由 → 原位 `hbb.2.2.1`；
   - **第 4 支**：`Or.inr (hcf t _ htD)`；
4. `TAUSTAR_WW_DEFOR_p31 hz _hm ... e1 ... hbbs` → `e2`；
5. `t0 := min e1 e2 / 2`：`hbbs t0` 给 `BBsV39`，`htau t0` 给严格下降；
   `hmin`（`MMsV39 → BBprime → taustar` 最小性）给反向 `≤` → `linarith`。

**公理面**（`logs/axioms_all.log`，RC=0）：

```
'Kepler.Text.WW_DEFORMATION_CONVEX_LOCAL_FAN_p31' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.TAUSTAR_WW_DEFOR_p31' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.ODXLSTCv2_p31' depends on axioms: [propext, choice, Quot.sound]
```

## 4. `IMJXPHR` 接线序工单

### 4.1 现状（LA34 侧）

- `IMJXPHR_p34`（LA34:7888）：`(hz : ZLZTHIC_prop_p34) (hm : MHAEYJN_prop_p34) : IMJXPHR_concl_p34`。
  参数版，HOL 忠实（`IMJXPHR.hl:9682 / 9703–11028`）。
- 按 la34-odxlstc-w13 实测：LA34 主证明的 13 个 HOL 依赖全在 LA34/LA23/LA35/LA5 内且 std-3，
  **唯一入口缺口就是「参数版 ODXLSTCv2」**——本轮的 §3.3 已把这件补齐。

### 4.2 接线序（4 步，按依赖排序）

1. **落 LA31**（`Work.lean` 单文件替换 `lean/Kepler/Text/LocalAuto31.lean`）。
   LA31 own-sorry 归零后，其闭包不再引入任何 `sorryAx`。
2. **落桥模块**（**不是** LA34 本体）：把 `probe_bridge.lean` 的 5 个定理落成独立模块
   （建议 `Kepler/Text/LocalAutoBridge31_34.lean`，`import Kepler.Text.LocalAuto31` +
   `import Kepler.Text.LocalAuto34`）。桥只引两个 `def : Prop`，不消费 sorry，实测 axioms 全 std-3（§6）。
3. **LA34 消费**：`IMJXPHR_p34` 的入口改用桥后的参数版形状
   （`w13_ODXLSTCv2_parametric_from_p31` 已给出精确形状，RC=0）。
   因为 LA34 的 `IMJXPHR_p34` 已带 `hz/hm`，**参数版 ODXLSTCv2 就够**，不必等 LA14/LA37。
4. **registry 消解另议**：LA1 的 `IMJXPHRv2_concl` / `ODXLSTCv2_concl` 是 premise-free 形态，
   仍需 LA14 `ZLZTHIC` + LA37 `MHAEYJN` 的真证。LA34 文件头
   「DISCHARGES: IMJXPHR_p34 discharges the IMJXPHRv2_concl registry sorry」是**旧口径**
   （la34-w13 已指出，本轮复核仍如此），集成侧需裁决。

## 5. `probe_bridge.lean` 判定：**可作为落库件**（不只是设计稿）

- 来源：`~/c17_backup/lane_snapshots/la34-odxlstc-w13/logs/probe_bridge.lean`。
- 本轮原样复测（import LA34 + LA31，当前 HEAD 的 olean）→ **RC=0**（`logs/bridge_check.log` 空）。
- 5 个定理 `#print axioms` 全 = `[propext, Classical.choice, Quot.sound]`（`logs/bridge_axioms.log`）：
  `w13_zlzthic_p34_of_p31` / `w13_zlzthic_p31_of_p34` / `w13_mhaeyjn_p34_of_p31` /
  `w13_mhaeyjn_p31_of_p34` / `w13_ODXLSTCv2_parametric_from_p31`。
- **判定**：内容上可落库（std-3、双向桥完整、装配定理形状正确）。**唯一集成约束**：必须作为
  **独立 bridge 模块**，不能塞进 LA34 本体（LA34 当前闭包不含 LA31；塞进去会把 LA31 整条闭包
  拉进 LA34 的构建面）。
- 形状提醒：桥是 **propositional**（非 defeq）；LA31 箭头窗口 ↔ LA34 合取窗口必须显式过桥。

## 6. kit 删除面核对

`kit.diff`（23 286 B，2 个 hunk，均在 `Work.lean`）删除面 = **21 行**：

| 类别 | 行数 | 内容 |
|---|---|---|
| 被闭件 sorry 行 | **3** | `WW_DEFORMATION_CONVEX_LOCAL_FAN_p31` / `TAUSTAR_WW_DEFOR_p31` / `ODXLSTCv2_p31` 的 `sorry` |
| 过时 NEEDS 注释 | **18** | 上述三件的 NEEDS 块（8 + 7 + 3 行）；其中 `ODXLSTCv2` 旧块的「TAUSTAR 不被消费」是**错误表述**，已改正 |

- 删除面**不含任何陈述行**：8 个名字的陈述段 base vs work 逐字节相同（`STATEMENTS_FROZEN_OK`）。
- 未删任何非目标 `sorry`（LA31 已无 own-sorry）；未改 import / `set_option` / namespace / 其它声明。
- `Work.lean`：3111 行（base 2717），**105 个声明**（与 base 同），**0 个 own-sorry**。
- `kit.diff` 应用面：单文件 `lean/Kepler/Text/LocalAuto31.lean`，无新文件、无删除文件。

## 7. 预算自报

- 工具调用：约 **104 / 120**。
- 墙钟：约 **45 min**（05:53 开工 → 06:38 收工；含约 18 min 等待他车道重建 `LocalAuto35/24.olean` 的阻塞）。
- standalone `lake env lean`：**20 次**，全部 `nice -n 19`、自有并发 1：
  - base/work 整文件编译 14 次（前 2 次因他车道正重建 `CircularSolKit`/`LocalAuto35`/`LocalAuto24` 的 olean
    报 `object file ... does not exist`；其后 try1–try11 逐步收敛，末次 `try11.log` **RC=0、0 sorry**）；
  - axioms 校验 4 次（全 RC=0）；
  - 探针 2 次（`probe_avail` RC=1 仅因 `dart1OfFan` 需 `Fan.` 前缀；`bridge_check`/`bridge_axioms` RC=0）。
- 零 `lake build`、零 `auto_gate.sh`、零官方地图仪器。

## 8. 风险 / 诚实边界

1. **oleans 竞争**：前约 18 min 被他车道（la14-xiv-w17 的 `lake build Kepler.Text.LocalAuto14` +
   capstone-w6）重建 `LocalAuto35/24.olean` 阻塞，`lake env lean` 报 `object file ... does not exist`；
   期间只做静态侦察。后续车道应预留这段等待。
2. **公理面口径**：本车道只承诺 standalone kernel `#print axioms`；**不承诺** e2e / K_REACH / ORPHANS。
3. **`WW_DEFORMATION` 的窗口**：两支用 `(-1/2, 1/2)`，为同时满足 `Deformation` 的 `Icc a b` 与
   `AZIM_DEFORMATION_GENERIC_p31` 的 `t < 1`。若下游需要更大窗口，需改 `hz`/`hm` 的实例化（不影响陈述）。
4. **`ODXLSTCv2` 的 a/b 界四情形**：本轮用 `ham`/`hbm`（`periodic2_mod_p18` 反向）+ `hwliff`
   （`w i = w l ↔ i % k = l % k`）+ `hsym` 对称，与 HOL 的 `VV_INJ`/`DIVISION` 路线等价但更短；
   若日后 `isScsV39` 记录字段顺序变动，`obtain ⟨…, hsym, hchain, hdiag0, …⟩` 的位置需同步。
5. **LA28 的 premise-free 链不受本轮影响**：`ODXLSTCv2_p28` / `IMJXPHRv2_p28` 仍 sorry，
   仍被 LA14/LA37 的 SF-99 挡；本轮只推进 LA31 **参数**链。
6. **LA34 文件头口径**：「DISCHARGES: IMJXPHR_p34 discharges the IMJXPHRv2_concl registry sorry」与
   实际签名（带 `hz/hm`）不符，属旧口径，集成侧需裁决。
7. **未做 `LocalAuto31` 的 olean 落库**：本车道按纪律不跑 `lake build`，`Work.lean` 的编译验证是
   standalone `lake env lean`（RC=0、0 sorry、3 件 std-3）。集成侧落库后需自行跑一次 `lake build`。

## 9. 产物清单

```
~/c17_backup/lane_snapshots/la31-tower-w1/
├── DELIVERY.md            （本文件）
├── Evidence.md            （命令、哈希、行锚、axioms 原文、陈述冻结核对）
├── Work.lean              （= work/LocalAuto31.lean，3111 行，0 own-sorry，105 声明）
├── base_LocalAuto31.lean  （= 开工 HEAD 的 LA31，sha256 366ed968…）
├── kit.diff               （23 286 B，2 hunk，删除面 21 行）
├── ro/                    （只读副本：LocalAuto1/14/37.lean）
└── logs/
    ├── try11.log          （整文件 RC=0，**无** `declaration uses sorry`）
    ├── axioms_all.log     （三件 closed 的 axioms 原文）
    ├── axioms_final3.log  （前两件的 axioms）
    ├── axioms_final2.log  （含 CIZMRRH / JKQEWGV3 / hno_of_no_isolated / localFan_p3.of_LocalFan）
    ├── axioms.log         （TAUSTAR 依赖逐件 axioms）
    ├── bridge_check.log   （probe_bridge RC=0，空日志）
    ├── bridge_axioms.log  （5 条桥 std-3）
    ├── probe_avail.log    （LA31 闭包内 CIZMRRH 等可用性）
    ├── try1–try10.log     （迭代过程，含被 olean 缺失阻塞的两次）
    └── base_compile.log
```
