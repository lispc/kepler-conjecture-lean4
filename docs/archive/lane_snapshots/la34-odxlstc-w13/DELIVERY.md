# DELIVERY — 车道 `la34-odxlstc-w13`（LA34：`IMJXPHR_p34` 硬阻塞 `ODXLSTCv2` 侦察）

- 日期：2026-11-05 · 工作区：`/tmp/la34-odxlstc-w13/` · 产物：`~/c17_backup/lane_snapshots/la34-odxlstc-w13/`
- 基线：**开工 HEAD `90eec3917970030e5f118ba2f3abc80443ecee73`**；收工时 HEAD 已推进到
  **`7cc506477e85cee09ef6be88736159defd1d1417`**（他车道落库）。
- 收工复核：`git show HEAD:lean/Kepler/Text/LocalAuto34.lean` 的 sha256 =
  `1971170056ace2065627060e71003f72555ee4a775d714710d0e5b1217143102` = `Work.lean` = 开工 base，
  **`APPLY_CMP_OK`**（字节级）。主仓 `git status --porcelain` = **空**（全程零 tracked/untracked 改动）。
- 纪律：只用 standalone `nice -n 19 lake env lean`（自有并发 1）；零 `lake build` / `auto_gate.sh` /
  官方地图仪器；零新 sorry、零 sorry 搬移、零陈述修正、零 LA28 改动；kit **空 diff**（`kit.diff` 0 B）。

## 0. 一句话结论

**陈述可原样搬入 LA34（只用 LA1/PackingAuto2 词汇，无 LA28 本地 def），但其 premise-free 真证在现有
clean corpus 下不可行，故止损**：LA28 的 `ODXLSTCv2_p28` 是 HOL `NUXCOEA.hl:7723` 的
**premise-free v2 定理**，其 HOL 证明只有一行实质内容——`MP_TAC` 参数版 `ODXLSTCv2` +
`REWRITE_TAC[MHAEYJN; ZLZTHIC]`；这两个巨件在 Lean 侧仍是 sorry（LA14 `ZLZTHIC_p14` 6 个 sorry；
LA37 `MHAEYJN_p37` + `MHAEYJN_CONVEX_LOCAL_FAN_p37` 2 个 sorry）。参数版链本身也未闭：LA31 的
`WW_DEFORMATION_CONVEX_LOCAL_FAN_p31` / `TAUSTAR_WW_DEFOR_p31` / `ODXLSTCv2_p31` 三件仍 sorry。
本轮没有向 LA34 写一个字节（`Work.lean` 与 HEAD 逐字节相同），产出为精确缺口、可编译的替代接线
（`logs/probe_bridge.lean`，RC=0）与 IMJXPHR 工单。

## 1. `ODXLSTCv2` 陈述与依赖分析

### 1.1 陈述（LA28:6955–6967，逐字）

```lean
theorem ODXLSTCv2_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ)
    (hs : isScsV39 s) (hmw : w ∈ MMsV39 s) (hk : s.k = k) (hk3 : 3 < k)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hnorm : ‖w l‖ ≠ 2)
    (hlt : ∀ i : ℕ, ¬(i % k = l % k) → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i)
    (hlunar : ∀ (V : Set V3) (E : Set (Set V3)) (v : V3),
      V = Set.range w → E = (Set.range fun i : ℕ => {w i, w (i + 1)}) →
        ¬ Lunar v (w l) V E) :
    False := by
  sorry
```

### 1.2 词汇审计：**不依赖 LA28 本地 def**

陈述只出现：`ScsV39` / `isScsV39` / `MMsV39` / `scsDiag` / `Lunar` / `V3`（全部 LocalAuto1）、
`h0`（PackingAuto2:463）、`dist` / `norm` / `Real.pi`（Mathlib）。LA28 只贡献 `ScsV39` 的同一份
LA1 类型（LA28 与 LA34 都 import `Kepler.Text.LocalAuto1`），没有 LA28 私有 def、notation 或 opaque。
**实测**：`logs/probe_stmt.lean`（import `Kepler.Text.LocalAuto34`，把 LA28 陈述写成 `def ... : Prop`）
`lake env lean` **RC=0**；参数版（`ZLZTHIC_prop_p34 → MHAEYJN_prop_p34 → …`）同文件一并 typecheck。
因此 **LA34 侧副本无需搬运任何 def，语义一致**。

### 1.3 两个不同的 HOL 锚（关键发现）

| HOL 定理 | 位置 | 形态 | Lean 对应 |
|---|---|---|---|
| `ODXLSTCv2`（参数版） | `ODXLSTC.hl:2692–3078`（concl 1695） | `ZLZTHIC_concl → MHAEYJN_concl → ODXLSTCv2_concl` | `LocalAuto31.ODXLSTCv2_p31`（LA31:2679，**sorry**） |
| `ODXLSTCv2`（v2，premise-free） | `NUXCOEA.hl:7723–7726` | `ODXLSTCv2_concl`（无前提） | `LocalAuto28.ODXLSTCv2_p28`（LA28:6955，**sorry**） |

v2 的 HOL 证明体（NUXCOEA.hl:7723–7726）逐字为：

```
let ODXLSTCv2=prove((ODXLSTCv2_concl),
  MP_TAC ODXLSTCv2
  THEN ASM_REWRITE_TAC[Lunar_deform.MHAEYJN;Zlzthic.ZLZTHIC]
  THEN MESON_TAC[]);;
```

即 **LA28 的陈述忠实于 HOL，但它是参数版 + 两个 registry 巨件之后的“加强版”**。这决定了缺口形态：
不是“搬一个 def”，而是“参数版 ODXLSTCv2 链 + ZLZTHIC + MHAEYJN”。

### 1.4 参数版证明的依赖清单（HOL 2692–3078 → Lean）

HOL 参数版 `ODXLSTCv2` 的证明只用下面这些件（`#print axioms` 实测见 `logs/`）：

| HOL 件 | Lean 现名 | 位置 | 状态（axioms） |
|---|---|---|---|
| `ww_defor` | `wwDefor_p31` | LA31:96 | clean（定义） |
| `WW_DEFOR_DEFORMATION` | `WW_DEFOR_DEFORMATION_p31` | LA31:120 | std-3 |
| `DEFORMATION_IN_BALL_ANNULUS` | `DEFORMATION_IN_BALL_ANNULUS_p31` | LA31:146 | std-3 |
| `DEFORMATION_DIST_LE_ALL_COM` | `DEFORMATION_DIST_LE_ALL_COM_p31` | LA31:371 | std-3 |
| `DEFORMATION_DIST_LE_BLL_COM` | `DEFORMATION_DIST_LE_BLL_COM_p31` | LA31:614 | std-3 |
| `WW_DEFORMATION_CONVEX_LOCAL_FAN`（LEMMA1，HOL 1758–1957） | `WW_DEFORMATION_CONVEX_LOCAL_FAN_p31` | LA31:1958 | **sorryAx** |
| `TAUSTAR_WW_DEFOR`（HOL 2557–2684） | `TAUSTAR_WW_DEFOR_p31` | LA31:2667 | **sorryAx** |
| `ODXLSTCv2` 组装（HOL 2692–3078） | `ODXLSTCv2_p31` | LA31:2679 | **sorryAx** |
| `JKQEWGV2` / `JKQEWGV3` | `JKQEWGV2_p23` / `JKQEWGV3_p23` | LA23:4759 / 5165 | std-3 |
| `CARD_V_EQ_SCS_K1` | `CARD_V_EQ_SCS_K1_p31` | LA31:1975 | std-3 |
| `VV_SUC_EQ_RHO_NODE_PRIME` / `SUM_AZIM_EQ_ANGLE_LE4` | `…_p35` / `…_p35` | LA35:18295 / 18316 | std-3 |
| `INTERIOR_ANGLE_SAME_WW_DEFOR0/1`、`CARD_FF_EQ_WW_DEFORMATION`、`DSV_WW_DEFOR_EQ`、`rho_fun_decreasing`、`WW_DEFOR_AFFINE_HULL`、`AZIM_DEFORMATION_GENERIC`、`WW_DEFOR_FF4/5/6`、`GENERIC_WW_DEFOR_RHO_NODE1_NOT_EDGE(2)` | 同名 `_p31` | LA31 各节 | 全 std-3 |

**结论**：参数版只缺 LA31 的三件（LEMMA1、TAUSTAR、组装），其余全 clean；这三件正是 LA31 的
“下一波”工单（w5cC2 估 3 波）。

### 1.5 premise-free 版本的额外前提（真正的硬缺口）

LEMMA1（`WW_DEFORMATION_CONVEX_LOCAL_FAN`）的 HOL 证明体对两个 registry 巨件做了两次
`MRESA_TAC th[...]`：

- `ODXLSTC.hl:1859`：`MRESA_TAC th[--e1; e1; V; E; FF; ww_defor (w l)]` —— 实参表恰为
  `ZLZTHIC_concl`（`∀ a b V E FF f, …`）；
- `ODXLSTC.hl:1947`：`MRESA_TAC th[--e; e; V; E; FF; ww_defor (w l); v; w'; w1]` —— 实参表恰为
  `MHAEYJN_concl`（`∀ a b V E FF f v w u, …`）。

而 Lean 侧：

| 件 | 位置 | 状态 |
|---|---|---|
| `ZLZTHIC_p14`（HOL `ZLZTHIC.hl:3742`） | LA14:5086 | **sorry**（LA14 余 6 个 sorry：3921/4342/4362/5067/5080/5097，含 `zlz_azim`、`XIV_ECAU`、`zlz_wedge_boundary`、`ZLZTHIC` 本体） |
| `MHAEYJN_p37`（HOL `lunar_deform.hl:4985`） | LA37:4177 | **sorry** |
| `MHAEYJN_CONVEX_LOCAL_FAN_p37`（HOL `lunar_deform.hl:3644`） | LA37:4139 | **sorry** |

`LocalConcl` 的 `ZLZTHIC_discharged`（:2198）与 `MHAEYJN_discharged`（:5050）只是这两个 sorry 的
shim（`@ZLZTHIC_p14` / `MHAEYJN_p37`），不产生新证明。

**因此**：LA28 的 premise-free `ODXLSTCv2_p28` 要闭，至少需要
`(A) 参数版 ODXLSTCv2`（LA31 的 3 件）+ `(B) ZLZTHIC`（LA14 的 6 件）+ `(C) MHAEYJN`（LA37 的 2 件）。
按各部分 HOL 体量与 LA14/LA37 的现状，这不是一个车道能收口的；本轮按工单授权止损。

## 2. 副本证明（未闭，两种变体与精确缺口）

### 2.1 变体 (a)：premise-free（与 LA28 逐字对齐）

- 陈述可搬、可 typecheck（§1.2），但**证明不可行**：依赖 §1.5 的 (A)+(B)+(C)。
- HOL 已证明其真（NUXCOEA.hl:7723），所以它不是伪命题；只是 Lean 侧缺货。
- 需要先落地的顺序：`LA14 ZLZTHIC`（6 件）与 `LA37 MHAEYJN`（2 件）→ LA31 参数版三件 → 最后
  一行 `MP_TAC`-式复合。粗估：ZLZTHIC 车道 ≥ 3 波、MHAEYJN ≥ 1 波、LA31 三件 ≈ 3 波。

### 2.2 变体 (b)：参数版（HOL 忠实，能服务 LA34 的 `IMJXPHR_p34`）

- 形态：`ZLZTHIC_prop_p34 → MHAEYJN_prop_p34 → (∀ s k w l, … → False)`；LA34 的
  `IMJXPHR_p34` 恰好带 `hz : ZLZTHIC_prop_p34`、`hm : MHAEYJN_prop_p34`，可直接消费。
- **接线已实测可编译**：`logs/probe_bridge.lean`（RC=0）把 LA31 的
  `ZLZTHIC_concl_p31`/`MHAEYJN_concl_p31`（箭头式窗口 `∀ t, -e < t → t < e →`）与 LA34 的
  `_prop_p34`（合取式窗口 `∀ t, -e < t ∧ t < e →`）双向桥接，并把
  `ODXLSTCv2_concl_p31` 重新定型为 LA34 参数版结论（定理
  `w13_ODXLSTCv2_parametric_from_p31`）。两者**不是 defeq**（窗口形状不同），必须显式桥（已给出）。
- 仍需 LA31 三件真证；按 w5cC2 的估计 ≈ 3 波（TAUSTAR 1.5–2 波、LEMMA1 1 波、组装 0.5 波）。
- 注意：变体 (b) **不能**直接消解 LA1 的 registry `ODXLSTCv2_concl`（LocalAuto1:2917，
  premise-free）——registry 用的是 v2 形态。消解 registry 仍需变体 (a)。

## 3. `IMJXPHR_p34` 工单（只侦察，未施工）

**对象**：LA34:7888 `theorem IMJXPHR_p34 (hz : ZLZTHIC_prop_p34) (hm : MHAEYJN_prop_p34) :
IMJXPHR_concl_p34`（concl def LA34:293）。HOL：`IMJXPHR.hl:9703–11028`（约 1310 行），
statement `IMJXPHR.hl:9682`；HOL 定理形是 `ZLZTHIC → MHAEYJN → IMJXPHR_concl`，LA34 的
`hz/hm` 参数是对 HOL 的忠实保留。

**HOL 结构（逐段）**：

1. `IMJXPHR.hl:9711` `MP_TAC ODXLSTCv2` → 对 `s k w l` 实例化 → `False`。这一步把假设栈里的
   “diag b 上界 / `‖w l‖ ≠ 2` / 严格 a 界 / `hJ` / `¬Lunar`”压成矛盾。
2. 两条对称支：`w (l+1)`（9747–10350）与 `w (l+k-1)`（10372–11028）。每支先
   `SUBGOAL_THEN s.a l (l+1) = dist …`（或 `l+k-1`）反证：若取等失败，则相邻索引满足严格
   `hlt`，再用 ODXLSTCv2 得 `False`。
3. 正支按 IMJXPHR 主证明：构造 `v3_defor_v4` 参数（`x1 x2 x6 v1 v2 a`，由 `haff`/
   `hnc` 的几何给出），用
   `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1`（LA34:5214）给凸局部扇、
   `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_SUC`（LA34:1410）与
   `DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM`（LA34:2413）给 a/b 界、
   `V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION`（LA34:1128）给球壳、
   `TAUSTAR_V3_DEFOR`（LA34:5938）给 taustar 严格下降，最后用 `MMs → BBprime2` 的
   taustar 最小性反证。
4. **13 个 HOL 依赖全部已在 LA34/LA23/LA35/LA5 闭且 std-3**（本轮实测，见 `logs/probe_deps.log`）：
   `BBS_IMP_CONVEX_LOCAL_FAN_p34`、`V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1(_TWO_CASES)_p34`、
   `TAUSTAR_V3_DEFOR(_TWO_CASES)_p34`、`DEFORMATION_DIST_LE_V3_DEFOR_A_COM_SUC(_TWO_CASES)_p34`、
   `DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM(_TWO_CASES)_p34`、
   `V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION_p34`、`EQ_W_L_IN_BBS_p34`、
   `INTERIOR_ANGLE_SAME_V3_DEFOR1(_TWO_CASES)_p34`、`JKQEWGV2_p23`、`JKQEWGV3_p23`、
   `VV_SUC_EQ_RHO_NODE_PRIME_p35`、`SUM_AZIM_EQ_ANGLE_LE4_p35`、`INTERIOR_ANGLE1_POS`、
   `LOFA_IMP_DIS_ELMS23`、`LOCAL_FAN_IN_FF_NOT_COLLINEAR`、`FAN_IMP_V_DIFF`。
5. **结论**：主证明本身可按 w12 的 400–600 行估；但它的入口（第 1 步）必须是 ODXLSTCv2。
   在变体 (a) 未闭前，`IMJXPHR_p34` 不能启动。若走变体 (b)，因为 LA34 的 `IMJXPHR_p34`
   带 `hz/hm`，**参数版 ODXLSTCv2 就足够**；随后主证明可独立推进（2 波量级）。
6. **口径警告**：LA34 的 `IMJXPHR_p34` 是参数版（hz/hm），而 LA1 的 registry
   `IMJXPHRv2_concl`（LA1:2928）与 LA28 的 `IMJXPHRv2_p28`（LA28:6936）是 premise-free 版。
   即使 LA34 参数版闭合，也**不能**单独消解 LA1 registry；registry 的消解仍要 ZLZTHIC+MHAEYJN
   （LocalConcl 的 `IMJXPHRv2_discharged` 走 LA28 的 premise-free twin，而 twin 仍 sorry）。
   LA34 文件头“DISCHARGES: IMJXPHR_p34 discharges the IMJXPHRv2_concl registry sorry”是旧口径，
   与本文件实际签名不符，集成侧需裁决。

## 4. kit 删除面核对

- `kit.diff`：**0 字节**（空 diff）。
- `Work.lean`：与开工 base、与收工 HEAD 的 `lean/Kepler/Text/LocalAuto34.lean` **逐字节相同**
  （sha256 `1971170056ace2065627060e71003f72555ee4a775d714710d0e5b1217143102`，`cmp` PASS）。
- 删除面 = **∅**：未删任何 `sorry` 行、未删任何注释、未改任何陈述；`LocalAuto34` 计数保持
  7892 行、258 个声明、1 个 own-sorry（`IMJXPHR_p34`，base_compile.log 实测）。
- 未触碰 `LocalAuto28`（只读副本 `readonly_la28.lean`，与 HEAD 相同）；未触碰其它文件；
  主仓 `git status` 空。

## 5. 预算自报

- 工具调用：约 **58 / 120**。
- 墙钟：约 **15 min**（工期目录 05:41:46 建立，收工 05:51；含前置只读侦察；未超 3 h）。
- standalone `lake env lean`：**7 次**，全部 `nice -n 19`、自有并发 1：
  base 整文件 ×1（RC=0，1 sorry，59 s 量级）、probe ×6（LA31/LA14/LA37、defeq、statement、
  deps、bridge、LA28；其中 `probe_bridge`/`probe_stmt`/`probe_deps`/`probe_la28` RC=0，
  `probe_la31` 的 defeq 段因未 import LA34 报 4 个 unknown identifier、`probe_defeq` 因窗口形状
  非 defeq 报 4 个 type mismatch —— 都是预期探针结果，已用 `probe_bridge` 显式桥修正）。
- 零 `lake build`、零 `auto_gate.sh`、零官方地图仪器。

## 6. 风险 / 诚实边界

1. **“唯一硬阻塞”口径不完整**：ODXLSTCv2 自身是 5 件未闭件之上的塔（LA31 三件 + LA14 ZLZTHIC +
   LA37 MHAEYJN）。把 ODXLSTCv2 当成单件攻，会在 LEMMA1 的两次 `MRESA_TAC` 处撞上 registry 巨件。
2. **premise-free vs 参数版**：LA28 的 `ODXLSTCv2_p28` / `IMJXPHRv2_p28` / `NUXCOEAv2_p28` 是
   HOL 的 `*v2`（premise-free）形态；LA34 的 `IMJXPHR_p34` 是参数形态。两者不是同一命题，
   不能互替；集成侧若用 LA34 参数版去“消解 registry”，会漏掉 ZLZTHIC/MHAEYJN。
3. **LA31 可 import 但含 3 sorry**：LA31 的闭包 109 模块，不含 LA34（DAG 实测，无环）；
   LA34 当前闭包 88 模块，不含 LA31。未来若 `import Kepler.Text.LocalAuto31`，本身安全，但
   **只能消费其 std-3 件**；`WW_DEFORMATION_CONVEX_LOCAL_FAN_p31`/`TAUSTAR_WW_DEFOR_p31`/
   `ODXLSTCv2_p31` 三件仍是 sorryAx，不得消费。
4. **窗口形状非 defeq**：LA31 的 `_concl_p31` 用 `∀ t, -e < t → t < e →`，LA34 的 `_prop_p34`
   用 `∀ t, -e < t ∧ t < e →`。`probe_defeq` 证明二者**不是 defeq**；`probe_bridge` 给出四条
   propositional 桥（RC=0），后续车道必须走桥，不能指望 unification。
5. **kit base 口径**：开工 `90eec391`，收工 `7cc5064`；两次 `git show HEAD:…LocalAuto34.lean`
   与 base 逐字节一致（`APPLY_CMP_OK`）。若主控再动 `LocalAuto34`，需重跑 apply-check。
6. **本车道不承诺 e2e / K_REACH / ORPHANS**；公理面是 standalone kernel `#print axioms`。
7. **LA14/LA37 olean 可加载但均 sorryAx**：`probe_la31.log` 实测
   `ZLZTHIC_p14 = [propext, sorryAx, Classical.choice, Quot.sound]`、
   `MHAEYJN_p37 = [propext, sorryAx, Classical.choice, Quot.sound]`。

## 7. 产物清单

```
~/c17_backup/lane_snapshots/la34-odxlstc-w13/
├── DELIVERY.md          （本文件）
├── Evidence.md          （命令、哈希、行锚、axioms 原文、闭包计算）
├── Work.lean            （= base = 收工 HEAD 的 LocalAuto34.lean，byte-identical）
├── kit.diff             （0 字节，空 diff）
└── logs/
    ├── base_compile.log （整文件 RC=0，1 sorry = IMJXPHR，7892 行）
    ├── probe_la31.lean/.log（LA31/LA14/LA37 axioms + 3 件 sorry 探针）
    ├── probe_defeq.lean/.log（_p31 vs _p34 窗口形状非 defeq 反证）
    ├── probe_stmt.lean/.log（LA28 陈述在 LA34 词汇下 typecheck，RC=0）
    ├── probe_deps.lean/.log（IMJXPHR 13+ 依赖 std-3）
    ├── probe_bridge.lean/.log（_p31→_p34 参数版桥，RC=0）
    └── probe_la28.lean/.log（LA28 三件 sorryAx + 精确签名）
```
