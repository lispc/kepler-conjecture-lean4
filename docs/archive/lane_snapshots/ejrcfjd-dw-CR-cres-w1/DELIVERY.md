# DELIVERY — 车道 `ejrcfjd-dw-CR-cres-w1`（LA35 EJRCFJD 深水攻坚：C 槽残余闭合 + E 槽一行装配 + hinjE 加件）

日期：2026-10-28。工作文件：`/tmp/la35split/lane_CR/LA35Sfx31u.lean`
（= 合并基底 M1 `/tmp/la35split/LA35Sfx31u.M1.lean` 9208 行逐字 + 纯文末追加
681 行（`cr_block.lean` 533 + `cr_block2.lean` 148），总 9889 行；
交付前 `head -9208 | cmp - M1` 通过；对 M1 的 patch 正反向 cmp IDENTICAL
（`kit-dw-CR.diff` 同存本目录））。

## 0. 终态探针（诚实口径）

`probe.log`（本目录同存）：`cd /tmp/la35split && script -q lane_CR/probe.log sh -c
'LEAN_PATH=/tmp/la35split:$(cat /tmp/leanpath.txt) nice -n 19
…/bin/lean -M 14000 lane_CR/LA35Sfx31u.lean; echo EXIT=$?'。

- **EXIT = 0，error 数 = 0**（全部为既有栈/本块 linter 警告，无 error 级问题）。
- 新件 `#print axioms` 终态实录（probe.log 同存）：
```
'Kepler.Text.crFanAug_p35' depends on axioms: [propext, choice, Quot.sound]
'_private…crHcol_p35' / crFan7New_p35 / crFan7NewEdge_p35 / crFan7NewEdgeHit_p35 /
crFan7NewEdgeDisj_p35 / crOpenConeMissEdge_p35 / crDartV_p35 / crDartW_p35 /
crAzimInjNbr_p35 / crApexRender_p35 — 全部 [propext, choice, Quot.sound]（标准三）
```
- 禁词（sorry/admit/native_decide/open Classical/maxHeartbeats 变更）零命中；
  既有行零改动（cmp）；未触 `lean/.lake/`、无 lake 子命令；主仓 tracked 零改动。

## 1. 交付清单（`Kepler.Text` 内，纯追加；除主件外全部 `private`）

### PART C — R-C1/R-C2 残余闭合

| 件 | 签名 | 说明 |
|---|---|---|
| `crConeOneOfSmul_p35` | `(hu0 : 0 ≠ u) (hr : 0 ≤ r) (hx : x = r•u) : x ∈ affGe {0} {u}` | 单点锥 smul 成员（Affsign witness） |
| `crGtPairRender_p35` | `(hv0 : 0 ≠ v) (hw0 : 0 ≠ w) (hwv : w ≠ v) (hx : x ∈ affGt {0} {v,w}) : ∃ s t, 0 < s ∧ 0 < t ∧ x = s•v + t•w` | 开锥严格渲染（affGePairRender_p35 严格版） |
| `crAzimConeRay_p35` | `(hy0 : y ≠ 0) (hc : 0 < c) (hx : x = c•z + t•y) (hnb/hnz/hnx) : azim 0 y b x = azim 0 y b z` | AzimSpec ray-shift 消费形（正缩放方位不变） |
| `crEdgePairElms_p35` | `(hF : FAN 0 V E) (he2 : e2 ∈ E) : ∃ y y', y ≠ y' ∧ e2 = {y,y'}` | Graph E 两元素提取（ncard_eq_two） |
| `crZeroConeEdge_p35` | `(hfan : ConvexLocalFan V E FF) (he2 : e2 ∈ E) : 0 ∈ affGe {0} e2` | 零向量在旧边锥 |
| **`crOpenConeMissEdge_p35`** | 根五 + hEE2 + `(he2 : e2 ∈ E)`：`x ∈ affGt {0} {p,q} → x ∈ affGe {0} e2 → x = 0` | **C 残余核心（开锥-旧边锥楔排除）**：内点支 = 面尾 dart `(y,db)` 的楔（hsub + hEE2 两邻居展开 `wedgeUnpackPair_p35`）+ `crAzimConeRay_p35` 正缩放 + LA35Pre `wedgeAzimCycle2_p35` 取定另一邻居；边界支 = 正缩放把 `y`/`y'` 归入对角开锥被 `noRayOfFaceTail_p35` 排除 |
| **`crFan7NewEdgeHit_p35`** | 根五 + hEE2 + `he2 : e2 ∈ E` + `hpE : p ∈ e2` + `hqE : q ∉ e2`：`cone{p,q} ∩ cone e2 = cone({p,q} ∩ e2)` | R-C2 含一支：RHS 塌缩 cone{p}；渲染分支（0/锥{q}-h7/锥{p}/开锥核）+ ⊇ 经 h7 单点锥 |
| **`crFan7NewEdgeDisj_p35`** | 根五 + hEE2 + `he2` + `hpE : p ∉ e2` + `hqE : q ∉ e2`：同上 RHS = {0} | R-C2 不交支 |
| **`crFan7NewEdge_p35`** | 根五 + hEE2 + `hdiag : {v,w} ∉ E` + `he2 : e2 ∈ E`：`affGe {0} {v,w} ∩ affGe {0} e2 = affGe {0} ({v,w} ∩ e2)` | **R-C2 全闭（e2 ∈ E 支）**：含双 = e2 = {v,w} 被 hdiag 排除；含一 = Hit；皆不含 = Disj |
| **`crHcol_p35`** | 根五 + hEE2：`¬ Collinear ℝ (insert (0:V3) {v, w})` | **R-C1 全闭（hcol，逐字期望形）**：hEE2 ⟹ v 有边（`edgeOfVertex_p35`）⟹ 面尾 dart（`tailOfEdge_p35`）⟹ `v ∉ affGt {0} {v,w}`（`noRayOfFaceTail_p35`）；共线给 `w = c•v`（`collinear3_iff_smul`，c ≠ 0），c<0 取 (1-c, 1)、c>0 取 (1/2, 1/(2c)) 归位均得 `v ∈ affGt`，矛盾 |
| **`crFan7New_p35`** | 根五 + hEE2 + hdiag：`∀ e2 ∈ (E ∪ {{v,w}}) ∪ {s \| ∃ u ∈ V, s = {u}}, affGe {0} {v,w} ∩ affGe {0} e2 = affGe {0} ({v,w} ∩ e2)` | **hfan7new 全形**：e2 ∈ E 支 + 对角自交支（inter_self）+ 单点支（u ∈ {v,w} 纯锥代数；u ∉ 复用 M1 `fan7AugSingletonKill_p35` + `edgeOfVertex_p35`） |

### PART 主件（public）

| 件 | 签名 |
|---|---|
| **`crFanAug_p35`** | `(hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w) (hsub : ∀ x ∈ FF, affGt {0} {v,w} ⊆ wedgeInFanGt_p3 x E) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}})` — 经 `PROVE_SLICING_FAN_p35` 装配：hcol 槽 = `crHcol_p35`，hfan7new 槽 = `crFan7New_p35`，hdiag = `diagNotEdge_p35`（M1） |

### PART E 槽一行装配

| 件 | 签名 |
|---|---|
| `crDartV_p35` | 根五中 hfan + hEE2 + hv：`(v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v,w}}) V := slotE_ofEE2_p35 hfan.1 hEE2 hv` |
| `crDartW_p35` | 同形：`(w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{v,w}}) V := by rw [Set.pair_comm v w]; exact slotE_ofEE2_p35 (v := w) (w := v) hfan.1 hEE2 hw`（换序：slotE 同件 v := w 时其 {v,w} 对随 v 换成 {w,v}，goal 用 pair_comm 回正序） |

### PART 加件（编排者续批，最低优先级）— hinjE 邻居方位单射

| 件 | 签名 |
|---|---|
| `crApexRender_p35` | `(hu0 : 0 ≠ u) (huy : u ≠ y) (hy0 : 0 ≠ y) (hx : x ∈ affGt {0,u} {y}) : ∃ a b, 0 < a ∧ x = a•y + b•u` | 双 apex 开锥渲染 |
| **`crAzimInjNbr_p35`** | 根五 + hEE2：`∀ u ∈ ⋃₀ (E ∪ {{v,w}}), ∀ z ∈ EE_p3 u (E ∪ {{v,w}}), Set.InjOn (azim 0 u z) (EE_p3 u (E ∪ {{v,w}}))` | **hinjE 全闭**。消费对接：B2a `b2AzimCyclePredInj_p35` 的 `hinj` 槽，W := `EE_p3 u (E ∪ {{v,w}})` 实例化 |

## 2. 接口前提逐条（含 hEE2 使用点）

| 件 | 消费前提 | hEE2 使用点 |
|---|---|---|
| `crHcol_p35` | 根五 + hEE2 | `edgeOfVertex_p35 (hEE2 v hv)` 供 v 的边 → `tailOfEdge_p35` 面尾 dart → `noRayOfFaceTail_p35` 楔排除 |
| `crFan7NewEdge_p35`（含 Hit/Disj） | 根五 + hEE2 + hdiag（仅 dispatcher 用 hdiag；Hit/Disj 不需要） | 传给 `crOpenConeMissEdge_p35`（其内 `hEE2 y hyV`：ncard 2 供 wedgeUnpackPair 的 `1 < ncard` 与两邻居分解）+ Hit/Disj 的开锥分支 |
| `crOpenConeMissEdge_p35` | 根五 + hEE2 + `he2 : e2 ∈ E` | `hEE2 y hyV` 供 `(y,db)` 楔展开（`wedgeUnpackPair_p35 hc2`）与 `EE_p3 y E = {db, c2}`（`Set.ncard_eq_two`） |
| `crFan7New_p35` | 根五 + hEE2 + hdiag | `edgeOfVertex_p35 (V := V) (hEE2 u huV)` 供单点支 `fan7AugSingletonKill_p35` 的 hedge |
| `crDartV_p35` / `crDartW_p35` | hfan + hEE2 + hv/hw | 直接转交 `slotE_ofEE2_p35` |
| `crFanAug_p35` / `crAzimInjNbr_p35` | 根五 + hEE2 | hEE2 整体喂 crFanAug → `hFE'.2.2.2.2.2`（增广 fan7′）与 fan6′ 非共线（hinjE）；内部再传 crHcol/crFan7New |

其余共性消费：`tailOfEdge_p35`（LocalFan）、`noRayOfFaceTail_p35`（ConvexLocalFan）、
`kchFFSubDart1_p35`（LocalFan）、fan6′/fan2（FAN 分量：`hFE'.2.2.2.2.1`、`hFE'.2.2.2.1`）、
锥代数六件（M1，纯）。

## 3. 消费形（总装波逐字取用）

```lean
-- hfanAug 全闭（hEE2 在手）：
have hfanAug := crFanAug_p35 hfan hv hw hwv hsub hEE2
  -- : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}})
-- 逐槽分量（如需单独用）：
have hcol  := crHcol_p35 hfan hv hw hwv hsub hEE2        -- hcol 槽期望形
have hdiag := diagNotEdge_p35 hfan hv hw hwv hsub        -- hdiag 槽（M1）
have hf7n  := crFan7New_p35 hfan hv hw hwv hsub hEE2 hdiag -- hfan7new 槽期望形
-- E 槽口：
have hdV := crDartV_p35 hfan hEE2 hv   -- (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v,w}}) V
have hdW := crDartW_p35 hfan hEE2 hw   -- (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{v,w}}) V
-- hinjE（B2a 对接）：
have hinjE := crAzimInjNbr_p35 hfan hv hw hwv hsub hEE2
  -- ∀ u ∈ ⋃₀ (E ∪ {{v,w}}), ∀ z ∈ EE_p3 u (E ∪ {{v,w}}), Set.InjOn (azim 0 u z) (EE_p3 u (E ∪ {{v,w}}))
```

## 4. C+E §3 残余清账

- **R-C1（hcol）**：✅ `crHcol_p35` 闭全（hEE2 路线，~45 行，未依赖 hnc）。
- **R-C2（hfan7new 的 e2 ∈ E 支）**：✅ `crFan7NewEdge_p35` 闭全（Hit/Disj/含双三分 +
  开锥核 `crOpenConeMissEdge_p35`；开锥核的 azim-0 平面论证按 §3 路线落地：AZIM_EQ 型
  正缩放方位不变 + azimCycle 另一邻居收口，~230 行）。
- **R-E1（FacePlacement）**：不在本车道任务书；hEE2 在手时经 M1 `lfVertKit_p35.1`
  由 `slotE_ofEE2_p35` 全闭（C+E 已 banked），本波 `crDartV/W_p35` 即其一行装配。
- **加件 hinjE**：✅ `crAzimInjNbr_p35` 闭全（fan7 路：AZIM_EQ `azim_eq_azim_iff`
  + 渲染定侧 + 增广 fan7′ 交锥 + fan6′ 矛盾，~148 行）。

## 5. 预算口径（系统 2× 自报）

- 工具调用（Bash/检索/编辑）：~48；墙钟 ~105 min。自报 2×：~96 调用 / ~210 min，
  与 ≤110 调用 / ≤2h 任务书预算相容。
- 探针轮次：主件 4 轮收敛（首轮 20 处 error → 定位 obtain 清源/不存在的
  `Set.mem_insert_self`/`Set.mem_singleton`、hinter/Hit-hint 目标形状、trans 方向、
  `edgeOfVertex_p35` 的 V 不可合成等）+ 加件 6 轮收敛（iff 关联、
  `le_or_lt` 不在本版 Mathlib → `Classical.em`+`not_lt.mp`、kchMemAffGePair 显式
  `z`、smul_zero 等）+ 终态 1 轮。探针纪律：发前 `ps aux` 查其他车道（曾等待
  lane_F2/lane_NC 两轮）；nice -n 19、-M 14000、单轮 ≤2 min ✓。

## 6. 文件清单（本目录 `$S`）

- `LA35Sfx31u.final.lean` — 终态工作文件（9889 行 = M1 9208 + 681 追加）。
- `kit-dw-CR.diff` — 对 M1 的追加 patch（`patch` 正反向 cmp IDENTICAL 已验证）。
- `cr_block.lean` / `cr_block2.lean` — 追加块源（主件波 / hinjE 加件波）。
- `probe.log` — 终态探针实录（EXIT=0、0 error、11 件 #print axioms 标准三）。
