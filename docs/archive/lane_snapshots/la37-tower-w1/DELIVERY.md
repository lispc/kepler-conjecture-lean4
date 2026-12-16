# DELIVERY.md — lane la37-tower-w1（LA37 形变塔塔主车道，塔 B5 波）

**一句话结论**：本波闭合 **5 件**——`LOCAL_FAN_RHO_NODE_PROS2_p37` / `LOCAL_FAN_FACE_FF_p37` /
`IVS_RHO_NODE_V_IN_FF_p37` / `EDGE_IN_LOCAL_FAN_DET_RHO_NODE_p37` / `LOCAL_FAN_SET_E_p37`
（全部 `#print axioms` = `[propext, Classical.choice, Quot.sound]` 标准三，零 sorryAx）。
LA37 own-sorry **19 → 14**（逐件点名见 §3）。整文件 standalone **RC=0、0 error、14 sorried**；
kit = 纯插入 +2 import +1 attribute +~76 行证明体/私助件，`git apply --check` PASS @`10476c97`，
5 件公开签名逐字未动（diff 中唯一 theorem 行是新 private 助件），主仓 tracked 零改动、收工 porcelain 净。

**开工即位勘误（必读）**：本开工单写的是"B2 阶段（kit 草案收敛 + 6-7 件目标体）"，但基线
`git log -1` = `10476c97`（11-04 08:15）的塔体实况是：**B2/B3/B4 已由前序车道落库**
（`7c162108` w5cB2 七件目标全闭 own-sorry 26→19；`a962e466` w5cB3 分段 6 段/9 件；
`49146928` tower-b4 段 7/7b/8 九件条件形）。本波按塔主身份续作 **B5**：B2 草案遗留的
kit-draft 中的 w5cB_ 助件早已全部收敛落库（见 scsgeneric-w5cB2 wave），故本波前沿 =
tower-b4 DELIVERY §2 的 **G1–G6 缺口**。侦察发现关键破局点：**LA5（LocalAuto5）的
fan-rho 物质 kit 已全部净证**（"purified by the B5 wave" 注记；`LOFA_IN_E_IMP_IN_FF`、
`DETER_RHO_NODE`、`LOCAL_FAN_RHO_NODE_PROS/PROS2`、`WRGCVDR_BIJ`、
`RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT` 等全为真实证明），且 AzimBridge 提供干净桥
`localFanEquiv_p35 : LocalFan ↔ localFan_p3`（`_p2`≡`_p3` 定义相等）。tower-b4 期
"LA5 物质不可消费"的裁定针对的是当时的 sorried 件（禁 sorryAx 入面）；今 LA5 已净，
消费即回归 LA37 各件 NEEDS 标记的本意（`EDGE_IN_LOCAL_FAN_DET_RHO_NODE_p37` docstring
原文即点名 LA5 的这两件）。本波闭合的五件正是该消费路径的直接兑现。

## 1. 本波闭合件表（5 件，全部标准三）

| # | 件 | 证法一句 | 公理面 |
|---|---|---|---|
| 16 | `LOCAL_FAN_RHO_NODE_PROS2_p37` | 桥 `w5cB5_to_localFan_p2`（= `localFan_p2.of_localFan_p3 (localFanEquiv_p35.mp h)`）后一行消费 LA5 `LOCAL_FAN_RHO_NODE_PROS2`（`rhoNode1_p2` ≡ `rhoNode1` 定义相等） | 标准三 |
| 6 | `LOCAL_FAN_FACE_FF_p37` | LA5 PROS2 两向：⊆ 由 `∀ d ∈ FF, d = (d.1, rho d.1)` + `WRGCVDR_BIJ`（fst 映 FF→V）；⊇ 由 PROS2.2 | 标准三 |
| 10 | `IVS_RHO_NODE_V_IN_FF_p37` | registry 2-正则合取（`(ee v E).ncard = 2`）取两相异邻点 → LA5 `LOFA_IN_E_IMP_IN_FF` 两边 → 双 `(v,·)` dart 用 `WRGCVDR_BIJ` 注入性排除 → `Classical.epsilon_spec` | 标准三 |
| 1 | `EDGE_IN_LOCAL_FAN_DET_RHO_NODE_p37` | 已净 `EDGE_FORM_IN_LOCAL_FAN_p37`（边 = 二元集）+ LA5 `LOFA_IN_E_IMP_IN_FF` + `DETER_RHO_NODE` + BijOn fst | 标准三 |
| 5 | `LOCAL_FAN_SET_E_p37` | ⊆ 同 #1 骨架；⊇ 由 PROS2.2 dart → `LOFA_DARTS_FF_UNION_SWITCH_FF`（FF ⊆ darts）→ ordPairs/selfPairs 二分，selfPairs 支由 2-正则（`EE_p2 v E = ∅` 与 `ncard = 2` 矛盾，`EE_p2` ≡ `ee` 定义相等）灭 | 标准三 |

公理面原文（logs/probe_axioms1.log）：五件全 `[propext, Classical.choice, Quot.sound]`；
三大目标 `SUB_LUNAR_DEFORM_LEMMA_p37` / `MHAEYJN_CONVEX_LOCAL_FAN_p37` / `MHAEYJN_p37`
维持 `[propext, sorryAx, Classical.choice, Quot.sound]`（零漂移）。

## 2. kit 形与稳定性

- `kit-tower-w1.diff`：+87/−9，应用于 `lean/Kepler/Text/LocalAuto37.lean`；
  `git apply --check` PASS @HEAD `10476c97`。
  - `+2 import`：`Kepler.Text.AzimBridge`、`Kepler.Text.LocalAuto5`（均已在 lake 构建内、
    零环：二者均不 import LA37；LA37 原本只 import LA1/LA4，LA2/LA3/TopologyFan 经
    二者传递可见）。
  - `+attribute [-instance] dartDecEq2 dartDecEq3`（置于 namespace/open 之后）：LA2/LA3
    把 `DecidableEq (V3×V3)` 的非可计算实例声明为全局 instance，新 import 后会改变本文件
    既有净证的实例解析（实测 `faceMap_mem_iter_p37` 处 synthesis 出 `dartDecEq3` 而冻结态
    inferred `instDecidableEqProd`，r6 编译报 "synthesized ≠ inferred"）；本地摘除恢复旧解析。
    该 attribute 只影响本文件 elaborate 环境，不改任何声明与公理面。
  - `−9 行` = 5 个 `sorry` 体 + `EDGE_IN_LOCAL_FAN_DET_RHO_NODE_p37` 的 4 行过时 NEEDS
    docstring（其 NEEDS 已兑现，替换为消费说明）。**5 件公开签名逐字未动**
    （diff 中 theorem 行仅 +private 助件）。
- 新 private 助件：`w5cB5_to_localFan_p2`（桥）、`w5cB5_mem_span_of_affSpan0`
  （`affineSpan {0,A,B}` ⊆ `span {A,B}`，`affineSpan_le` + submodule-as-affine）。
- 陈述冻结核查：`grep '^[+-]' kit | grep theorem` 仅 +助件一行 ✓。

## 3. own-sorry 台账（19 → 14，逐件点名）

闭合 5 件：`LOCAL_FAN_RHO_NODE_PROS2_p37`、`LOCAL_FAN_FACE_FF_p37`、
`IVS_RHO_NODE_V_IN_FF_p37`、`EDGE_IN_LOCAL_FAN_DET_RHO_NODE_p37`、`LOCAL_FAN_SET_E_p37`。

余 14 件（按阻塞分类）：
- **LA6 巨证链（3）**：`HKIRPEP_ALT_p37`、`LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37`、
  `LOCAL_CONVEX_NOT_COLLINEAR_p37` —— 阻塞于 LocalAuto6 的 `CARD_V_TWO_HAFL_CIRCLE`/
  `LOCAL_FAN_IVS_IN_V` 等仍为 sorried giant（实测 LA6 内 54 处 sorry）。
- **hypermap-iso（3）**：`BIJ_AND_MAP_COMM_p37`、`NODE_EDGE_COMM_LEMMA_p37`、
  `HYP_ISO_LEMMAA_p37` —— ELMS_OF_HYPERMAP_HYP kit。
- **XRECQNS/fan-transfer（1）**：`XRECQNS_UPDATE_p37`（Deformation.XRECQNS 移植）。
- **SUB_LUNAR 总装族（3）**：`SUB_LUNAR_DEFORM_LEMMA_p37`、`MHAEYJN_CONVEX_LOCAL_FAN_p37`、
  `MHAEYJN_p37`。
- **cross/iter 链（4）**：`CROSS_IN_SAME_DIRECTION_p37`、`ITER_CROSS_SAME_DIRECTION_p37`、
  `ITER_IN_AFF_GT_2_1_p37`、`AZIM_PI_ITER_LOCAL_FAN_p37` —— 本波已把前两件的完整证明
  做到收尾态（见 §5 Kit-draft），差最后一轮收敛。

## 4. TOWER-STATE（塔主 mandatory 节：供后续轮 resume）

**塔全景进度**：塔基（EDGE_FORM ✓，w5cB）→ B2（七件目标 ✓，own-sorry 26→19，`7c162108`）
→ B3（SUB_LUNAR 分段 1–6，九件 w5cB3_* ✓，`a962e466`）→ B4（段 7/7b/8 九件 w5cB4_* 条件形
✓，`49146928`）→ **B5（本波：fan-rho 五件 ✓，own-sorry 19→14）**。

**B5 已完成**：
- G1（`hdet` 物料之 `EDGE_IN_LOCAL_FAN_DET_RHO_NODE_p37`）**已闭**；
- G2/G3 的 LA5 侧物料（PROS/PROS2/DETER/WRGCVDR_BIJ/CHARACTER2）全部可经桥消费；
- `LOCAL_FAN_SET_E_p37` / `LOCAL_FAN_FACE_FF_p37`（fan 侧 E/FF 刻画）**已闭**；
- `IVS_RHO_NODE_V_IN_FF_p37`（G5 侧 ivs 物料，绕开仍 sorried 的 LA6 `LOCAL_FAN_IVS_IN_V`，
  用 2-正则 + 注入性自证）**已闭**。

**B6（下一波）工单与起点**（按依赖序）：
1. **CROSS 链收尾（预计 0.3 波，最高优先——证明体已写完 95%）**：
   `Kit-draft-w5cB5.lean` 内含 `w5cB5_mem_span_of_affSpan0` / `w5cB5_dot_ofLp`(rfl 传递) /
   `w5cB5_cross3_dot`(rfl) / `w5cB5_cross_dot_of_mem_affSpan0`（三重积=行列式+双重复行置零）
   四助件与 `CROSS_IN_SAME_DIRECTION_p37` / `ITER_CROSS_SAME_DIRECTION_p37` 全证明体
   （LA5 `RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT` 正点积 + 投影重构
   `k = (C ⬝ᵥ e)/(e ⬝ᵥ e)` + `{A,B,e}` 行列式非零张成全空间）。logs/r6.log/r7.log 定位到
   **8 处确定性收尾点**，逐一给出修法：
   (a) `AffineSubspace.mk` 本版构造器字段为 `smul_vsub_vadd_mem'`（λ 摘 `fun c hp₁ hp₂ hp₃ =>
       rw [vadd_eq_add, vsub_eq_sub, smul_sub]; exact Submodule.sub_mem (add_mem (smul_mem c
       hp₁) hp₃) (smul_mem c hp₂)`，p₁p₂p₃ 隐式）；
   (b) `Submodule.mem_span_pair` 结论序为 `p • a + q • b = z`（rw 方向 `← hz'`）；
   (c) `COLLINEAR_CROSS_0` 需 `|>.mp hc`（具名隐参后直接套 hc 缺 .mp）；
   (d) hU'-转换的 mpr 向须 `intro hz; rw [← _hU] at hz`（setOf-像集两形经 ext 后，
       U 侧不可 rintro-解构；mp 向 `rw [← _hU]` 后再 anonymous-constructor）；
   (e) `_he`-改写须经 `congrArg (fun x : V3 => (x : Fin 3 → ℝ)) _he`（V3 `⬝ᵥ` 内部展开为
       `.ofLp ⬝ᵥ .ofLp`，裸 `_he` 图样匹配不上；或先 ascription 固定句形再 rw）；
   (f) `heperp` 须先 `rw [_he] at heperp` 把 `cross3_p37 v (rho v)` 换成 `e`（e 是变元，非
       定义相等）；
   (g) span_induction 的高阶 unify 会把 p 抓成 `fun u => u ⬝ᵥ u = 0`，须显式
       `(p := fun u => ((C - k • e : V3) : Fin 3 → ℝ) ⬝ᵥ u = 0)`；
   (h) `Module.finrank_span_eq_card` 本版无名（Unknown constant）——实际名待查
       （Constructions.lean:460 处定理，包namespace 待认）；`Matrix.isUnit_iff_isUnit_det`
       的 `.mpr` 报 Function.mpr（解析歧义）——建议换 `(Matrix.isUnit_iff_isUnit_det
       (A := Matrix.of Mrow)).mpr` 显式 A 消歧，或改走
       `Matrix.det_ne_zero → LinearIndependent` 的替代桥。
   加上 `hPspanAB`-改写的 `↑(affineSpan)`-coe 与 affine-mem 双形（建议统一
   `(affineSpan ... : Set V3)` 句形过 set-eq）。**理论内容全部就位，纯 Lean 句法收敛。**
2. **G4（hdv/hdw，0.3–0.5 波）**：tower-b4 §2.4 列的 LA5 侧阻塞物
   `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`（LA5:6766 ✓ 已净）、`CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS`、
   `LOFA_IMP_NOT_COLL_IVS`、`AFF_GT_SAME_WITH_ENDS`（LA5:8316 ✓，over convexLocalFan_p2 +
   lunar_p2）——**大半已在 LA5 净化**；缺口 = `convexLocalFan_p2`/`lunar_p2` 与 registry
   `ConvexLocalFan`/`Lunar` 的桥（定义直抄，疑 `Iff.rfl` 级）+ 剩余件核对。
3. **G5（HKIRPEP 链，0.5–1 波）**：LA6 `CARD_V_TWO_HAFL_CIRCLE` 等 giant 仍 sorried，
   需在 LA6 或 LA37 就地重制（单列车道）。
4. **G1 残余/G2 核心非共线（G3）**：`LOCAL_FAN_CHARACTER_OF_RHO_NODE2`（LA5:7352 ✓ 已净）
   已可消费；`LOCAL_FAN_CHARACTER_OF_RHO_NODE3` 全树无名（仅 LA37 NEEDS 注记）——
   `ITER_IN_AFF_GT_2_1_p37` 的直接阻塞，需按 HOL local_lemmas.hl 重建。
5. **G6 总装**：d-窗口经 `w5cB3_affGt_window_all`（已净）+ G1/G2 物料 →
   `exact w5cB4_SUB_LUNAR_DF_cond ...`（tower-b4 接口已冻）；随后 MHAEYJN 双层 min 组装
   （SUB_LUNAR 与 MHAEYJN_CONVEX_LOCAL_FAN 闭后约 30–50 行）。

**风险与裁定待请示**：新增 2 import 是否触接缝（本波已验 standalone + apply-check，
未跑全 Assembly 闸——LA5/AzimBridge 名字经 LA37 传递可见，对 Assembly 无影响
（其本已全量 import），对仅 import LA37 的 LocalConcl 需闸验证）。

## 5. 文件清单（`$S=~/c17_backup/lane_snapshots/la37-tower-w1/`）

- `kit-tower-w1.diff`（sha256 `08e63845…dde44`；+87/−9；apply-check PASS @`10476c97`）
- `Work.lean`（= HEAD + kit，2047 行；sha256 `25e3d4ea…4b2a21`；standalone RC=0 / 0 error /
  14 sorried，logs/r_final.log）
- `Work_head.lean`（HEAD 原样拷贝，对账基线）
- `Kit-draft-w5cB5.lean`（CROSS 链收尾态全证明体 + 四助件；未达 RC=0 不入 kit，见 §4.1）
- `Evidence.md`（公理面原文 + RC/sorry 读数 + import/attribute 说明）
- `logs/`：`r0_baseline`（HEAD 基线 19 sorried 0 error）、`r1..r7`（收敛轮：r5 = 五件闭合
  GREEN、r6/r7 = CROSS 链两轮失败定位）、`probe_axioms1.log`（五件 + 三大目标公理面原文）、
  `probe_names.lean`/`probe_inst.lean`（API 名/实例表探针）、`r_final.log`（终检）。

## 6. 预算自报

- 工具调用 ~112/120；wall ~2.6h/3h。
- 编译轮次：r0 基线 → r1 → r2 → r3 → r4 → **r5（GREEN，五件闭合）** → r6/r7（CROSS 链，
  失败定位后按 §4.1 留 draft）→ r_final（回滚复验 GREEN）。
- 事故：一轮 r4 中 attribute 行被误编辑吞掉导致 instance 错误误判持续一轮；tranche-B 的
  "t6 probe 通过" 结论因 head 截断而误判（probe 输出截断处恰有后续错误）——教训：探针输出
  必须 `grep -c error` 计数而非肉眼 head。
