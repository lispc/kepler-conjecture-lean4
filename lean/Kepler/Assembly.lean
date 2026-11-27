/-
  Kepler/Assembly — Phase 6 装配脊柱（P6-A 工作副本，编译验证在 /tmp/p6a/）。

  设计：`docs/phase6-spine.md`（2026-09-19 审定稿）。
  政策：`DECISIONS.md` 2026-09-17 条——sanctioned sorry 仅允许出现在显式接口占位。

  镜像对象（HOL Light Flyspeck，reference/flyspeck commit 1ce0353）：
  - `text_formalization/general/the_kepler_conjecture.hl`：最终装配
    `import_tame_classification ∧ linear_programming_results ∧ the_nonlinear_inequalities
      ⟹ the_kepler_conjecture`（`kepler_conjecture_with_assumptions_and_archive`，:69-85）；
  - `text_formalization/general/the_main_statement.hl:170-175`：
    `kepler_conjecture_with_assumptions`（文字侧 capstone）。

  接口冻结 2026-09-19，2026-09-21 方向 A 深挖：`textCapstone` 已从 sorry
  占位展开为真证明（§2b TameSpine 骨架 + §2c 接口占位承接其债务）；
  `linearProgrammingResults` 占位定理仍在；
  第四占位 `goodListArchive` 已由 P6-C 闭合为真证明；
  `assembly` 本体是真证明（对照 HOL tactic 脚本逐行翻译）。
  2026-10-08 T1 自上而下第一波：接口 1 `nonlinearInequalities` 的单根 sorry
  展开为 §2a' 六分量具名骨架件的显式装配（15 枚：14 开放骨架 + 1 真装配）；
  `CertifiedIneqHolds` 语义按 §2a 处方落诚实最小形（试点查表，键
  `"3397113841"` 端到端闭合 = 会师点）。
  2026-11-06 lp-registry 车道：LP 分量真化——`idsLpIneqs := lpIneqsIds`
  （127 条），`CertifiedIneqHolds := lpIneqProp`（`LpIneqProps.lean`
  机械转写的 127 条字面命题）；`LpIneqs` 从空量化恒真变为 127 条真债。
-/
import Kepler.Statement
import Kepler.NliBanks16
import Kepler.NliBanks18  -- nliCell3QZECFICwt0corner 真证（math5-w4）
import Kepler.NliBanks27  -- nliCell3QZECFICwt2A 62-cell 真证（cell3-wt2a-prod-w1）
import Kepler.Targets.Wt2A  -- nliCell3QZECFICwt2A 验收下沉（90 件闭包，2026-11-20）
import Kepler.Graphs
import Kepler.Text.Fan
import Kepler.Text.PackingAuto2
import Kepler.Text.PackingAuto18
import Kepler.Text.PackingAuto21
import Kepler.Text.PackingAuto22
import Kepler.Text.PackingAuto22PackIneqA  -- nliPackIneqDefA 接线（packIneqAWAZLDCD）
import Kepler.Text.NliSqrt8  -- nliCell3QZECFICwt0sqrt8 真证（cell3-sqrt8-build-w1）
import Kepler.Text.NliQitnpea  -- nliRestQITNPEA4003532128a 纯代数真证（qitnpea-w1）
import Kepler.Text.TaylorSecond.W1DCAssemblyFinal  -- nliCell3QZECFICwt1 真证（wt1 D1=221 DC 证书组装，2026-11-26）
import Kepler.Text.PackingAuto25
import Kepler.NliBanks
import Kepler.NliBanks2
import Kepler.NliBanks3
import Kepler.NliBanks4
import Kepler.NliBanks5
import Kepler.NliBanks8
import Kepler.Text.TameCorrMain
import Kepler.Text.Gamma4Feed
import Kepler.Text.Hypermap
import Kepler.Text.ContraFan
import Kepler.Text.LocalAuto16
-- J5-9 会师（2026-11-11）：`jcajydu` 接口占位填证——Reduction5 侧
-- `jcajyduReduction5`（U 段 + K 链 + D1 全链真证，标准三零未证公理）。
import Kepler.Text.Reduction5J5JcajyduFinal
-- la1concl-reroute（2026-10，lane la1concl-reroute-w1；施工图
-- la1reroute-w1）：LocalConcl 装配层进 e2e 锥——(c1) 上移装配点。本文件两个
-- 消费点（linearProgrammingResults / textCapstone）改引
-- `nonlinear_imp_lp_main_estimate_p16_discharged`，LA1 注册表 21 件
-- `*_concl` 箭头经 LocalConcl `_discharged` 出口在锥内消费（债务面不变，
-- 债随证明项流动）。无环：全树零 LocalConcl importer + 模块闭包
-- 计算（la1reroute-w1 §1.2）。
import Kepler.Text.LocalConcl
import Kepler.Text.PackingConcl
import Kepler.Text.PackIneqBiefjhuClose
-- TSKAJXY-XLLIPLS 全盒装配落地（tskasm-land-w1，2026-11-18）：`packIneqTskXLLIPLS`
--（6,612 叶证书树 + PosTree 覆盖树，全标准三）闭合下方 `nliTskXLLIPLS`。
import Kepler.Text.PackIneqTskXLLIPLSClose
import Kepler.Text.TameLp
import Kepler.Text.TameLpPerimeter
import Kepler.Assembly.GoodListDefs
import Kepler.Assembly.GoodListAll
-- T1 自上而下第一波（2026-10-08）：六 ID 清单数据（P6-E 生成件，零依赖）+
-- `CertifiedIneqHolds` 查表的试点链（G4 证书 C3397113841 + 粘合 + 语义命题）。
import Kepler.Assembly.IdLists
import Kepler.Assembly.IneqPilot
-- lp-registry 车道（2026-11-06）：HOL `lp_ineqs` 127 条注册表（生成件），
-- `CertifiedIneqHolds` / `idsLpIneqs` 在此接线。
import Kepler.Assembly.LpIneqProps
-- nli A1 车道（2026-10-22）：rest 20 `FWGKMBZ` 的在库 G4 证书（605 分片 + Base，
-- 205,418 叶；导出 `CFWGKMBZ_pos`）。证书模块自包含，不依赖 Assembly。
import Kepler.Interval.Cases.CFWGKMBZ
-- nli A2-W2 车道（2026-10-30）：rest 9 `QITNPEA 3725403817` 的 G4 证书粘合
--（964,984 叶 / 2,775 分片 + Base；`A2QITNPEAGlue`：ite 树 = atn2 逐臂桥 +
-- `39/25 − dihY` 恒等式；导出 `nliRestQITNPEA3725403817_slot` 前提槽）。
import Kepler.A2QITNPEAGlue
-- 证书顶模块（olean 回灌自 A2 车道克隆，源 md5 一致）；`_pos` 在下方代入点填充，
-- 照 A1 `CFWGKMBZ` 先例直接 import 顶模块。
import Kepler.Interval.Cases.CQITNPEAx3725403817
-- nli N2 车道（2026-10-23）：rest 1 `6096597438 b` 的 G4 证书（78 叶；
-- `BBTreeGD`/CertGD 路径，避开头条 CertG 的 SF-42 pilot 重编失败）。
-- 表达式与原 case 数学恒等（sin 节点按
-- `sin t = ite (t<3/4) (sin t) (cos |π/2−t|)` 编码，绕开 Trans.lean
-- `sinGen` 在 (1,2.25) 的覆盖空洞）；closed atan(1) 走 `atan1K` pi4D。
import Kepler.Interval.Cases.C6096597438b
import Kepler.TextCapstone

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

-- hotfix 2026-11-01: LocalAuto3 全局实例 dartDecEq3 经 LocalAuto16→LA27→LA35→LA3
-- 泄入本文件，与定义层烘焙的 instDecidableEqProd 不合一（全文直译 24 处报错）。
-- 仅本文件本地屏蔽；需 dartDecEq3 型条款时显式携带。
attribute [-instance] Kepler.Text.dartDecEq3

-- 实例盾（2026-10-12 A7，随 `import Kepler.Text.TameLp` 引入）：TameLp 的闭包
-- 带入全局实例 `LocalAuto2.dartDecEq2 : DecidableEq (V3 × V3)`，与本文件既有的
-- `instDecidableEqProd` 解析竞争（§2c.8 A5 代码按后者钉死）。此处把 dartDecEq2
-- 在本文件内降为 0 优先级 local instance，恢复 import 前的解析行为。
attribute [local instance 0] dartDecEq2

namespace Kepler.Assembly

/-! ## 1. 缺失谓词的最小镜像 def（各带 HOL 出处） -/

/-- Named projection of `Contravening` component 1/7（HOL `packing V`）. -/
theorem proj_nliContrav_Packing (V : Set V3) (hc : Contravening V) :
    Packing V := hc.1

/-- Named projection of `Contravening` component 2/7
（HOL `V SUBSET ball_annulus`）. -/
theorem proj_nliContrav_BallAnnulus (V : Set V3) (hc : Contravening V) :
    V ⊆ ballAnnulus := hc.2.1

/-- Named projection of `Contravening` component 3/7（HOL `scriptL V > &12`）. -/
theorem proj_nliContrav_ScriptL (V : Set V3) (hc : Contravening V) :
    scriptL V > 12 := hc.2.2.1

/-- Named projection of `Contravening` component 4/7（HOL scriptL 极大性）. -/
theorem proj_nliContrav_ScriptLMax (V : Set V3) (hc : Contravening V) :
    ∀ W : Set V3, Packing W → W ⊆ ballAnnulus → scriptL W ≤ scriptL V :=
  hc.2.2.2.1

/-- Named projection of `Contravening` component 5/7（HOL
`CARD V = 13 \/ CARD V = 14 \/ CARD V = 15`；:660 裸链位 `hc.2.2.2.2.1`
的具名形态）. -/
theorem proj_nliContrav_Card (V : Set V3) (hc : Contravening V) :
    V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15 := hc.2.2.2.2.1

/-- Named projection of `Contravening` component 6/7（HOL
`surrounded_node (V, ESTD V)`；:2598 裸链位 `hc.2.2.2.2.2.1` 的具名形态）. -/
theorem proj_nliContrav_SurroundedESTD (V : Set V3) (hc : Contravening V) :
    ∀ v ∈ V, surroundedNode V (ESTD V) v := hc.2.2.2.2.2.1

/-- Named projection of `Contravening` component 7/7（HOL
`surrounded_node (V, ECTC V) \/ (norm v = &2)`；:2603 裸链位
`hc.2.2.2.2.2.2` 的具名形态）. -/
theorem proj_nliContrav_SurroundedECTC (V : Set V3) (hc : Contravening V) :
    ∀ v ∈ V, surroundedNode V (ECTC V) v ∨ ‖v‖ = 2 := hc.2.2.2.2.2.2

/-! ### 1a. list_hypermap 机器（`formal_lp/hypermap/ssreflect/list_hypermap-compiled.hl`）

`listPairs` / `listOfDarts` / `nextEl` / `prevEl` / `findFaceDarts` /
`eList` / `fList` / `nList` / `GoodList` / `AllGoodList` 已下沉至
`Kepler/Assembly/GoodListDefs.lean`（P6-C：使 archive 逐图 `native_decide`
分片不必 import 本脊柱、公理审计不被接口 sorry 污染），经 import 可见，
对外签名不变。 -/

/-- Named projection of `TheNonlinearInequalities` component 1/6
（`pack_nonlinear_non_ox3q1h`）. -/
theorem proj_nli_PackNonlinearNonOx3q1h (h : TheNonlinearInequalities) :
    pack_nonlinear_non_ox3q1h := h.1

/-- Named projection of `TheNonlinearInequalities` component 2/6
（`ox3q1hP25`）. -/
theorem proj_nli_Ox3q1hP25 (h : TheNonlinearInequalities) : ox3q1hP25 := h.2.1

/-- Named projection of `TheNonlinearInequalities` component 3/6
（`main_nonlinear_terminal_v11`）. -/
theorem proj_nli_MainNonlinearTerminalV11 (h : TheNonlinearInequalities) :
    main_nonlinear_terminal_v11 := h.2.2.1

/-- Named projection of `TheNonlinearInequalities` component 4/6（`LpIneqs`；
:5381 裸链位 `hnl.2.2.2.1` 的具名形态）. -/
theorem proj_nli_LpIneqs (h : TheNonlinearInequalities) : LpIneqs := h.2.2.2.1

/-- Named projection of `TheNonlinearInequalities` component 5/6
（`PackIneqDefA`）. -/
theorem proj_nli_PackIneqDefA (h : TheNonlinearInequalities) : PackIneqDefA :=
  h.2.2.2.2.1

/-- Named projection of `TheNonlinearInequalities` component 6/6
（`KcblrqcIneqDef`）. -/
theorem proj_nli_KcblrqcIneqDef (h : TheNonlinearInequalities) :
    KcblrqcIneqDef := h.2.2.2.2.2

/-! ### 2a'. T1 中层骨架 —— 单根接口 sorry 的六分量展开（2026-10-08，
自上而下第一波）

`nonlinearInequalities`（§3）的证明体从单根 `sorry` 换成对下方具名骨架件的
显式装配；sorryAx 债务从「一个黑箱接口」分解为**按分量、按清单结构记账**的
骨架节点（主定理可达债务图 T 线第一层：15 枚具名骨架件 = 14 枚开放骨架 +
1 枚真装配，另有 §2a 查表上的会师点真叶 1 枚）。骨架形一律
`theorem nliX : <分量> := sorry`（内联形），每件带 HOL/ineq.hl 出处 +
底层资产状态（已闭合可证 / deferred-compute / 真缺口）+ `-- NEEDS:` 记账。

底层资产口径（STATUS.md Phase 4，诚实标记用）：非线性求解层 **68/176 y 空间
闭合**（bb_arb 证书多数不在库——旧机丢失）、**G4 内核端到端 8 案**、92 prep
家族证据链降级**待重做**、**16 条真残余**；155 定义闭包 **B=112/124 就位**
（余批赖 LA38 未移植 lane）。自下而上会师点 = `CertifiedIneqHolds` 查表
（§2a，现含试点键）+ `Kepler.Interval.Cases.*` 在库证书
（C3397113841 / C1965189142x34 / C3253650737 / C4717061266 /
C2570626711p200 / C549*）。 -/

/-! #### 分量 1/6 `pack_nonlinear_non_ox3q1h`（81 条；PA21 MERGE-INEQ wave 0
route A' 结构化：19 条消费切片 = cell3 7 + TSKAJXY 10 + GRKIBMP 2，加 62 条
rest 叶） -/

/-! **中层骨架 1a/1b 拆条波（2026-10-13 nli 接线波前置展开，rest 波样式套用）**：
`cell3_bank` 七条与 `tsk_bank` 十条逐条具名拆单——`nliCell3<NAME>` /
`nliTsk<NAME>` 共 17 枚，与 PA21 对应 `bank_*` def 一一对应（盒形/结论直录
PackingAuto21.lean:205-355），位次 1a k/7、1b k/10 = bank 合取序
（PackingAuto21.lean:388/382；cell3_hyp = merge_ineq.hl:3490-3495、
tsk_hyp = merge_ineq.hl:1370-1377 string 序）。本波真闭合 2/17
（`#print axioms` = 标准三公理，路线照 rest 2 常数算术先例）：1b-9
`TSKAJXY-delta_x4`（`deltaX4` 二次型盒区间算术，十枚单项 `mul_le_mul`
界 + linarith，最坏角组合 ≈58.58 > 0）与 1b-10 `TSKAJXY-eulerA`
（`Real.le_sqrt` 单调性 + 常数区间算术，`eulerAX` 四项逐项下界
11.2+0+7.7999+7.7999，真余量 ≈26.8）。其余 15 条为几何/实分析内容件
（`gamma3fXDivSqrtdelta`/`gamma4fgcy`/`eta_y`/`solEuler*`/`rad2X`/
`lmfun` 族，需逐条 G4 证书），维持 NEEDS 记账骨架。 -/

/-- 1a 1/7：HOL ineq entry `QZECFIC wt0`（ineq.hl:1372；PA21
`bank_QZECFICwt0`，盒 [1,1]³×[2.01,2hmin]×[2,2hmin]²）。资产状态：
deferred-compute（`gamma3fXDivSqrtdelta` 实分析内容，证书不在库）。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliCell3QZECFICwt0 : bank_QZECFICwt0 := sorry

/-- 1a 2/7：HOL ineq entry `QZECFIC wt0 corner`（ineq.hl:1389；PA21
`bank_QZECFICwt0corner`，盒 [1,1]³×[2,2.01]³）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliCell3QZECFICwt0corner : bank_QZECFICwt0corner :=
  Kepler.NliBanks18.nb18_bank

/-- 1a 3/7：HOL ineq entry `QZECFIC wt0 sqrt8`（ineq.hl:1406；PA21
`bank_QZECFICwt0sqrt8`，盒 [1,1]³×[2hplus,√8]×[2,2hmin]²，析取第二支
`eta_y y4 y5 y6 ^ 2 > 2`）。资产状态：真证（cell3-sqrt8-build-w1，2026-11-19）：
右支 = δ<0 ⇒ eta²>2（NliBanks18 §12 复证）；左支 = `NliSqrt8.s8_bank` 的
26-cell antitone-角点证书电池（perSlot+prodMin，`w2a_cell` 孪生；全盒精确
有理 margin 最小 +2.6398e-4）。 -/
theorem nliCell3QZECFICwt0sqrt8 : bank_QZECFICwt0sqrt8 :=
  Kepler.Text.NliSqrt8.s8_bank

/-- 1a 4/7：HOL ineq entry `QZECFIC wt1`（ineq.hl:1425；PA21
`bank_QZECFICwt1`，盒 [√2,√2]³×[2hmin,2hplus]×[2,2hmin]²，`h0cut y4`
参数化双支）。资产状态：**已证**（2026-11-26）：D1=221 箱全量 DC 证书
（`W1DC_*` 221 模块，每箱 8 条 axioms 标准三）+ 端点单调组装
`W1DCAssemblyFinal.wt1_bank = bank_QZECFICwt1_of_core wt1_hcore`
（9 个 `W1DCAssembly<case>.case_pos` 经 `Wt1Glue.cover_all_flat` 覆盖）。 -/
theorem nliCell3QZECFICwt1 : bank_QZECFICwt1 :=
  Kepler.Text.TaylorSecond.W1DCAssemblyFinal.wt1_bank

-- 1a 5/7：HOL ineq entry `QZECFIC wt2 A`（ineq.hl:1443；PA21
-- `bank_QZECFICwt2A`，盒 [√2,√2]³×[2hmin,√8]²×[2,2hmin]，`h0cut y4/y5`
-- 参数化双支）。证明已下沉至 `Kepler.Targets.Wt2A`（同一 `Kepler.Assembly`
-- 名字空间、同一陈述/证明项），使目标验收闭包从完整 Assembly 容器降到 90 件；
-- 此处不再重复声明。（ERRATA 2026-11-23：`1ec06b28` 下沉时遗留孤儿 docstring
-- 使 Assembly 自 11-20 起语法不可编译，被池内旧 olean 掩盖三日；改普通注释修复，
-- 零陈述/证明变更。）


/-! ## W2b 服务块（nli-w2b-hminus 车道 2026-10-28）：`hminus` 下界与
`[2hminus,√8]` 盒上的 eta_y² 逐槽保序机件。 -/

/-- w2b 服务件：√2 双侧有理界（自足版；`Kepler.Interval.sqrt2_bounds` 在
探针 import 闭包外，此处按同法自证）。 -/
private theorem w2bsqrt2 :
    (1.4142:ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (1.4143:ℝ) := by
  refine ⟨?_, ?_⟩
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · have h1 : Real.sqrt 2 ≤ Real.sqrt ((1.4143:ℝ)^2) := Real.sqrt_le_sqrt (by norm_num)
    have h2 : Real.sqrt ((1.4143:ℝ)^2) = (1.4143:ℝ) := Real.sqrt_sq (by norm_num)
    linarith

set_option maxHeartbeats 1000000 in
/-- w2b 服务件：区间定号核心。在 [1.2, 1.225] 上 `marchalQuartic x < lfun x`
（√2 线性化：对 u=√2 斜率 K(x) ≤ 0，取上界 1.4143 处 Q 值；Q 在 x = 1.225 − d
的 d-展开证书逐系数定号）。 -/
private theorem w2bMqLtLfun (x : ℝ) (hlo : (1.2:ℝ) ≤ x) (hhi : x ≤ (1.225:ℝ)) :
    marchalQuartic x < (1.26 - x) / (0.26:ℝ) := by
  obtain ⟨hsq2lb, hsq2ub⟩ := w2bsqrt2
  -- P(x) = (1.3254−x)(17x−9x²−3) 的盒下界族
  have hp1 : (0.1004:ℝ) ≤ 1.3254 - x := by linarith
  have hp1n : (0:ℝ) ≤ 1.3254 - x := by linarith
  have hx2 : x ^ 2 ≤ 1.225 * x := by nlinarith [hlo, hhi]
  have hp2 : (4.17:ℝ) ≤ 17 * x - 9 * x ^ 2 - 3 := by linarith [hx2, hlo]
  have hp2n : (0:ℝ) ≤ 17 * x - 9 * x ^ 2 - 3 := by linarith [hp2]
  -- K(x) = 1.627(1.26−x) − 0.26·P(x) ≤ 0
  have hPlo : (0.1004 * 4.17:ℝ) ≤ (1.3254 - x) * (17 * x - 9 * x ^ 2 - 3) :=
    mul_le_mul hp1 hp2 (by norm_num) hp1n
  have h126x : (1.627:ℝ) * (1.26 - x) ≤ 1.627 * 0.06 :=
    mul_le_mul_of_nonneg_left (by linarith : (1.26:ℝ) - x ≤ 0.06) (by norm_num)
  have hP26 : (0.26:ℝ) * (0.1004 * 4.17) ≤ 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) :=
    mul_le_mul_of_nonneg_left hPlo (by norm_num)
  have hKle : (0:ℝ) ≥ 1.627 * (1.26 - x)
      - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) := by linarith
  -- 目标展开 + 分母常数合并
  unfold marchalQuartic hplus
  rw [show ((Real.sqrt 2 - x) * (x - 1.3254)) * (9 * x ^ 2 - 17 * x + 3)
        = (Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) by ring,
      show ((Real.sqrt 2 - 1) * 5 * ((1.3254:ℝ) - 1)) = (Real.sqrt 2 - 1) * 1.627
        by rw [mul_assoc]; norm_num]
  -- Q 在角点 x = 1.225 − d 的 d-展开证书（系数精确，Python Fraction 复核）
  have hQexp : (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
      = 0.0022481772255 + 0.32376762589 * (1.225 - x)
        - 1.4589402152 * (1.225 - x)^2 - 0.635102 * (1.225 - x)^3
        + 2.34 * (1.225 - x)^4 := by ring
  have hd0 : (0:ℝ) ≤ 1.225 - x := by linarith
  have hd1 : 1.225 - x ≤ 0.025 := by linarith
  have hdsq : (1.225 - x)^2 ≤ 0.000625 := by nlinarith [hd0, hd1]
  have hdcu : (1.225 - x)^3 ≤ 0.000015625 := by
    have hstep : (1.225 - x)^2 * (1.225 - x) ≤ 0.000625 * (1.225 - x) := by
      nlinarith [hdsq, hd0]
    rw [pow_succ]
    linarith [hstep, hd1]
  have t1 : (0:ℝ) ≤ 0.32376762589 * (1.225 - x) := mul_nonneg (by norm_num) hd0
  have t2 : (0:ℝ) ≤ 2.34 * (1.225 - x)^4 := by
    have dd : (0:ℝ) ≤ (1.225 - x)^2 := by nlinarith [hd0]
    exact mul_nonneg (by norm_num) (by nlinarith [dd])
  have t3 : (0:ℝ) ≤ -1.4589402152 * (1.225 - x)^2 + 0.0009118376345 := by
    linarith [hdsq]
  have t4 : (0:ℝ) ≤ -0.635102 * (1.225 - x)^3 + 0.00000992346875 := by
    linarith [hdcu]
  have hQ0 : (0:ℝ) < (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by
    linarith
  -- u-线性化合拢：H(√2) ≥ H(1.4143) = Q > 0
  have hsplit : (1.26 - x) * ((Real.sqrt 2 - 1) * 1.627)
        - 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
      = (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
        + (Real.sqrt 2 - 1.4143) * (1.627 * (1.26 - x)
            - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by ring
  have hprod : (0:ℝ) ≤ (Real.sqrt 2 - 1.4143) * (1.627 * (1.26 - x)
      - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by
    have ha : (0:ℝ) ≥ Real.sqrt 2 - 1.4143 := by linarith
    nlinarith [ha, hKle]
  have hmain : (0:ℝ) < (1.26 - x) * ((Real.sqrt 2 - 1) * 1.627)
      - 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by
    linarith
  -- 去分母换形收尾
  have hDpos : (0:ℝ) < (Real.sqrt 2 - 1) * 1.627 :=
    mul_pos (by linarith) (by norm_num)
  rw [div_lt_iff₀ hDpos, div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0:ℝ) < 0.26)]
  have hcomm : (Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) * 0.26
      = 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by ring
  linarith [hcomm, hmain]

/-- w2b 服务件：`hminus > 49/40`（spec 方程 + 区间定号反证）。 -/
private theorem w2bHminusGt : (49:ℝ)/40 < hminus := by
  obtain ⟨h12, h13, hspec⟩ := mi_hminus_prop
  by_contra hcon
  push_neg at hcon
  have h40 : ((49:ℝ)/40 : ℝ) = 1.225 := by norm_num
  have hbran : lmfun hminus = (1.26 - hminus) / (0.26:ℝ) := by
    have h0e : h0 = (1.26:ℝ) := rfl
    unfold lmfun
    rw [h0e, if_pos (show hminus ≤ 1.26 by linarith),
        show ((1.26:ℝ) - 1) = (0.26:ℝ) by norm_num]
  rw [hbran] at hspec
  have hgap := w2bMqLtLfun hminus h12 (by linarith [hcon, h40])
  linarith

/-- w2b 服务件：`3/2 < hminus²`（(49/40)² = 2401/1600 = 3/2 + 1/1600）。
日后可提升为公共引理。 -/
private theorem w2bHminusSq : (3:ℝ)/2 < hminus ^ 2 := by
  have h1 : (49:ℝ)/40 * hminus < hminus * hminus :=
    mul_lt_mul_of_pos_right w2bHminusGt (by linarith [mi_hminus_prop.1])
  have h2 : ((49:ℝ)/40) * ((49:ℝ)/40) < (49:ℝ)/40 * hminus :=
    mul_lt_mul_of_pos_left w2bHminusGt (by norm_num)
  rw [pow_two]
  linarith [h1, h2]

/-- w2b 服务件：交叉相乘去分母（0 < 分母，差非负）。 -/
private theorem w2bdivCross {A B U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (h : 0 ≤ B * U - A * V) : A / U ≤ B / V := by
  refine (div_le_iff₀ hU).mpr ?_
  have h2 : B / V * U = B * U / V := div_mul_eq_mul_div B V U
  rw [h2]
  exact le_div_iff₀ hV |>.mpr (by linarith)

/-- w2b 服务件：upsX 槽位交换对称。 -/
private theorem w2bhsymP (p q r : ℝ) : upsX p q r = upsX q p r := by
  unfold upsX; ring

/-- w2b 服务件：`fun x => x*b*c/ups(x,b,c)` 第一槽保序（差 = 因子·步长·(a1a2−(b−c)²)）。 -/
private theorem w2betaStep1 (b c a1 a2 : ℝ) (hbc : 0 ≤ b * c) (hu1 : 0 < upsX a1 b c)
    (hu2 : 0 < upsX a2 b c) (h1 : a1 ≤ a2) (h2 : (b - c) ^ 2 ≤ a1 * a2) :
    a1 * b * c / upsX a1 b c ≤ a2 * b * c / upsX a2 b c := by
  have hkey : a2 * upsX a1 b c - a1 * upsX a2 b c
      = (a2 - a1) * (a1 * a2 - (b - c) ^ 2) := by
    unfold upsX; ring
  have hnonneg : 0 ≤ (a2 - a1) * (a1 * a2 - (b - c) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hprod : 0 ≤ b * c * ((a2 - a1) * (a1 * a2 - (b - c) ^ 2)) :=
    mul_nonneg hbc hnonneg
  have e1 : a2 * b * c * upsX a1 b c - a1 * b * c * upsX a2 b c
      = b * c * (a2 * upsX a1 b c - a1 * upsX a2 b c) := by ring
  exact w2bdivCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/-- w2b 服务件：`fun z => a*b*z/ups(a,b,z)` 第三槽保序（同型差分恒等式）。 -/
private theorem w2betaStep3 (a b c1 c2 : ℝ) (hab : 0 ≤ a * b) (hu1 : 0 < upsX a b c1)
    (hu2 : 0 < upsX a b c2) (h1 : c1 ≤ c2) (h2 : (a - b) ^ 2 ≤ c1 * c2) :
    a * b * c1 / upsX a b c1 ≤ a * b * c2 / upsX a b c2 := by
  have hkey : c2 * upsX a b c1 - c1 * upsX a b c2
      = (c2 - c1) * (c1 * c2 - (a - b) ^ 2) := by
    unfold upsX; ring
  have hnonneg : 0 ≤ (c2 - c1) * (c1 * c2 - (a - b) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hprod : 0 ≤ a * b * ((c2 - c1) * (c1 * c2 - (a - b) ^ 2)) :=
    mul_nonneg hab hnonneg
  have e1 : a * b * c2 * upsX a b c1 - a * b * c1 * upsX a b c2
      = a * b * (c2 * upsX a b c1 - c1 * upsX a b c2) := by ring
  exact w2bdivCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/-- w2b 服务件：upsX 在 [6,8]²×[4,8] 槽位域恒正（下界 72 − 16 = 56 > 0）。 -/
private theorem w2bupsPos : ∀ x y z : ℝ, (6:ℝ) ≤ x → x ≤ 8 →
    (6:ℝ) ≤ y → y ≤ 8 → (4:ℝ) ≤ z → z ≤ 8 → 0 < upsX x y z := by
  intro x y z hx hxu hy hyu hz hzu
  have hform : upsX x y z = x * (2 * (y + z) - x) - (y - z) ^ 2 := by
    unfold upsX; ring
  have hyz : (y - z) ^ 2 ≤ 16 := by
    have t1 : y - z ≤ 4 := by linarith
    have t2 : z - y ≤ 4 := by linarith
    nlinarith [t1, t1, t2, t2]
  have hmin : (12:ℝ) ≤ 2 * (y + z) - x := by linarith
  have hxn : (0:ℝ) ≤ x := by linarith
  have hm : (6:ℝ) * 12 ≤ x * (2 * (y + z) - x) :=
    mul_le_mul hx hmin (by linarith) hxn
  have h72 : (72:ℝ) ≤ (6:ℝ) * 12 := by norm_num
  linarith [hform, hyz, hm, h72]

set_option maxHeartbeats 1000000 in
/-- 1a 6/7：HOL ineq entry `CIHTIUM`（ineq.hl:1462；PA21 `bank_CIHTIUM`，
盒 [1,1]³×[2hmin,√8]³，结论 `eta_y y4 y5 y6 ^ 2 > 2`）。资产状态：
**W2b 纯 Lean 闭合**（nli-w2b-hminus 2026-10-28）：`hminus` 是 ε-定义
（PA2 :473-475），spec 三合一由 PA21 `mi_hminus_prop`（:1892）暴露；本件先由
spec 方程 `marchalQuartic hminus = lmfun hminus` 反证定号 `49/40 < hminus`
（[1.2,1.225] 上 marchalQuartic−lfun 恒负：√2 ∈ [1.4142,1.4143] 线性化 +
角点 1.225 处 d-展开证书，全 ring/linarith/nlinarith 级），得 `3/2 < hminus²`
（2401/1600 = 3/2 + 1/1600），再平移 CJFZZDW 逐槽保序模式：eta_y² = a·b·c/ups
在 [4hminus²,√8]³ 三步保序至角点 (2hminus,2hminus,2hminus)，角点值
4hminus²/3 > 2 字面量算术。探针 `$S/nli-w2b-hminus/probe_cihtium.log`：RC=0，
`#print axioms Kepler.Assembly.nliCell3CIHTIUM` = 标准三
（propext/choice/Quot.sound，零 sorryAx/native_decide）。
陈述逐字未动（只加证明 + 9 枚 private w2b 前缀服务引理，见下方 w2b 块）。 -/
theorem nliCell3CIHTIUM : bank_CIHTIUM := by
  intro y1 y2 y3 y4 y5 y6 _ _ _ _ _ _ h4l h4h h5l h5h h6l h6h
  obtain ⟨h12, h13, _⟩ := mi_hminus_prop
  have hmn : (0:ℝ) ≤ hminus := by linarith
  have hH : (3:ℝ)/2 < hminus ^ 2 := w2bHminusSq
  have hA6 : (6:ℝ) < 4 * hminus ^ 2 := by linarith
  have hA8 : 4 * hminus ^ 2 ≤ 8 := by
    have hsq : hminus ^ 2 < (1.3:ℝ) ^ 2 := by nlinarith [h13, hmn]
    linarith
  -- x-空间盒事实：a=y4², b=y5², c=y6² ∈ [4hminus², 8]
  have b4 : 4 * hminus ^ 2 ≤ y4 * y4 := by
    have s : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
    have m : (2 * hminus) * (2 * hminus) ≤ y4 * y4 :=
      mul_le_mul h4l h4l (by linarith) (by linarith)
    rw [s] at m; exact m
  have b4u : y4 * y4 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y4 * y4 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h4h h4h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b5 : 4 * hminus ^ 2 ≤ y5 * y5 := by
    have s : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
    have m : (2 * hminus) * (2 * hminus) ≤ y5 * y5 :=
      mul_le_mul h5l h5l (by linarith) (by linarith)
    rw [s] at m; exact m
  have b5u : y5 * y5 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y5 * y5 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h5h h5h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b6 : 4 * hminus ^ 2 ≤ y6 * y6 := by
    have s : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
    have m : (2 * hminus) * (2 * hminus) ≤ y6 * y6 :=
      mul_le_mul h6l h6l (by linarith) (by linarith)
    rw [s] at m; exact m
  have b6u : y6 * y6 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y6 * y6 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h6h h6h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have h4n : (0:ℝ) ≤ y4 * y4 := by linarith
  have h5n : (0:ℝ) ≤ y5 * y5 := by linarith
  have h6n : (0:ℝ) ≤ y6 * y6 := by linarith
  -- 6-下界（喂 w2bupsPos）
  have g4 : (6:ℝ) ≤ y4 * y4 := hA6.le.trans b4
  have g5 : (6:ℝ) ≤ y5 * y5 := hA6.le.trans b5
  have g6 : (6:ℝ) ≤ y6 * y6 := hA6.le.trans b6
  -- ups 正性（四处实例）
  have huabc : 0 < upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2bupsPos _ _ _ g4 b4u g5 b5u (show (4:ℝ) ≤ y6*y6 by linarith) b6u
  have huabA : 0 < upsX (y4*y4) (y5*y5) (4*hminus^2) :=
    w2bupsPos _ _ _ g4 b4u g5 b5u (show (4:ℝ) ≤ 4*hminus^2 by linarith) hA8
  have huAbA : 0 < upsX (4*hminus^2) (y5*y5) (4*hminus^2) :=
    w2bupsPos _ _ _ hA6.le hA8 g5 b5u (show (4:ℝ) ≤ 4*hminus^2 by linarith) hA8
  have huAAA : 0 < upsX (4*hminus^2) (4*hminus^2) (4*hminus^2) :=
    w2bupsPos _ _ _ hA6.le hA8 hA6.le hA8 (show (4:ℝ) ≤ 4*hminus^2 by linarith) hA8
  have hprod : 0 ≤ (y4*y4) * (y5*y5) := mul_nonneg h4n h5n
  -- 槽位差平方界
  have hab2 : ((y4*y4) - (y5*y5))^2 ≤ 4*hminus^2 * (y6*y6) := by
    have u1 : (y4*y4) - (y5*y5) ≤ 2 := by linarith
    have u2 : (y5*y5) - (y4*y4) ≤ 2 := by linarith
    have s4 : ((y4*y4) - (y5*y5))^2 ≤ 4 := by nlinarith [u1, u1, u2, u2]
    have hAA : (4:ℝ) ≤ 4*hminus^2 * (y6*y6) := by
      have hml : (4*hminus^2) * (4*hminus^2) ≤ 4*hminus^2 * (y6*y6) :=
        mul_le_mul_of_nonneg_left b6 (by linarith)
      have h36 : (36:ℝ) ≤ (4*hminus^2) * (4*hminus^2) := by nlinarith [hA6.le]
      linarith
    linarith
  have hsb2 : ((y5*y5) - 4*hminus^2)^2 ≤ 4*hminus^2 * (y4*y4) := by
    have u1 : (y5*y5) - 4*hminus^2 ≤ 2 := by linarith
    have u2 : 4*hminus^2 - (y5*y5) ≤ 2 := by linarith
    have s4 : ((y5*y5) - 4*hminus^2)^2 ≤ 4 := by nlinarith [u1, u1, u2, u2]
    have hAA : (4:ℝ) ≤ 4*hminus^2 * (y4*y4) := by
      have hml : (4*hminus^2) * (4*hminus^2) ≤ 4*hminus^2 * (y4*y4) :=
        mul_le_mul_of_nonneg_left b4 (by linarith)
      have h36 : (36:ℝ) ≤ (4*hminus^2) * (4*hminus^2) := by nlinarith [hA6.le]
      linarith
    linarith
  have hss0 : (4*hminus^2 - 4*hminus^2)^2 ≤ 4*hminus^2 * (y5*y5) := by
    have hz : (4*hminus^2 - 4*hminus^2)^2 = 0 := by ring
    have hp : (0:ℝ) ≤ 4*hminus^2 * (y5*y5) :=
      mul_nonneg (by linarith) h5n
    rw [hz]; linarith
  -- 单调链：E(a,b,c) ≥ E(a,b,A) ≥ E(A,b,A) ≥ E(A,A,A) = 4hminus²/3 > 2
  have s3 : (y4*y4) * (y5*y5) * (4*hminus^2) / upsX (y4*y4) (y5*y5) (4*hminus^2)
      ≤ (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2betaStep3 _ _ _ _ hprod huabA huabc b6 hab2
  have s2 : (4*hminus^2) * (y5*y5) * (4*hminus^2) / upsX (4*hminus^2) (y5*y5) (4*hminus^2)
      ≤ (y4*y4) * (y5*y5) * (4*hminus^2) / upsX (y4*y4) (y5*y5) (4*hminus^2) :=
    w2betaStep1 _ _ _ _ (mul_nonneg h5n (by linarith)) huAbA huabA b4 hsb2
  have huBAA : 0 < upsX (y5*y5) (4*hminus^2) (4*hminus^2) :=
    w2bupsPos _ _ _ g5 b5u hA6.le hA8 (show (4:ℝ) ≤ 4*hminus^2 by linarith) hA8
  have s1pre : (4*hminus^2) * (4*hminus^2) * (4*hminus^2)
        / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2)
      ≤ (y5*y5) * (4*hminus^2) * (4*hminus^2) / upsX (y5*y5) (4*hminus^2) (4*hminus^2) :=
    w2betaStep1 _ _ _ _ (mul_nonneg (by linarith) (by linarith)) huAAA huBAA b5 hss0
  have s1 : (4*hminus^2) * (4*hminus^2) * (4*hminus^2)
        / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2)
      ≤ (4*hminus^2) * (y5*y5) * (4*hminus^2) / upsX (4*hminus^2) (y5*y5) (4*hminus^2) := by
    have c1 : (y5*y5) * (4*hminus^2) * (4*hminus^2)
        / upsX (y5*y5) (4*hminus^2) (4*hminus^2)
        = (4*hminus^2) * (y5*y5) * (4*hminus^2)
          / upsX (4*hminus^2) (y5*y5) (4*hminus^2) := by
      rw [w2bhsymP (y5*y5) (4*hminus^2) (4*hminus^2)]; ring
    linarith [s1pre, c1]
  have hcorner : (2:ℝ) < (4*hminus^2)*(4*hminus^2)*(4*hminus^2)
      / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2) := by
    have hups : upsX (4*hminus^2) (4*hminus^2) (4*hminus^2)
        = 3*((4*hminus^2)*(4*hminus^2)) := by unfold upsX; ring
    have hAne : (0:ℝ) < (4*hminus^2)*(4*hminus^2) := by nlinarith [hA6.le]
    have hDne : (0:ℝ) < 3*((4*hminus^2)*(4*hminus^2)) :=
      mul_pos (by norm_num) hAne
    have hkey : (6:ℝ)*((4*hminus^2)*(4*hminus^2))
        < (4*hminus^2)*(4*hminus^2)*(4*hminus^2) := by
      nlinarith [hA6, hAne.le]
    rw [hups, lt_div_iff₀ hDne]
    linarith [hkey]
  have heq : eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := by
    have huns : eta_y y4 y5 y6
        = Real.sqrt ((y4*y4) * (y5*y5) * (y6*y6)
          / upsX (y4*y4) (y5*y5) (y6*y6)) := rfl
    have hpos : 0 ≤ (y4*y4) * (y5*y5) * (y6*y6)
        / upsX (y4*y4) (y5*y5) (y6*y6) :=
      div_nonneg (mul_nonneg (mul_nonneg h4n h5n) h6n) huabc.le
    rw [huns, Real.sq_sqrt hpos]
  calc eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := heq
    _ ≥ (y4*y4) * (y5*y5) * (4*hminus^2) / upsX (y4*y4) (y5*y5) (4*hminus^2) := s3
    _ ≥ (4*hminus^2) * (y5*y5) * (4*hminus^2) / upsX (4*hminus^2) (y5*y5) (4*hminus^2) := s2
    _ ≥ (4*hminus^2) * (4*hminus^2) * (4*hminus^2)
          / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2) := s1
    _ > 2 := hcorner


/-- w2 服务件：交叉相乘去分母（0 < 分母，差非负）。 -/
private theorem w2divCross {A B U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (h : 0 ≤ B * U - A * V) : A / U ≤ B / V := by
  refine (div_le_iff₀ hU).mpr ?_
  have h2 : B / V * U = B * U / V := div_mul_eq_mul_div B V U
  rw [h2]
  exact le_div_iff₀ hV |>.mpr (by linarith)

/-- w2 服务件：`fun x => x*b*c/ups(x,b,c)` 第一槽保序（差 = 因子·步长·(a1a2−(b−c)²)）。 -/
private theorem w2etaStep1 (b c a1 a2 : ℝ) (hbc : 0 ≤ b * c) (hu1 : 0 < upsX a1 b c)
    (hu2 : 0 < upsX a2 b c) (h1 : a1 ≤ a2) (h2 : (b - c) ^ 2 ≤ a1 * a2) :
    a1 * b * c / upsX a1 b c ≤ a2 * b * c / upsX a2 b c := by
  have hkey : a2 * upsX a1 b c - a1 * upsX a2 b c
      = (a2 - a1) * (a1 * a2 - (b - c) ^ 2) := by
    unfold upsX; ring
  have hnonneg : 0 ≤ (a2 - a1) * (a1 * a2 - (b - c) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hprod : 0 ≤ b * c * ((a2 - a1) * (a1 * a2 - (b - c) ^ 2)) :=
    mul_nonneg hbc hnonneg
  have e1 : a2 * b * c * upsX a1 b c - a1 * b * c * upsX a2 b c
      = b * c * (a2 * upsX a1 b c - a1 * upsX a2 b c) := by ring
  exact w2divCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/-- w2 服务件：`fun z => a*b*z/ups(a,b,z)` 第三槽保序（同型差分恒等式）。 -/
private theorem w2etaStep3 (a b c1 c2 : ℝ) (hab : 0 ≤ a * b) (hu1 : 0 < upsX a b c1)
    (hu2 : 0 < upsX a b c2) (h1 : c1 ≤ c2) (h2 : (a - b) ^ 2 ≤ c1 * c2) :
    a * b * c1 / upsX a b c1 ≤ a * b * c2 / upsX a b c2 := by
  have hkey : c2 * upsX a b c1 - c1 * upsX a b c2
      = (c2 - c1) * (c1 * c2 - (a - b) ^ 2) := by
    unfold upsX; ring
  have hnonneg : 0 ≤ (c2 - c1) * (c1 * c2 - (a - b) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hprod : 0 ≤ a * b * ((c2 - c1) * (c1 * c2 - (a - b) ^ 2)) :=
    mul_nonneg hab hnonneg
  have e1 : a * b * c2 * upsX a b c1 - a * b * c1 * upsX a b c2
      = a * b * (c2 * upsX a b c1 - c1 * upsX a b c2) := by ring
  exact w2divCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/-- w2 服务件：upsX 在本盒槽位域上恒正（下界 98 − 16 = 82 > 0，纯区间算术）。 -/
private theorem w2upsPos : ∀ x y z : ℝ, (7.02674064:ℝ) ≤ x → x ≤ 8 →
    (7.02674064:ℝ) ≤ y → y ≤ 8 → (4:ℝ) ≤ z → z ≤ 8 → 0 < upsX x y z := by
  intro x y z hx hxu hy hyu hz hzu
  have hform : upsX x y z = x * (2 * (y + z) - x) - (y - z) ^ 2 := by
    unfold upsX; ring
  have hyz : (y - z) ^ 2 ≤ 16 := by
    have t1 : y - z ≤ 4 := by linarith
    have t2 : z - y ≤ 4 := by linarith
    nlinarith [t1, t1, t2, t2]
  have hmin : (14.05:ℝ) ≤ 2 * (y + z) - x := by linarith
  have hxn : (0:ℝ) ≤ x := by linarith
  have hm : (7.02674064:ℝ) * 14.05 ≤ x * (2 * (y + z) - x) :=
    mul_le_mul (show (7.02674064:ℝ) ≤ x by exact hx) hmin (by norm_num) hxn
  have h98 : (98:ℝ) ≤ (7.02674064:ℝ) * 14.05 := by norm_num
  linarith [hform, hyz, hm, h98]

/-- w2 服务件：upsX 槽位交换对称。 -/
private theorem w2hsymP (p q r : ℝ) : upsX p q r = upsX q p r := by
  unfold upsX; ring

set_option maxHeartbeats 1000000 in
/-- 1a 7/7：HOL ineq entry `CJFZZDW`（ineq.hl:1479；PA21 `bank_CJFZZDW`，
盒 [1,1]³×[2hplus,√8]²×[2,√8]，结论同 CIHTIUM）。资产状态：
**W2 纯 Lean 闭合**（nli-w2-screen 2026-10-28）：eta_y² = a·b·c/ups(a,b,c)
在盒上是逐槽位保序有理函数（差分恒等式 = 因子·步长·(两数积−其余二数平方差)，
全 ring/linarith/nlinarith 级），角点值 eta_y(2hplus,2hplus,2)² = 2.0481… > 2
纯字面量算术。探针 `/tmp/nliw2/logs/probe_cjfzzdw.log`：RC=0，
`#print axioms Kepler.Assembly.nliCell3CJFZZDW` = 标准三
（propext/Classical.choice/Quot.sound，零 sorryAx/native_decide）。
陈述逐字未动（只加证明 + 5 枚 private w2 前缀服务引理）。 -/
theorem nliCell3CJFZZDW : bank_CJFZZDW := by
  intro y1 y2 y3 y4 y5 y6 _ _ _ _ _ _ h4l h4h h5l h5h h6l h6h
  have hhp : hplus = 1.3254 := rfl
  -- x-空间盒事实：a=y4²∈[7.02674064,8]，b=y5²∈[7.02674064,8]，c=y6²∈[4,8]
  have b4 : (7.02674064:ℝ) ≤ y4 * y4 := by
    have t : (2 * hplus:ℝ) ≤ y4 := by linarith [h4l, hhp]
    have s : (2 * hplus) * (2 * hplus) = (7.02674064:ℝ) := by rw [hhp]; norm_num
    have m : (2 * hplus) * (2 * hplus) ≤ y4 * y4 :=
      mul_le_mul t t (by linarith) (by linarith)
    rw [s] at m; exact m
  have b4u : y4 * y4 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y4 * y4 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h4h h4h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b5 : (7.02674064:ℝ) ≤ y5 * y5 := by
    have t : (2 * hplus:ℝ) ≤ y5 := by linarith [h5l, hhp]
    have s : (2 * hplus) * (2 * hplus) = (7.02674064:ℝ) := by rw [hhp]; norm_num
    have m : (2 * hplus) * (2 * hplus) ≤ y5 * y5 :=
      mul_le_mul t t (by linarith) (by linarith)
    rw [s] at m; exact m
  have b5u : y5 * y5 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y5 * y5 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h5h h5h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b6 : (4:ℝ) ≤ y6 * y6 := by
    have s : (2:ℝ) * 2 = 4 := by norm_num
    have m : (2:ℝ) * 2 ≤ y6 * y6 := mul_le_mul h6l h6l (by norm_num) (by linarith)
    rw [s] at m; exact m
  have b6u : y6 * y6 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y6 * y6 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h6h h6h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have h4n : (0:ℝ) ≤ y4 * y4 := by linarith
  have h5n : (0:ℝ) ≤ y5 * y5 := by linarith
  have h6n : (0:ℝ) ≤ y6 * y6 := by linarith
  -- ups 正性（五处实例）
  have huabc : 0 < upsX (y4*y4) (y5*y5) (y6*y6) := w2upsPos _ _ _ b4 b4u b5 b5u b6 b6u
  have huab4 : 0 < upsX (y4*y4) (y5*y5) 4 :=
    w2upsPos _ _ _ b4 b4u b5 b5u (by norm_num) (by norm_num)
  have hull4 : 0 < upsX 7.02674064 (y5*y5) 4 :=
    w2upsPos _ _ _ (by norm_num) (by norm_num) b5 b5u (by norm_num) (by norm_num)
  have hulll4 : 0 < upsX 7.02674064 7.02674064 4 :=
    w2upsPos _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hubl4 : 0 < upsX (y5*y5) 7.02674064 4 := by
    rw [w2hsymP (y5*y5) 7.02674064 4]; exact hull4
  -- 符号事实
  have hprod : 0 ≤ (y4*y4) * (y5*y5) := mul_nonneg h4n h5n
  have hprodL : 0 ≤ (7.02674064:ℝ) * 4 := by norm_num
  -- 平方事实
  have hsqb4 : ((y5*y5) - 4)^2 ≤ (7.02674064:ℝ) * (y4*y4) := by
    have t1 : (y5*y5) - 4 ≤ 4 := by linarith
    have s16 : ((y5*y5) - 4)^2 ≤ 16 := by nlinarith [t1, t1]
    have hm : (7.02674064:ℝ) * (7.02674064:ℝ) ≤ (7.02674064:ℝ) * (y4*y4) :=
      mul_le_mul (le_refl _) b4 (by norm_num) (by norm_num)
    have h16 : (16:ℝ) ≤ (7.02674064:ℝ) * (7.02674064:ℝ) := by norm_num
    linarith
  have hsql4 : ((7.02674064:ℝ) - 4)^2 ≤ (7.02674064:ℝ) * (y5*y5) := by
    have h9 : ((7.02674064:ℝ) - 4)^2 ≤ 10 := by norm_num
    have hm : (7.02674064:ℝ) * (7.02674064:ℝ) ≤ (7.02674064:ℝ) * (y5*y5) :=
      mul_le_mul (le_refl _) b5 (by norm_num) (by norm_num)
    have h10 : (10:ℝ) ≤ (7.02674064:ℝ) * (7.02674064:ℝ) := by norm_num
    linarith
  have hsab : ((y4*y4) - (y5*y5))^2 ≤ 4 * (y6*y6) := by
    have t1 : (y4*y4) - (y5*y5) ≤ 1 := by linarith
    have t2 : (y5*y5) - (y4*y4) ≤ 1 := by linarith
    have s1' : ((y4*y4) - (y5*y5))^2 ≤ 1 := by nlinarith [t1, t1, t2, t2]
    have h16 : (16:ℝ) ≤ 4 * (y6*y6) := by nlinarith [b6]
    linarith
  -- 单调链：E(a,b,c) ≥ E(a,b,4) ≥ E(A,b,4) ≥ E(A,A,4) = 2.048… > 2
  have s3 : (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4
      ≤ (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2etaStep3 _ _ _ _ hprod huab4 huabc b6 hsab
  have s1 : (7.02674064:ℝ) * (y5*y5) * 4 / upsX 7.02674064 (y5*y5) 4
      ≤ (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4 :=
    w2etaStep1 _ _ _ _ (mul_nonneg h5n (by norm_num)) hull4 huab4 b4 hsqb4
  have s2pre : (7.02674064:ℝ) * 7.02674064 * 4 / upsX 7.02674064 7.02674064 4
      ≤ (y5*y5) * 7.02674064 * 4 / upsX (y5*y5) 7.02674064 4 :=
    w2etaStep1 _ _ _ _ hprodL hulll4 hubl4 b5 hsql4
  have hcorner : (7.02674064:ℝ) * 7.02674064 * 4 / upsX 7.02674064 7.02674064 4 > 2 := by
    unfold upsX; norm_num
  have heq : eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := by
    have huns : eta_y y4 y5 y6
        = Real.sqrt ((y4*y4) * (y5*y5) * (y6*y6)
          / upsX (y4*y4) (y5*y5) (y6*y6)) := rfl
    have hpos : 0 ≤ (y4*y4) * (y5*y5) * (y6*y6)
        / upsX (y4*y4) (y5*y5) (y6*y6) :=
      div_nonneg (mul_nonneg (mul_nonneg h4n h5n) h6n) huabc.le
    rw [huns, Real.sq_sqrt hpos]
  calc eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := heq
    _ ≥ (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4 := s3
    _ ≥ (7.02674064:ℝ) * (y5*y5) * 4 / upsX 7.02674064 (y5*y5) 4 := s1
    _ ≥ (7.02674064:ℝ) * 7.02674064 * 4 / upsX 7.02674064 7.02674064 4 := by
        have c1 : (y5*y5) * 7.02674064 * 4 / upsX (y5*y5) 7.02674064 4
            = (7.02674064:ℝ) * (y5*y5) * 4 / upsX 7.02674064 (y5*y5) 4 := by
          rw [w2hsymP (y5*y5) 7.02674064 4]; ring
        linarith [s2pre, c1]
    _ > 2 := hcorner

/-- 中层骨架 1a 本体：cell3 七条的显式合取装配（照 PA21 `cell3_bank` def
逐位对齐；每枚组件 = 上方具名骨架件）。
-- NEEDS: 无独立债务——骨架债仅自上方 7 枚开放组件流入。 -/
theorem nliCell3Bank : cell3_bank :=
  ⟨nliCell3QZECFICwt0, nliCell3QZECFICwt0corner, nliCell3QZECFICwt0sqrt8,
    nliCell3QZECFICwt1, nliCell3QZECFICwt2A, nliCell3CIHTIUM, nliCell3CJFZZDW⟩

/-- 1b 1/10：HOL ineq entry `TSKAJXY-GXSABWC DIV`（ineq.hl:359；PA21
`bank_TSKAJXYGXSA`，x-空间盒 [2.8²,8]×[4,2.01²]²×[2.8²,8]×[4,2.01²]²，
solEuler/ldih 四项和折减 `1/12`，析取第二支 `deltaX < 0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskGXSA : bank_TSKAJXYGXSA := Kepler.NliBanks16.bank_TSKAJXYGXSA_proved

/-- 1b 2/10：HOL ineq entry `TSKAJXY-IYOUOBF sharp v2`（ineq.hl:242；PA21
`bank_TSKAJXYIYOUOBFsharpv2`，盒 [2hplus,√8]×[2,2.001]²×[2,2hmin]×
[2,2.001]²）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskIYOUOBFsharpv2 : bank_TSKAJXYIYOUOBFsharpv2 := sorry

/-- 1b 3/10：HOL ineq entry `TSKAJXY-IYOUOBF sym`（ineq.hl:223；PA21
`bank_TSKAJXYIYOUOBFsym`，盒 [2hplus,√8]×[2.001,2hmin]×[2,2hmin]⁴，析取
三排序支 `y2 < y3/y5/y6`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskIYOUOBFsym : bank_TSKAJXYIYOUOBFsym := sorry

/-- 1b 4/10：HOL ineq entry `TSKAJXY-RIBCYXU sharp`（ineq.hl:165；PA21
`bank_TSKAJXYRIBCYXUsharp`，盒 [2,2.001]⁶）。

**2026-11-05 真证（`gamma4-w4` 车道）**：证书路线对本件不可能（角点恰为 0），走
坐标单调性：`Kepler.Text.Gamma4Feed.g4d_bank_RIBCYXUsharp` 在 `[2,2.001]⁶` 上
给出 `∂gamma4fgcy/∂yᵢ ≥ 0.0207 > 0`（六槽），经 PA21
`bank_TSKAJXYRIBCYXUsharp_of_mono` 装配；`#print axioms` = 标准三。
支撑层 8 模块 2,228 行（`Gamma4EnvAtoms/Env/EnvNum/Mono0/Mono/Mono2/VolY/Feed`）。 -/
theorem nliTskRIBCYXUsharp : bank_TSKAJXYRIBCYXUsharp :=
  Kepler.Text.g4d_bank_RIBCYXUsharp

/-- 1b 5/10：HOL ineq entry `TSKAJXY-RIBCYXU sym`（ineq.hl:183；PA21
`bank_TSKAJXYRIBCYXUsym`，盒 [2.001,2hmin]×[2,2hmin]⁵，析取八排序支）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskRIBCYXUsym : bank_TSKAJXYRIBCYXUsym := sorry

/-- 1b 6/10：HOL ineq entry `TSKAJXY-TADIAMB`（ineq.hl:127；PA21
`bank_TSKAJXYTADIAMB`，盒 [2hplus,√8]²×[2,√8]⁴，结论
`2 < yOfX rad2X …`（外接半径平方））。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskTADIAMB : bank_TSKAJXYTADIAMB := Kepler.NliBanks2.nliTSKAJXYTADIAMB

/-- 1b 7/10：HOL ineq entry `TSKAJXY-WKGUESB sym`（ineq.hl:281；PA21
`bank_TSKAJXYWKGUESBsym`，盒 [2hplus,√8]×[2.01,2hmin]×[2,2hmin]×
[2hplus,√8]×[2,2hmin]²，析取四排序支）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskWKGUESBsym : bank_TSKAJXYWKGUESBsym := sorry

/-- 1b 8/10：HOL ineq entry `TSKAJXY-XLLIPLS`（ineq.hl:304；PA21
`bank_TSKAJXYXLLIPLS`，盒 [2hplus,√8]×[2,2.01]²×[2hplus,2.8]×[2,2.01]²）。
资产状态：closed——6,612 叶证书树 + PosTree 覆盖树全标准三
（tskasm-land-w1，2026-11-18；`Kepler.Text.packIneqTskXLLIPLS`）。 -/
theorem nliTskXLLIPLS : bank_TSKAJXYXLLIPLS := Kepler.Text.packIneqTskXLLIPLS

/-- 1b 9/10：HOL ineq entry `TSKAJXY-delta_x4`（ineq.hl:341；PA21
`bank_TSKAJXYdx4`，x-空间盒 [4,2.01²]²×[2.8²,8]×[4,2.01²]²×[2.8²,8]）。
本波真闭合：`deltaX4` 二次型逐单项盒区间算术——`mul_le_mul` 十枚单项界
（x1² ≤ 4.0401²、x2x3/x5x6 ≤ 4.0401·8、x3x6 ≥ 2.8²·2.8² 等）+ linarith，
最坏角组合下界 ≈58.58 > 0（常数余量）。 -/
theorem nliTskdx4 : bank_TSKAJXYdx4 := by
  intro x1 x2 x3 x4 x5 x6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have e : (2.01 : ℝ) ^ 2 = 4.0401 := by norm_num
  have h1h' : x1 ≤ 4.0401 := by linarith [h1h, e]
  have h2h' : x2 ≤ 4.0401 := by linarith [h2h, e]
  have h4h' : x4 ≤ 4.0401 := by linarith [h4h, e]
  have h5h' : x5 ≤ 4.0401 := by linarith [h5h, e]
  have n1 : (0 : ℝ) ≤ x1 := by linarith
  have n2 : (0 : ℝ) ≤ x2 := by linarith
  have n3 : (0 : ℝ) ≤ x3 := by linarith
  have n4 : (0 : ℝ) ≤ x4 := by linarith
  have n5 : (0 : ℝ) ≤ x5 := by linarith
  have n6 : (0 : ℝ) ≤ x6 := by linarith
  have p11 : x1 * x1 ≤ 4.0401 * 4.0401 := mul_le_mul h1h' h1h' n1 (by norm_num)
  have p12 : (4 : ℝ) * 4 ≤ x1 * x2 := mul_le_mul h1l h2l (by norm_num) n1
  have p13 : (4 : ℝ) * (2.8 : ℝ) ^ 2 ≤ x1 * x3 :=
    mul_le_mul h1l h3l (by norm_num) n1
  have p14 : x1 * x4 ≤ 4.0401 * 4.0401 :=
    mul_le_mul h1h' h4h' n4 (by norm_num)
  have p15 : (4 : ℝ) * 4 ≤ x1 * x5 := mul_le_mul h1l h5l (by norm_num) n1
  have p16 : (4 : ℝ) * (2.8 : ℝ) ^ 2 ≤ x1 * x6 :=
    mul_le_mul h1l h6l (by norm_num) n1
  have p23 : x2 * x3 ≤ 4.0401 * 8 := mul_le_mul h2h' h3h n3 (by norm_num)
  have p25 : (4 : ℝ) * 4 ≤ x2 * x5 := mul_le_mul h2l h5l (by norm_num) n2
  have p36 : (2.8 : ℝ) ^ 2 * (2.8 : ℝ) ^ 2 ≤ x3 * x6 :=
    mul_le_mul h3l h6l (by norm_num) n3
  have p56 : x5 * x6 ≤ 4.0401 * 8 := mul_le_mul h5h' h6h n6 (by norm_num)
  unfold deltaX4
  linarith [p11, p12, p13, p14, p15, p16, p23, p25, p36, p56]

/-- 1b 10/10：HOL ineq entry `TSKAJXY-eulerA`（ineq.hl:324；PA21
`bank_TSKAJXYeulerA`，x-空间盒 [2.8²,8]×[4,2.01²]²×[2.8²,8]×[4,2.01²]²）。
本波真闭合：√ 单调性（`Real.le_sqrt`：√x1 ≥ 2.8、√x2/√x3 ≥ 2）+ 常数
区间算术——`eulerAX` 四项逐项下界 11.2 + 0 + 7.7999 + 7.7999（首项
√x1√x2√x3 ≥ 2.8·2·2；第二项线性因子 x2+x3−x4 ≥ 0；三/四项线性因子
x1+x3−x5、x1+x2−x6 ≥ 7.84+4−4.0401），真余量 ≈26.8。 -/
theorem nliTskeulerA : bank_TSKAJXYeulerA := by
  intro x1 x2 x3 x4 x5 x6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have e : (2.01 : ℝ) ^ 2 = 4.0401 := by norm_num
  have h5h' : x5 ≤ 4.0401 := by linarith [h5h, e]
  have h6h' : x6 ≤ 4.0401 := by linarith [h6h, e]
  have r1 : (2.8 : ℝ) ≤ Real.sqrt x1 :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr h1l
  have r2 : (2 : ℝ) ≤ Real.sqrt x2 :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have r3 : (2 : ℝ) ≤ Real.sqrt x3 :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hsx1 : (0 : ℝ) ≤ Real.sqrt x1 := Real.sqrt_nonneg x1
  have hsx2 : (0 : ℝ) ≤ Real.sqrt x2 := Real.sqrt_nonneg x2
  have hsx3 : (0 : ℝ) ≤ Real.sqrt x3 := Real.sqrt_nonneg x3
  have t2 : (0 : ℝ) ≤ x2 + x3 - x4 := by linarith
  have t3 : (7.84 : ℝ) + 4 - 4.0401 ≤ x1 + x3 - x5 := by
    have e1 : (2.8 : ℝ) ^ 2 = 7.84 := by norm_num
    linarith [e1, h1l, h3l, h5h']
  have t4 : (7.84 : ℝ) + 4 - 4.0401 ≤ x1 + x2 - x6 := by
    have e1 : (2.8 : ℝ) ^ 2 = 7.84 := by norm_num
    linarith [e1, h1l, h2l, h6h']
  have p12 : (2.8 : ℝ) * 2 ≤ Real.sqrt x1 * Real.sqrt x2 :=
    mul_le_mul r1 r2 (by norm_num) hsx1
  have p123 : (2.8 : ℝ) * 2 * 2 ≤ Real.sqrt x1 * Real.sqrt x2 * Real.sqrt x3 :=
    mul_le_mul p12 r3 (by norm_num) (mul_nonneg hsx1 hsx2)
  have z2 : (0 : ℝ) ≤ Real.sqrt x1 * (x2 + x3 - x4) :=
    mul_nonneg hsx1 t2
  have q3 : (2 : ℝ) * ((7.84 : ℝ) + 4 - 4.0401) ≤ Real.sqrt x2 * (x1 + x3 - x5) :=
    mul_le_mul r2 t3 (by linarith [t3]) hsx2
  have q4 : (2 : ℝ) * ((7.84 : ℝ) + 4 - 4.0401) ≤ Real.sqrt x3 * (x1 + x2 - x6) :=
    mul_le_mul r3 t4 (by linarith [t4]) hsx3
  unfold eulerAX
  linarith [p12, p123, z2, q3, q4]

/-- 中层骨架 1b 本体：TSKAJXY 十条的显式合取装配（照 PA21 `tsk_bank` def
逐位对齐 = merge_ineq.hl:1370-1377 string 序）。
-- NEEDS: 无独立债务——骨架债仅自上方 8 枚开放组件流入。 -/
theorem nliTskBank : tsk_bank :=
  ⟨nliTskGXSA, nliTskIYOUOBFsharpv2, nliTskIYOUOBFsym, nliTskRIBCYXUsharp,
    nliTskRIBCYXUsym, nliTskTADIAMB, nliTskWKGUESBsym, nliTskXLLIPLS,
    nliTskdx4, nliTskeulerA⟩

/-- 中层骨架 1c：GRKIBMP 切片组（merge_ineq.hl:3795 add_hyp 序；
PackingAuto21.lean:389，`GRKIBMP A V2` + `GRKIBMP B V2`，ineq.hl:1520/1537）。
资产状态：**两半均已 PA21 解析手证闭合**（2026-10-12：A V2 =
`bank_GRKIBMPAV2_proof` h0cut 三分+三倍角 arccos 种子+mm1 双侧围闭；
B V2 = `bank_GRKIBMPBV2_proof` 因式分解+单调+mm1<4/3 种子——尖锐边界组
两枚 residue16 销账，81 条记账"1c 两条"清零）。
-- RESOLVED: nliGrkBank := ⟨A V2, B V2⟩ 一行装配（编排者机械收口）。 -/
theorem nliGrkBank : grk_bank :=
  ⟨bank_GRKIBMPAV2_proof, bank_GRKIBMPBV2_proof⟩

/-! **中层骨架 1d（2026-10-13 nli 接线波前置展开）：81 条清单的其余 62 条
rest 叶**。PA21 已把 rest 叶拆为 62 条显式盒式 `bank_*` 合取
（PackingAuto21.lean:935 `pack_nonlinear_rest`，顺序 = IdLists 注册序；
PackingAuto21.lean:395 原 `PLACEHOLDER(G4)` 桩已废）并备齐 62 枚具名投影
`proj_bank_*`（PackingAuto21.lean:2488 起；消费样板 = PA25
`IXPOTPA_MERGED` 的 `proj_bank_IXPOTPA hnl y1 …` 逐应用法）。本节按"拆
单条"口径同步展开：62 枚具名骨架件 `nliRest*`（↔ PA21 62 枚 `proj_bank_*`
一一对应，rest 位次 k/62 记于各 docstring）+ 末端显式合取装配
`nliPackNonlinearRest`（签名至 `:=` 与冻结版逐字一致）。
应用签名审计（照 PA25 逐应用法逐条过）：60/62 为标准 6 变量盒（应用 =
`proj_bank_* hnl y1 … y6` + 12 盒前件）；例外 rest 2 `6096597438 a` 与
rest 60 `ZTGIJCF0` 为 1 变量盒（应用 = `proj_bank_* hnl h hh hhh` 形，
bank 定义体 delta 展开后照常逐应用，不构成接线障碍）。
本波真闭合 3/62（`#print axioms` = 标准三公理）：rest 2 `6096597438 a`
（常数算术）、rest 4 `1965189142 34`（`lfunY1 ≤ 1` 上界 + 线艺；
Interval/Cases.C1965189142x34 的 G4 证书在库冗余，其粘合引理归量产波，
与本体闭合互不依赖）、rest 60 `ZTGIJCF0`（spine 常数 + `Real.pi_lt_d4`
夹逼，真余量 ≈3.9e-5）。其余 59 条 deferred-compute（92 prep 家族重做
口径覆盖其中多数）；rest 9 `QITNPEA 3725403817` 内核闭合证书（964,984 叶，
2026-09-18，公理标准三）不在本仓，粘合引理归 nli 28+127 接线主波。 -/

/-- rest 1/62：HOL ineq entry `6096597438 b`（ineq.hl:1661，盒
[3,64]×[1,1]⁵；PA21 `bank_6096597438b` / `proj_bank_6096597438b`）。
已闭合：`Kepler.Interval.Cases.C6096597438b_pos`（78 叶，CertGD 证书）
经 `evalReal` 恒等式粘合；sin 节点用数学恒等的 hybrid 编码
`ite (t<3/4) (sin t) (cos |π/2−t|)`（Trans.lean `sinGen` 在 (1,2.25)
无覆盖），closed `atan 1` 走 `atan1K` 的 pi4D。证书的 disj 列表是
「主目标 ∨ 恒假目标」，证明体投影主目标（假目标由 `norm_num` 排除）。 -/
private theorem nliRest6096597438b_hybrid_sin (t : ℝ) :
    (if t - 3 / 4 < 0 then Real.sin t else Real.cos |Real.pi / 2 - t|) =
      Real.sin t := by
  by_cases h : t - 3 / 4 < 0
  · simp [h]
  · simp only [h, if_false, Real.cos_abs, Real.cos_pi_div_two_sub]

/-- `arcsin u = 2 * arctan (u / (1 + sqrt (1 - u^2)))` on `(-1, 1)`
(the emitter's half-angle form). -/
private theorem nliRest6096597438b_two_atan (u : ℝ) (hu1 : -1 < u) (hu2 : u < 1) :
    2 * Real.arctan (u / (1 + Real.sqrt (1 - u * u))) = Real.arcsin u := by
  have hu2sq : u * u < 1 := by nlinarith
  have h1mu : 0 < 1 - u * u := by linarith
  have hs : 0 < Real.sqrt (1 - u * u) := Real.sqrt_pos.mpr h1mu
  have hs2 : (Real.sqrt (1 - u * u)) ^ 2 = 1 - u * u :=
    Real.sq_sqrt (le_of_lt h1mu)
  set s := Real.sqrt (1 - u * u)
  have h1s : 0 < 1 + s := by linarith
  have hw1 : -1 < u / (1 + s) := by
    rw [lt_div_iff₀ h1s]; nlinarith
  have hw2 : u / (1 + s) < 1 := by
    rw [div_lt_iff₀ h1s]; nlinarith
  rw [Real.two_mul_arctan hw1 hw2]
  have hden : 1 - (u / (1 + s)) ^ 2 = 2 * s / (1 + s) := by
    field_simp [h1s.ne']; nlinarith [hs2]
  have hw : 2 * (u / (1 + s)) / (1 - (u / (1 + s)) ^ 2) = u / s := by
    rw [hden]; field_simp [h1s.ne', hs.ne']
  rw [hw]
  simpa [s, sq] using (Real.arcsin_eq_arctan ⟨hu1, hu2⟩).symm

private theorem nliRest6096597438b_cos797_pos :
    0 < Real.cos ((797 : ℝ) / 1000) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_gt_three]

private theorem nliRest6096597438b_cos797_lt_one :
    Real.cos ((797 : ℝ) / 1000) < 1 := by
  have h := Real.cos_lt_one_div_sqrt_sq_add_one
    (x := (797 : ℝ) / 1000)
    (by nlinarith [Real.pi_gt_three]) (by nlinarith [Real.pi_gt_three])
    (by norm_num)
  have hpos : 0 < ((797 : ℝ) / 1000) ^ 2 + 1 := by positivity
  have hlt : 1 / Real.sqrt (((797 : ℝ) / 1000) ^ 2 + 1) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr hpos), Real.lt_sqrt (by norm_num)]
    nlinarith [sq_nonneg ((797 : ℝ) / 1000)]
  exact lt_trans h hlt

theorem nliRest6096597438b : bank_6096597438b := by
  intro x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have hx2 : x2 = 1 := by linarith
  have hx3 : x3 = 1 := by linarith
  have hx4 : x4 = 1 := by linarith
  have hx5 : x5 = 1 := by linarith
  have hx6 : x6 = 1 := by linarith
  subst hx2; subst hx3; subst hx4; subst hx5; subst hx6
  let ρ : Fin 6 → ℝ := ![x1, 1, 1, 1, 1, 1]
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C6096597438bBox ρ := by
    intro i
    fin_cases i
    · simp [Kepler.Interval.Cases.C6096597438bBox, Kepler.Interval.DInterval.mem, ρ]
      constructor <;> norm_num <;> linarith
    all_goals
      simp [Kepler.Interval.Cases.C6096597438bBox, Kepler.Interval.DInterval.mem, ρ]
  have hdisj := Kepler.Interval.Cases.C6096597438b_pos ρ hmem
  rcases hdisj with ⟨g, hgmem, hgeval⟩
  simp only [Kepler.Interval.Cases.C6096597438bGoals, List.mem_cons,
    List.not_mem_nil, or_false] at hgmem
  rcases hgmem with rfl | rfl
  · simp only [Kepler.Interval.DisjGoal.eval] at hgeval
    have hid : Kepler.Interval.Cases.C6096597438bExpr0.evalReal ρ =
        2 * Real.pi - 2 * asn797k x1 1 1 1 1 1 -
          (0.591 - 0.0331 * x1 + 0.506 * lfun 1 + 1) := by
      dsimp only [Kepler.Interval.Cases.C6096597438bExpr0,
        Kepler.Interval.Cases.C6096597438bMkExpr0,
        Kepler.Interval.IExpr.evalReal, Kepler.Interval.transReal]
      simp only [Kepler.Interval.Dyadic.toReal_def, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.empty_val',
        Fin.isValue, Fin.zero_eta, Fin.mk_one, pow_zero, mul_one, one_mul,
        Int.cast_ofNat, Int.cast_one, Nat.cast_ofNat, zpow_zero, zpow_one,
        zpow_neg, zpow_ofNat, ρ]
      have hpi : (4 : ℝ) * Real.arctan 1 = Real.pi := by
        rw [Real.arctan_one]; ring
      rw [hpi]
      have h34 : (3 : ℝ) * (2 ^ 2)⁻¹ = 3 / 4 := by norm_num
      rw [h34]
      rw [nliRest6096597438b_hybrid_sin]
      have hc : |Real.cos ((797 : ℝ) / 1000)| < 1 := by
        rw [abs_lt]
        exact ⟨by linarith [nliRest6096597438b_cos797_pos],
          nliRest6096597438b_cos797_lt_one⟩
      have hs : |Real.sin (Real.pi / x1)| ≤ 1 :=
        abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
      have hu : |Real.cos ((797 : ℝ) / 1000) * Real.sin (Real.pi / x1)| < 1 := by
        rw [abs_mul]
        calc |Real.cos ((797 : ℝ) / 1000)| * |Real.sin (Real.pi / x1)|
            ≤ |Real.cos ((797 : ℝ) / 1000)| * 1 :=
              mul_le_mul_of_nonneg_left hs (abs_nonneg _)
          _ = |Real.cos ((797 : ℝ) / 1000)| := by rw [mul_one]
          _ < 1 := hc
      rw [nliRest6096597438b_two_atan _
        (abs_lt.mp hu).1 (abs_lt.mp hu).2]
      simp [asn797k, lfun, h0]
      have h797 : (0.797 : ℝ) = 797 / 1000 := by norm_num
      rw [h797]
      norm_num
    rw [hid] at hgeval
    linarith
  · simp only [Kepler.Interval.DisjGoal.eval, Kepler.Interval.Cases.C6096597438bExpr1,
      Kepler.Interval.Cases.C6096597438bMkExpr1, Kepler.Interval.IExpr.evalReal] at hgeval
    norm_num at hgeval

/-- rest 2/62：HOL ineq entry `6096597438 a`（ineq.hl:1650，1 变量盒
[1,1]；PA21 `bank_6096597438a` / `proj_bank_6096597438a`）。
本波真闭合：`lfun 1 = 1`（`div_self`）后纯常数算术
（0.591 − 0.0331·64 + 0.506 + 1 = −0.0214 < 0）。 -/
theorem nliRest6096597438a : bank_6096597438a := by
  intro _h _hl _hh
  have hne : (h0 - 1 : ℝ) ≠ 0 := by norm_num [h0]
  have hlf : lfun 1 = 1 := by
    unfold lfun
    exact div_self hne
  rw [hlf]
  norm_num

/-- rest 3/62：HOL ineq entry `1965189142 a`（ineq.hl:1598，盒
[1.0,1.26]×[3,34]×[1,1]⁴；PA21 `bank_1965189142a` /
`proj_bank_1965189142a`）。资产状态：deferred-compute（`asnFnhk` 实分析
内容，证书不在库）。**已兑现 2026-11-12**（biefjhu-tm-w2）：证书发射入
`Kepler.Interval.Cases.C1965189142aHull`（300 叶 `by decide +kernel`，
零新增公理），closer `Kepler.Text.packIneqABIEFJHUa`
（PA22 `pka_bief_close` ∘ 证书正性）。
-- NEEDS: G4 证书发射（~~原需求~~ 已兑现）；§2a 查表接线主波（nli 28+127）
-- 其余件不变。 -/
theorem nliRest1965189142a : bank_1965189142a := Kepler.Text.packIneqABIEFJHUa

/-- rest 4/62：HOL ineq entry `1965189142 34`（ineq.hl:1587，盒
[1.0,1.26]×[1,1]⁵；PA21 `bank_1965189142x34` /
`proj_bank_1965189142x34`）。
本波真闭合：x1 ≥ 1 给 `lfunY1 … ≤ 1`，常数部 0.591 − 0.0331·34 = −0.5344
主导（余量 ≈0.0284）。Interval/Cases.C1965189142x34 的 G4 证书在库冗余
（其粘合引理归量产接线波，与本体闭合互不依赖）。 -/
theorem nliRest1965189142x34 : bank_1965189142x34 := by
  intro x1 x2 x3 x4 x5 x6 h1l _h1h _h2l _h2h _h3l _h3h _h4l _h4h _h5l _h5h _h6l _h6h
  have hlf : lfunY1 x1 x2 x3 x4 x5 x6 ≤ 1 := by
    unfold lfunY1 lfun h0
    exact (div_le_one (by norm_num : (0 : ℝ) < 1.26 - 1)).mpr (by linarith)
  have hc : (0.591 : ℝ) - 0.0331 * 34 = -0.5344 := by norm_num
  linarith

set_option maxHeartbeats 1000000 in
/-- rest 5/62：HOL ineq entry `JSPEVYT`（ineq.hl:1495，盒
[1,1]³×[2hmin,√8]²×[2,√8]；PA21 `bank_JSPEVYT` / `proj_bank_JSPEVYT`）。
资产状态：
**W2b 纯 Lean 闭合**（nli-w2b-hminus 2026-10-28）：与 CIHTIUM 同族同法
（w2b 块 `3/2 < hminus²` + CJFZZDW 逐槽保序平移）：eta_y² = a·b·c/ups 在
[4hminus²,√8]²×[4,√8] 三步保序至角点 (2hminus,2hminus,2)，角点值
4·(4hminus²)²/(16·4hminus²−16) ≥ 9/5 > 1.34² 字面量算术（9/5 因子式
(A−6)(5A−6) ≥ 0 定号）。探针 `$S/nli-w2b-hminus/probe_jspevyt.log`：RC=0，
`#print axioms Kepler.Assembly.nliRestJSPEVYT` = 标准三
（propext/choice/Quot.sound，零 sorryAx/native_decide）。
陈述逐字未动（只加证明 + 复用 w2b 块）。 -/
theorem nliRestJSPEVYT : bank_JSPEVYT := by
  intro y1 y2 y3 y4 y5 y6 _ _ _ _ _ _ h4l h4h h5l h5h h6l h6h
  obtain ⟨h12, h13, _⟩ := mi_hminus_prop
  have hmn : (0:ℝ) ≤ hminus := by linarith
  have hH : (3:ℝ)/2 < hminus ^ 2 := w2bHminusSq
  have hA6 : (6:ℝ) < 4 * hminus ^ 2 := by linarith
  have hA8 : 4 * hminus ^ 2 ≤ 8 := by
    have hsq : hminus ^ 2 < (1.3:ℝ) ^ 2 := by nlinarith [h13, hmn]
    linarith
  -- x-空间盒事实：a=y4², b=y5² ∈ [4hminus², 8]，c=y6² ∈ [4, 8]
  have b4 : 4 * hminus ^ 2 ≤ y4 * y4 := by
    have s : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
    have m : (2 * hminus) * (2 * hminus) ≤ y4 * y4 :=
      mul_le_mul h4l h4l (by linarith) (by linarith)
    rw [s] at m; exact m
  have b4u : y4 * y4 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y4 * y4 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h4h h4h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b5 : 4 * hminus ^ 2 ≤ y5 * y5 := by
    have s : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
    have m : (2 * hminus) * (2 * hminus) ≤ y5 * y5 :=
      mul_le_mul h5l h5l (by linarith) (by linarith)
    rw [s] at m; exact m
  have b5u : y5 * y5 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y5 * y5 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h5h h5h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b6 : (4:ℝ) ≤ y6 * y6 := by
    have s : (2:ℝ) * 2 = 4 := by norm_num
    have m : (2:ℝ) * 2 ≤ y6 * y6 := mul_le_mul h6l h6l (by norm_num) (by linarith)
    rw [s] at m; exact m
  have b6u : y6 * y6 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y6 * y6 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h6h h6h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have h4n : (0:ℝ) ≤ y4 * y4 := by linarith
  have h5n : (0:ℝ) ≤ y5 * y5 := by linarith
  have h6n : (0:ℝ) ≤ y6 * y6 := by linarith
  have g4 : (6:ℝ) ≤ y4 * y4 := hA6.le.trans b4
  have g5 : (6:ℝ) ≤ y5 * y5 := hA6.le.trans b5
  -- ups 正性（四处实例）
  have huabc : 0 < upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2bupsPos _ _ _ g4 b4u g5 b5u b6 b6u
  have huab4 : 0 < upsX (y4*y4) (y5*y5) 4 :=
    w2bupsPos _ _ _ g4 b4u g5 b5u (by norm_num) (by norm_num)
  have huAb4 : 0 < upsX (4*hminus^2) (y5*y5) 4 :=
    w2bupsPos _ _ _ hA6.le hA8 g5 b5u (by norm_num) (by norm_num)
  have huAA4 : 0 < upsX (4*hminus^2) (4*hminus^2) 4 :=
    w2bupsPos _ _ _ hA6.le hA8 hA6.le hA8 (by norm_num) (by norm_num)
  have hprod : 0 ≤ (y4*y4) * (y5*y5) := mul_nonneg h4n h5n
  -- 槽位差平方界
  have hab4 : ((y4*y4) - (y5*y5))^2 ≤ 4 * (y6*y6) := by
    have u1 : (y4*y4) - (y5*y5) ≤ 2 := by linarith
    have u2 : (y5*y5) - (y4*y4) ≤ 2 := by linarith
    have s4 : ((y4*y4) - (y5*y5))^2 ≤ 4 := by nlinarith [u1, u1, u2, u2]
    have h16 : (16:ℝ) ≤ 4 * (y6*y6) := by nlinarith [b6]
    linarith
  have hsb4 : ((y5*y5) - 4)^2 ≤ 4*hminus^2 * (y4*y4) := by
    have u1 : (y5*y5) - 4 ≤ 4 := by linarith
    have u2 : 4 - (y5*y5) ≤ 4 := by linarith
    have s4 : ((y5*y5) - 4)^2 ≤ 16 := by nlinarith [u1, u1, u2, u2]
    have hAA : (16:ℝ) ≤ 4*hminus^2 * (y4*y4) := by
      have hml : (4*hminus^2) * (4*hminus^2) ≤ 4*hminus^2 * (y4*y4) :=
        mul_le_mul_of_nonneg_left b4 (by linarith)
      have h36 : (36:ℝ) ≤ (4*hminus^2) * (4*hminus^2) := by nlinarith [hA6.le]
      linarith
    linarith
  have hss4 : (4*hminus^2 - 4)^2 ≤ 4*hminus^2 * (y5*y5) := by
    have u1 : 4*hminus^2 - 4 ≤ 4 := by linarith
    have u2 : 4 - 4*hminus^2 ≤ 4 := by linarith
    have s4 : (4*hminus^2 - 4)^2 ≤ 16 := by nlinarith [u1, u1, u2, u2]
    have hAA : (16:ℝ) ≤ 4*hminus^2 * (y5*y5) := by
      have hml : (4*hminus^2) * (4*hminus^2) ≤ 4*hminus^2 * (y5*y5) :=
        mul_le_mul_of_nonneg_left b5 (by linarith)
      have h36 : (36:ℝ) ≤ (4*hminus^2) * (4*hminus^2) := by nlinarith [hA6.le]
      linarith
    linarith
  -- 单调链：E(a,b,c) ≥ E(a,b,4) ≥ E(A,b,4) ≥ E(A,A,4) ≥ 9/5 > 1.34²
  have s3 : (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4
      ≤ (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2betaStep3 _ _ _ _ hprod huab4 huabc b6 hab4
  have s2 : (4*hminus^2) * (y5*y5) * 4 / upsX (4*hminus^2) (y5*y5) 4
      ≤ (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4 :=
    w2betaStep1 _ _ _ _ (mul_nonneg h5n (by norm_num)) huAb4 huab4 b4 hsb4
  have huB44 : 0 < upsX (y5*y5) (4*hminus^2) 4 :=
    w2bupsPos _ _ _ g5 b5u hA6.le hA8 (by norm_num) (by norm_num)
  have s1pre : (4*hminus^2) * (4*hminus^2) * 4 / upsX (4*hminus^2) (4*hminus^2) 4
      ≤ (y5*y5) * (4*hminus^2) * 4 / upsX (y5*y5) (4*hminus^2) 4 :=
    w2betaStep1 _ _ _ _ (mul_nonneg (by linarith) (by norm_num)) huAA4 huB44 b5 hss4
  have s1 : (4*hminus^2) * (4*hminus^2) * 4 / upsX (4*hminus^2) (4*hminus^2) 4
      ≤ (4*hminus^2) * (y5*y5) * 4 / upsX (4*hminus^2) (y5*y5) 4 := by
    have c1 : (y5*y5) * (4*hminus^2) * 4 / upsX (y5*y5) (4*hminus^2) 4
        = (4*hminus^2) * (y5*y5) * 4 / upsX (4*hminus^2) (y5*y5) 4 := by
      rw [w2bhsymP (y5*y5) (4*hminus^2) 4]; ring
    linarith [s1pre, c1]
  have hcorner : (1.34:ℝ)^2 < (4*hminus^2)*(4*hminus^2)*4
      / upsX (4*hminus^2) (4*hminus^2) 4 := by
    have hups4 : upsX (4*hminus^2) (4*hminus^2) 4 = 16*(4*hminus^2) - 16 := by
      unfold upsX; ring
    have hf : (0:ℝ) ≤ (4*hminus^2 - 6)*(5*(4*hminus^2) - 6) :=
      mul_nonneg (sub_nonneg.mpr hA6.le) (by linarith [hA6.le])
    have hpos16 : (0:ℝ) < 16*(4*hminus^2) - 16 := by linarith
    rw [hups4, lt_div_iff₀ hpos16]
    nlinarith [hf, hA6.le]
  have heq : eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := by
    have huns : eta_y y4 y5 y6
        = Real.sqrt ((y4*y4) * (y5*y5) * (y6*y6)
          / upsX (y4*y4) (y5*y5) (y6*y6)) := rfl
    have hpos : 0 ≤ (y4*y4) * (y5*y5) * (y6*y6)
        / upsX (y4*y4) (y5*y5) (y6*y6) :=
      div_nonneg (mul_nonneg (mul_nonneg h4n h5n) h6n) huabc.le
    rw [huns, Real.sq_sqrt hpos]
  calc eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := heq
    _ ≥ (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4 := s3
    _ ≥ (4*hminus^2) * (y5*y5) * 4 / upsX (4*hminus^2) (y5*y5) 4 := s2
    _ ≥ (4*hminus^2) * (4*hminus^2) * 4 / upsX (4*hminus^2) (4*hminus^2) 4 := s1
    _ > 1.34 ^ 2 := hcorner


/-- rest 6/62：HOL ineq entry `QITNPEA 4003532128 a`（ineq.hl:1290，盒
[2hmin,2hplus]×[2,√8]×[√2,√2]³×[2,√8]；PA21 `bank_QITNPEA4003532128a` /
`proj_bank_QITNPEA4003532128a`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA4003532128a : bank_QITNPEA4003532128a :=
  Kepler.NliQitnpea.nliRestQITNPEA4003532128a_proved

/-- rest 7/62：HOL ineq entry `IXPOTPA`（ineq.hl:1265，盒
[2hmin,2hplus]×[2,2hmin]²×[√8,4hmin]×[2,2hmin]²；PA21 `bank_IXPOTPA` /
`proj_bank_IXPOTPA`——PA25 `IXPOTPA_MERGED` 已按逐应用法消费此投影）。
资产状态：deferred-compute（证书不在库）。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestIXPOTPA : bank_IXPOTPA := sorry

/-- rest 8/62：HOL ineq entry `TXQTPVC`（ineq.hl:1241，盒
[2hmin,2hplus]×[2,2hmin]²×[2,√8]×[2,2hmin]²；PA21 `bank_TXQTPVC` /
`proj_bank_TXQTPVC`——PA25 `TXQTPVC_MERGED` 已消费）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestTXQTPVC : bank_TXQTPVC := sorry

/-- rest 9/62：HOL ineq entry `QITNPEA 3725403817`（ineq.hl:1221，盒
[2hmin,2hplus]×[2,2hmin]³×[2,2.1]×[2,2hmin]²；PA21
`bank_QITNPEA3725403817` / `proj_bank_QITNPEA3725403817`）。
已闭合：在库 G4 证书 `Kepler.Interval.Cases.CQITNPEAx3725403817`
（964,984 叶 / 2,775 分片，prec 64 bb_arb）经 `evalReal` 恒等式粘合
（`A2QITNPEAGlue`：ite 树 = atn2 逐臂桥 + `39/25 − dihY` 恒等式）+
端点嵌入（`mi_hminus_prop`/`hplus` 十进制原盒 ⊆ dyadic 外扩盒）。 -/
theorem nliRestQITNPEA3725403817 : bank_QITNPEA3725403817 :=
  A2Rest9W1.nliRestQITNPEA3725403817_slot
    Kepler.Interval.Cases.CQITNPEAx3725403817_pos

/-- rest 10/62：HOL ineq entry `QITNPEAv2 4003532128`（ineq.hl:1193，盒
[2hmin,2hplus]×[2,2hmin]³×[2,√8]×[2,2hmin]²；PA21
`bank_QITNPEAv24003532128` / `proj_bank_QITNPEAv24003532128`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEAv24003532128 : bank_QITNPEAv24003532128 := sorry

/-- rest 11/62：HOL ineq entry `PEMKWKU`（ineq.hl:1169，盒
[2hmin,2hplus]×[2,√8]×[2,2hmin]×[2,√8]×[2,2hmin]×[2,√8]；PA21
`bank_PEMKWU` / `proj_bank_PEMKWU`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestPEMKWU : bank_PEMKWU := sorry

/-- rest 12/62：HOL ineq entry `TEWNSCJ`（ineq.hl:1146，盒
[2hmin,2hplus]×[2,2hmin]³×[2,√8]×[2,2hmin]²；PA21 `bank_TEWNSCJ` /
`proj_bank_TEWNSCJ`——PA25 `TEWNSCJ_MERGED` 已消费，hrad/he1/he2 桥
`p25_gamma23Full8X_yOfX_eq` 就位）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestTEWNSCJ : bank_TEWNSCJ := sorry

/-- rest 13/62：HOL ineq entry `QITNPEA 5400790175 b`（ineq.hl:1121，盒
[2hmin,2hplus]×[2,2hmin]³×[2hmin,√8]×[2,2hmin]²；PA21
`bank_QITNPEA5400790175b` / `proj_bank_QITNPEA5400790175b`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA5400790175b : bank_QITNPEA5400790175b := sorry

/-- rest 14/62：HOL ineq entry `QITNPEA 5400790175 a`（ineq.hl:1103，
盒同 rest 13；PA21 `bank_QITNPEA5400790175a` /
`proj_bank_QITNPEA5400790175a`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA5400790175a : bank_QITNPEA5400790175a := sorry

/-- rest 15/62：HOL ineq entry `QITNPEA 3848804089`（ineq.hl:1059，盒
[2hmin,2hplus]×[2,2hmin]⁵；PA21 `bank_QITNPEA3848804089` /
`proj_bank_QITNPEA3848804089`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA3848804089 : bank_QITNPEA3848804089 := sorry

/-- rest 16/62：HOL ineq entry `QITNPEA 5814748276`（ineq.hl:1041，盒同
rest 15；PA21 `bank_QITNPEA5814748276` / `proj_bank_QITNPEA5814748276`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA5814748276 : bank_QITNPEA5814748276 := sorry

/-- rest 17/62：HOL ineq entry `QITNPEA 6206775865`（ineq.hl:1023，盒同
rest 15；PA21 `bank_QITNPEA6206775865` / `proj_bank_QITNPEA6206775865`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA6206775865 : bank_QITNPEA6206775865 := sorry

/-- rest 18/62：HOL ineq entry `QITNPEA 5653753305`（ineq.hl:1004，盒
[2hmin,2hplus]×[2,2hmin]⁵；PA21 `bank_QITNPEA5653753305` /
`proj_bank_QITNPEA5653753305`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA5653753305 : bank_QITNPEA5653753305 := sorry

/-- rest 19/62：HOL ineq entry `BIXPCGW 9455898160`（ineq.hl:985，盒
[2hmin,2hplus]×[2,2hmin]⁵，HOL 字面 `-- #0.00569` 双重负号；PA21
`bank_BIXPCGW9455898160` / `proj_bank_BIXPCGW9455898160`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW9455898160 : bank_BIXPCGW9455898160 := sorry

/-- rest 20/62：HOL ineq entry `FWGKMBZ`（ineq.hl:967，盒
[2hmin,2hplus]×[2,√8]⁵；PA21 `bank_FWGKMBZ` / `proj_bank_FWGKMBZ`）。

证明（nli A1 车道，2026-10-22）：在库 G4 证书
`Kepler.Interval.Cases.CFWGKMBZ`（605 分片 + Base，205,418 叶，
`CFWGKMBZ_pos`）经 `evalReal` 粘合（证书表达式 = `yOfX deltaX`，全多项式）
+ 端点嵌入（十进制原盒 ⊆ dyadic 外扩盒，`mi_hminus_prop`）。 -/
theorem nliRestFWGKMBZ : bank_FWGKMBZ := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsqrt8 : Real.sqrt 8 ≤ Kepler.Interval.Dyadic.toReal
      (⟨759250125, -28⟩ : Kepler.Interval.Dyadic) := by
    rw [Kepler.Interval.Dyadic.toReal_def]
    norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num), Real.sqrt_nonneg 8]
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.CFWGKMBZBox
      ![hminus, y1, y2, y3, y4, y5, y6] := by
    intro i
    fin_cases i
    · show (⟨⟨322122547, -28⟩, ⟨348966093, -28⟩⟩ :
          Kepler.Interval.DInterval).mem hminus
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        linarith [mi_hminus_prop.1]
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        linarith [mi_hminus_prop.2.1]
    · show (⟨⟨2576980377, -30⟩, ⟨711568707, -28⟩⟩ :
          Kepler.Interval.DInterval).mem y1
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        linarith [mi_hminus_prop.1]
      · rw [Kepler.Interval.Dyadic.toReal_def]
        norm_num [hplus] at h1h ⊢
        linarith
    · show (⟨⟨2, 0⟩, ⟨759250125, -28⟩⟩ : Kepler.Interval.DInterval).mem y2
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        exact h2l
      · exact le_trans h2h hsqrt8
    · show (⟨⟨2, 0⟩, ⟨759250125, -28⟩⟩ : Kepler.Interval.DInterval).mem y3
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        exact h3l
      · exact le_trans h3h hsqrt8
    · show (⟨⟨2, 0⟩, ⟨759250125, -28⟩⟩ : Kepler.Interval.DInterval).mem y4
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        exact h4l
      · exact le_trans h4h hsqrt8
    · show (⟨⟨2, 0⟩, ⟨759250125, -28⟩⟩ : Kepler.Interval.DInterval).mem y5
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        exact h5l
      · exact le_trans h5h hsqrt8
    · show (⟨⟨2, 0⟩, ⟨759250125, -28⟩⟩ : Kepler.Interval.DInterval).mem y6
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        exact h6l
      · exact le_trans h6h hsqrt8
  have heq : ∀ ρ : Fin 7 → ℝ,
      Kepler.Interval.Cases.CFWGKMBZExpr.evalReal ρ =
        yOfX deltaX (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) := by
    intro ρ
    simp only [Kepler.Interval.Cases.CFWGKMBZExpr, Kepler.Interval.IExpr.evalReal,
      deltaX, yOfX, Kepler.Interval.Dyadic.toReal_int, Int.cast_zero, sub_zero]
  have hpos := Kepler.Interval.Cases.CFWGKMBZ_pos
    ![hminus, y1, y2, y3, y4, y5, y6] hmem
  rw [heq] at hpos
  simpa using hpos

/-- rest 21/62：HOL ineq entry `FHBVYXZ b`（ineq.hl:942；PA21
`bank_FHBVYXZb` / `proj_bank_FHBVYXZb`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestFHBVYXZb : bank_FHBVYXZb := sorry

/-- rest 22/62：HOL ineq entry `FHBVYXZ a`（ineq.hl:914；PA21
`bank_FHBVYXZa` / `proj_bank_FHBVYXZa`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestFHBVYXZa : bank_FHBVYXZa := sorry

/-- rest 23/62：HOL ineq entry `FHBVYXZv2 a`（ineq.hl:888；PA21
`bank_FHBVYXZv2a` / `proj_bank_FHBVYXZv2a`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestFHBVYXZv2a : bank_FHBVYXZv2a := sorry

/-- rest 24/62：HOL ineq entry `QITNPEA 2134082733`（ineq.hl:864，盒
[2hmin,2hplus]×[2,2hmin]³×[2hmin,√8]×[2,2hmin]²；PA21
`bank_QITNPEA2134082733` / `proj_bank_QITNPEA2134082733`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA2134082733 : bank_QITNPEA2134082733 := sorry

/-- rest 25/62：HOL idv `QITNPEA1 2 2 9063653052 A`（ineq.hl:845-862
make_F4/add_QITNPEA1 循环；PA21 `bank_QITNPEA1_2_2 = bank_QITNPEA1tmpl
2 2` / `proj_bank_QITNPEA1_2_2`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_2_2 : bank_QITNPEA1_2_2 :=
  Kepler.NliBanks3.nliRestQITNPEA1_2_2

/-- rest 26/62：HOL idv `QITNPEA1 2 1 9063653052 A`（同循环；PA21
`bank_QITNPEA1_2_1` / `proj_bank_QITNPEA1_2_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_2_1 : bank_QITNPEA1_2_1 :=
  Kepler.NliBanks3.nliRestQITNPEA1_2_1

/-- rest 27/62：HOL idv `QITNPEA1 2 0 9063653052 A`（同循环；PA21
`bank_QITNPEA1_2_0` / `proj_bank_QITNPEA1_2_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_2_0 : bank_QITNPEA1_2_0 := sorry

/-- rest 28/62：HOL idv `QITNPEA1 1 2 9063653052 A`（同循环；PA21
`bank_QITNPEA1_1_2` / `proj_bank_QITNPEA1_1_2`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_1_2 : bank_QITNPEA1_1_2 := sorry

/-- rest 29/62：HOL idv `QITNPEA1 1 1 9063653052 A`（同循环；PA21
`bank_QITNPEA1_1_1` / `proj_bank_QITNPEA1_1_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_1_1 : bank_QITNPEA1_1_1 := sorry

/-- rest 30/62：HOL idv `QITNPEA1 1 0 9063653052 A`（同循环；PA21
`bank_QITNPEA1_1_0` / `proj_bank_QITNPEA1_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_1_0 : bank_QITNPEA1_1_0 := sorry

/-- rest 31/62：HOL ineq entry `QITNPEA 9939613598`（ineq.hl:798，盒
[2hmin,2hplus]×[2,2hmin]³×[2hplus,√8]×[2,2hmin]²；PA21
`bank_QITNPEA9939613598` / `proj_bank_QITNPEA9939613598`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA9939613598 : bank_QITNPEA9939613598 := sorry

/-- rest 32/62：HOL ineq entry `BIXPCGW 7274157868 a`（ineq.hl:776，盒同
rest 31；PA21 `bank_BIXPCGW7274157868a` /
`proj_bank_BIXPCGW7274157868a`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW7274157868a : bank_BIXPCGW7274157868a := sorry

/-- rest 33/62：HOL ineq entry `BIXPCGW b`（ineq.hl:758，盒
[2hmin,2hplus]×[2,√8]²×[2,2hplus]×[2,√8]²；PA21 `bank_BIXPCGWb` /
`proj_bank_BIXPCGWb`）。资产状态：**真证**（2026-11-06 `nli-bank-triage` M1）。
证法：`deltaX` 对每个变量单独凹 ⇒ 盒上最小值在角点；有理放大盒 64 个角点
`norm_num` 判决（min 92.559 > 92 > 60，真最小 96.11）。实现在
`Kepler/NliBanks.lean`（211 行，只 import `PackingAuto21`，无环）。 -/
theorem nliRestBIXPCGWb : bank_BIXPCGWb := Kepler.NliBanks.nliRestBIXPCGWb

/-- rest 34/62：HOL ineq entry `BIXPCGW 1738910218 a2`（ineq.hl:739，盒
同 rest 33；PA21 `bank_BIXPCGW1738910218a2` /
`proj_bank_BIXPCGW1738910218a2`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW1738910218a2 : bank_BIXPCGW1738910218a2 :=
  Kepler.NliBanks2.nliBIXPCGW1738910218a2

/-- rest 35/62：HOL ineq entry `BIXPCGW 7080972881 a2`（ineq.hl:721，盒
[2hmin,2hplus]×[2hmin,√8]×[2,√8]⁴；PA21 `bank_BIXPCGW7080972881a2` /
`proj_bank_BIXPCGW7080972881a2`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW7080972881a2 : bank_BIXPCGW7080972881a2 :=
  Kepler.NliBanks2.nliBIXPCGW7080972881a2

/-- rest 36/62：HOL ineq entry `BIXPCGW 6652007036 a2`（ineq.hl:701，盒
[2hmin,2hplus]×[2,√8]⁵；PA21 `bank_BIXPCGW6652007036a2` /
`proj_bank_BIXPCGW6652007036a2`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW6652007036a2 : bank_BIXPCGW6652007036a2 :=
  Kepler.NliBanks2.nliBIXPCGW6652007036a2

/-- rest 37/62：HOL ineq entry `GLFVCVK4 2477216213 y4subcrit`
（ineq.hl:675，盒 [2hmin,2hplus]×[2hmin,√8]×[2,2hmin]⁴；PA21
`bank_GLFVCVK4y4subcrit` / `proj_bank_GLFVCVK4y4subcrit`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4y4subcrit : bank_GLFVCVK4y4subcrit := sorry

/-- rest 38/62：HOL ineq entry `GLFVCVK4 2477216213 y4supercrit`
（ineq.hl:649，盒 [2hmin,2hplus]×[2,2h0]×[2,2hmin]×[2hplus,√8]×
[2,2hmin]²；PA21 `bank_GLFVCVK4y4supercrit` /
`proj_bank_GLFVCVK4y4supercrit`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4y4supercrit : bank_GLFVCVK4y4supercrit := sorry

/-- rest 39/62：HOL ineq entry `GLFVCVK4 2477216213 y4crit`
（ineq.hl:623，盒 [2hmin,2hplus]×[2hmin,2hplus]×[2,2hmin]×
[2hmin,2hplus]×[2,2hmin]²；PA21 `bank_GLFVCVK4y4crit` /
`proj_bank_GLFVCVK4y4crit`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4y4crit : bank_GLFVCVK4y4crit := sorry

/-- rest 40/62：HOL ineq entry `GLFVCVK4a 8328676778`（ineq.hl:586，盒
[2hmin,2hplus]×[2,2hmin]²×[2hmin,2hplus]×[2,2hmin]²；PA21
`bank_GLFVCVK4a8328676778` / `proj_bank_GLFVCVK4a8328676778`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4a8328676778 : bank_GLFVCVK4a8328676778 := sorry

/-- rest 41/62：HOL ineq entry `GLFVCVK4 2477216213`（ineq.hl:559，盒
[2hmin,2hplus]×[2,√8]⁵；PA21 `bank_GLFVCVK4` / `proj_bank_GLFVCVK4`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4 : bank_GLFVCVK4 := sorry

/-- rest 42/62：HOL ineq entry `MKFKQWU halfwt`（ineq.hl:523，盒
[2hmin,2hplus]×[2hplus,√8]×[2,√8]×[2hmin,√8]×[2,√8]²；PA21
`bank_MKFKQWUhalfwt` / `proj_bank_MKFKQWUhalfwt`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestMKFKQWUhalfwt : bank_MKFKQWUhalfwt :=
  Kepler.NliBanks5.nliRestMKFKQWUhalfwt

/-- rest 43/62：HOL ineq entry `MKFKQWU`（ineq.hl:502，盒
[2hmin,2hplus]×[2hmin,√8]²×[2,√8]×[2hmin,√8]²；PA21 `bank_MKFKQWU` /
`proj_bank_MKFKQWU`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestMKFKQWU : bank_MKFKQWU :=
  Kepler.NliBanks3.nliRestMKFKQWU

/-- rest 44/62：HOL idv `ZTGIJCF4 1 1 1 1 1821661595`（ineq.hl:486-499
make_F4 循环；PA21 `bank_ZTGIJCF4_1_1_1_1 = bank_ZTGIJCF4tmpl 1 1 1 1` /
`proj_bank_ZTGIJCF4_1_1_1_1`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_1_1_1 : bank_ZTGIJCF4_1_1_1_1 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_1_1_1

/-- rest 45/62：HOL idv `ZTGIJCF4 1 1 1 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_1_1_0` / `proj_bank_ZTGIJCF4_1_1_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_1_1_0 : bank_ZTGIJCF4_1_1_1_0 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_1_1_0

/-- rest 46/62：HOL idv `ZTGIJCF4 1 1 0 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_1_0_1` / `proj_bank_ZTGIJCF4_1_1_0_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_1_0_1 : bank_ZTGIJCF4_1_1_0_1 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_1_0_1

/-- rest 47/62：HOL idv `ZTGIJCF4 1 1 0 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_1_0_0` / `proj_bank_ZTGIJCF4_1_1_0_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_1_0_0 : bank_ZTGIJCF4_1_1_0_0 := sorry

/-- rest 48/62：HOL idv `ZTGIJCF4 1 0 1 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_0_1_1` / `proj_bank_ZTGIJCF4_1_0_1_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_0_1_1 : bank_ZTGIJCF4_1_0_1_1 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_0_1_1

/-- rest 49/62：HOL idv `ZTGIJCF4 1 0 1 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_0_1_0` / `proj_bank_ZTGIJCF4_1_0_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_0_1_0 : bank_ZTGIJCF4_1_0_1_0 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_0_1_0

/-- rest 50/62：HOL idv `ZTGIJCF4 1 0 0 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_0_0_1` / `proj_bank_ZTGIJCF4_1_0_0_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_0_0_1 : bank_ZTGIJCF4_1_0_0_1 := sorry

/-- rest 51/62：HOL idv `ZTGIJCF4 1 0 0 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_0_0_0` / `proj_bank_ZTGIJCF4_1_0_0_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_0_0_0 : bank_ZTGIJCF4_1_0_0_0 := sorry

/-- rest 52/62：HOL idv `ZTGIJCF4 0 1 1 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_1_1_1` / `proj_bank_ZTGIJCF4_0_1_1_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_1_1_1 : bank_ZTGIJCF4_0_1_1_1 :=
  Kepler.NliBanks5.nliRestZTGIJCF4_0_1_1_1

/-- rest 53/62：HOL idv `ZTGIJCF4 0 1 1 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_1_1_0` / `proj_bank_ZTGIJCF4_0_1_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_1_1_0 : bank_ZTGIJCF4_0_1_1_0 := sorry

/-- rest 54/62：HOL idv `ZTGIJCF4 0 1 0 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_1_0_1` / `proj_bank_ZTGIJCF4_0_1_0_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_1_0_1 : bank_ZTGIJCF4_0_1_0_1 := sorry

/-- rest 55/62：HOL idv `ZTGIJCF4 0 1 0 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_1_0_0` / `proj_bank_ZTGIJCF4_0_1_0_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_1_0_0 : bank_ZTGIJCF4_0_1_0_0 := sorry

/-- rest 56/62：HOL idv `ZTGIJCF4 0 0 1 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_0_1_1` / `proj_bank_ZTGIJCF4_0_0_1_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_0_1_1 : bank_ZTGIJCF4_0_0_1_1 := sorry

/-- rest 57/62：HOL idv `ZTGIJCF4 0 0 1 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_0_1_0` / `proj_bank_ZTGIJCF4_0_0_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_0_1_0 : bank_ZTGIJCF4_0_0_1_0 := sorry

/-- rest 58/62：HOL idv `ZTGIJCF4 0 0 0 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_0_0_1` / `proj_bank_ZTGIJCF4_0_0_0_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_0_0_1 : bank_ZTGIJCF4_0_0_0_1 := sorry

/-- rest 59/62：HOL idv `ZTGIJCF4 0 0 0 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_0_0_0` / `proj_bank_ZTGIJCF4_0_0_0_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_0_0_0 : bank_ZTGIJCF4_0_0_0_0 := sorry

/-- rest 60/62：HOL ineq entry `ZTGIJCF0`（ineq.hl:446，1 变量盒 [1,1]，
5-叶以上聚簇常数核算 `5a + b·2π > 0`；PA21 `bank_ZTGIJCF0` /
`proj_bank_ZTGIJCF0`）。
本波真闭合：spine 常数（`aSpine5 = 0.0560305`、`bSpine5 = −0.0445813`）
+ `Real.pi_lt_d4`（π < 3.1416）夹逼，真余量 ≈3.9e-5。 -/
theorem nliRestZTGIJCF0 : bank_ZTGIJCF0 := by
  intro _d _hl _hh
  have hm : (0.0891626 : ℝ) * Real.pi < 0.0891626 * 3.1416 :=
    mul_lt_mul_of_pos_left Real.pi_lt_d4 (by norm_num)
  unfold aSpine5 bSpine5
  norm_num at hm ⊢
  linarith

/-- rest 61/62：HOL ineq entry `GCKBQEA`（ineq.hl:1352，盒
[2hmin,2hplus]×[2,√8]⁵；PA21 `bank_GCKBQEA` / `proj_bank_GCKBQEA`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGCKBQEA : bank_GCKBQEA :=
  Kepler.NliBanks8.nliRestGCKBQEA

/-- rest 62/62：HOL ineq entry `RQWUDDU`（ineq.hl:1332，盒同 rest 61；
PA21 `bank_RQWUDDU` / `proj_bank_RQWUDDU`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestRQWUDDU : bank_RQWUDDU := sorry

/-- 中层骨架 1d 本体：62 条 rest 叶的显式合取装配（照 PA21
`pack_nonlinear_rest` 逐位对齐，位次 = IdLists 注册序；每枚组件 =
上方具名骨架件，与 PA21 62 枚 `proj_bank_*` 一一对应）。
-- NEEDS: 无独立债务——骨架债仅自上方 59 枚开放组件流入。 -/
theorem nliPackNonlinearRest : pack_nonlinear_rest :=
  ⟨nliRest6096597438b, nliRest6096597438a, nliRest1965189142a,
    nliRest1965189142x34, nliRestJSPEVYT, nliRestQITNPEA4003532128a,
    nliRestIXPOTPA, nliRestTXQTPVC, nliRestQITNPEA3725403817,
    nliRestQITNPEAv24003532128, nliRestPEMKWU, nliRestTEWNSCJ,
    nliRestQITNPEA5400790175b, nliRestQITNPEA5400790175a,
    nliRestQITNPEA3848804089, nliRestQITNPEA5814748276,
    nliRestQITNPEA6206775865, nliRestQITNPEA5653753305,
    nliRestBIXPCGW9455898160, nliRestFWGKMBZ, nliRestFHBVYXZb,
    nliRestFHBVYXZa, nliRestFHBVYXZv2a, nliRestQITNPEA2134082733,
    nliRestQITNPEA1_2_2, nliRestQITNPEA1_2_1, nliRestQITNPEA1_2_0,
    nliRestQITNPEA1_1_2, nliRestQITNPEA1_1_1, nliRestQITNPEA1_1_0,
    nliRestQITNPEA9939613598, nliRestBIXPCGW7274157868a, nliRestBIXPCGWb,
    nliRestBIXPCGW1738910218a2, nliRestBIXPCGW7080972881a2,
    nliRestBIXPCGW6652007036a2, nliRestGLFVCVK4y4subcrit,
    nliRestGLFVCVK4y4supercrit, nliRestGLFVCVK4y4crit,
    nliRestGLFVCVK4a8328676778, nliRestGLFVCVK4, nliRestMKFKQWUhalfwt,
    nliRestMKFKQWU, nliRestZTGIJCF4_1_1_1_1, nliRestZTGIJCF4_1_1_1_0,
    nliRestZTGIJCF4_1_1_0_1, nliRestZTGIJCF4_1_1_0_0,
    nliRestZTGIJCF4_1_0_1_1, nliRestZTGIJCF4_1_0_1_0,
    nliRestZTGIJCF4_1_0_0_1, nliRestZTGIJCF4_1_0_0_0,
    nliRestZTGIJCF4_0_1_1_1, nliRestZTGIJCF4_0_1_1_0,
    nliRestZTGIJCF4_0_1_0_1, nliRestZTGIJCF4_0_1_0_0,
    nliRestZTGIJCF4_0_0_1_1, nliRestZTGIJCF4_0_0_1_0,
    nliRestZTGIJCF4_0_0_0_1, nliRestZTGIJCF4_0_0_0_0, nliRestZTGIJCF0,
    nliRestGCKBQEA, nliRestRQWUDDU⟩

/-! **A11 车道记账（2026-10-08，纯注释块，骨架代码逐字零改动）**：上游 PA21
的 GIANT 已诚实收窄——`pack_nonlinear_rest` 的 def 体从 unknown-Prop
（`:= sorry`，语句本身未定形）换成 62 条显式盒式 `bank_*` 合取（PA21
"bank rest" 节；字面 40 条直录 ineq.hl，行号经 ineqs.json 交叉验证；生成
22 条按 make_F4 / add_QITNPEA1 循环模板参数化；QITNPEA1 模板残段
`// + &m *beta_bump_lb` 按 ineq.hl:855 doc 注记「Removed beta_bump_lb」
转录并登记 registered reconciliation）。效果链（`#print axioms` 实证）：
PA21 侧 `pack_nonlinear_rest` / `pack_nonlinear_non_ox3q1h` / 三枚
`proj_*_bank` / `tsk_hyp` = 标准三公理零 sorryAx；本节 1a-1d 四骨架件的
陈述自此全部 pin 死在显式盒式上。
-- NEEDS（重记账）: ①81 条逐条证书债务不变（1a 七条 + 1b 十条 + 1c 两条
+ 1d 六十二条；GRKIBMP B V2 属 16 条真残余清单）；②在库两案粘合接线：
`bank_QITNPEA3725403817`（内核闭合 2026-09-18）与 `bank_1965189142x34`
（Cases.C1965189142x34）→ §2a 查表（量产波）；③`nliPackNonlinearNonOx3q1h`
（骨架 1）的 sorryAx 仍来自四骨架件的 sorry 体——证书灌装波按件转真。 -/

/-- 中层骨架 1：HOL `pack_nonlinear_non_ox3q1h`（merge_ineq.hl:118-122）分量
本体 = 四切片组骨架件的显式装配（**真推导**，无独立债务；对照 PA21:403-405
def 的四个合取项）。 -/
theorem nliPackNonlinearNonOx3q1h : pack_nonlinear_non_ox3q1h :=
  ⟨nliCell3Bank, nliTskBank, nliGrkBank, nliPackNonlinearRest⟩

/-! #### 分量 2/6 `ox3q1hP25`（230 条 = ineqdata3q1h.hl 46 record × 5 支） -/

/-- 中层骨架 2：HOL `ox3q1h`（Oxl_def.hl；cc_v11 模型 4-基数 quarter case 的
证书不等式库）接口分量本体。
资产状态：陈述层已定形——`ox3q1hP25`（PackingAuto25.lean:94）已于 DEF-FIX
`b85eaade`（2026-11-06）显式化为 230 条非线性不等式合取（`ineqdata3q1h.hl`
46 record × 5 支，构造序 = `merge_ineq.hl:78-92` record-major/case-minor）；
本骨架 `nliOx3q1h` 的占位主体是**纯证书债**（230 条逐条，无语句级缺口）。
-- NEEDS: ①230 条逐条证书接线；②与注册表侧骨架
`nliOx3q1hIds` 的定义级桥（清单常量代入 + 查表语义，量产接线波）。 -/
theorem nliOx3q1h : ox3q1hP25 := sorry

/-- 中层骨架 2'：ox3q1h 注册表侧（merge_ineq.hl:78-92 清单，n 主 i 次序
230 条，IdLists.lean:131-361）。
资产状态：deferred-compute（230 条逐条证书）+ **退化防线**——§2a 查表
表外回落 `True`，本骨架**不得**经回落分支平凡闭合（IdLists.lean:699
else-True 静默退化警告），须逐条接线后闭合。
-- NEEDS: 230 条逐条 ineq.hl 字面展开 + G4 证书 + 查表扩表。 -/
theorem nliOx3q1hIds : AllCertified ox3q1hIds := sorry

/-! #### 分量 3/6 `main_nonlinear_terminal_v11`（109 条 Main_estimate 标签；
993 条主体） -/

/-- 中层骨架 3：HOL `main_nonlinear_terminal_v11`（terminal.hl:24-44；
LocalAuto1.lean:975 `sorry` 型 opaque def）接口分量本体。
可见盒形锚 = `LocalAnchors.MainNonlinearTerminalV11`（`2 ≤ y1..y3 ≤ 2*h0 ∧
cstab ≤ y4 ≤ 3.915 ∧ y5 = y6 = 2`）；消费链 `JEJTVGB_p16_discharged`（装配层出口）→
`lp_main_estimate`（LocalAuto16.lean:180-195）已就位。
资产状态：**真缺口（语句级）** + deferred-compute（证书级）——155 定义
闭包 B=112/124 为展开式资产。
-- NEEDS: ①terminal.hl 本体按 109 条清单展开（取代 LA1 opaque def）；
②109 条逐条证书（`4717061266` 在库 Cases.C4717061266，补粘合）。 -/
theorem nliMainNonlinearTerminalV11 : main_nonlinear_terminal_v11 := sorry

/-- 中层骨架 3'：Main_estimate 注册表侧（terminal.hl:24-44 清单，109 条，
IdLists.lean:368-477；含 4680581274 delta 族、7550003505 全 5³ 族、
9563139965 d/e/f）。
资产状态：deferred-compute + 退化防线（同 2'：不得经回落分支平凡闭合）。
-- NEEDS: 109 条逐条接线 + 证书；在库 `4717061266` 优先粘合。 -/
theorem nliMainNonlinearTerminalV11Ids : AllCertified mainNonlinearTerminalV11Ids := sorry

/-! #### 分量 4/6 `LpIneqs`（127 条；the_main_statement.hl:29-45） -/

/-- 中层骨架 4：HOL `lp_ineqs` 接口分量的注册表形态 `AllCertified idsLpIneqs`
（`idsLpIneqs = lpIneqsIds`，127 条；`LpIneqProps.lpIneqTable` 把每条 id
展开为 ineq.hl 字面命题）。资产状态：**真实但未证**——127 条全部是 G4
证书级债务（既不是空量化，也不是 `else True` 回落）。
退化防线：**不得**经任何回落分支平凡闭合；本占位只能由 127 条逐条证书
消解。`False` 回落对 LP 域不可达由 `lpIneqs_domain_covered` 真证钉死。
-- NEEDS: 127 条逐条 G4 证书（`nliLpIneqsIds` 仍是同一债务的清单侧形态）。 -/
theorem nliLpIneqs : LpIneqs := sorry

/-- **LP 定义域覆盖（`certLookupDomain` 的 LP 片段）**：`idsLpIneqs` 的每个 id
都命中查表 ⇒ `CertifiedIneqHolds` 的 `False` 回落对本分量不可达。
真证（依赖 `LpIneqProps.lpIneqLookup_isSome_of_mem_lpIneqsIds`，
`#print axioms` = 标准三公理）。 -/
theorem lpIneqs_domain_covered {id : String} (h : id ∈ idsLpIneqs) :
    (lpIneqLookup id).isSome :=
  lpIneqLookup_isSome_of_mem_lpIneqsIds h

/-- 覆盖的语义形态：LP 清单上的 `CertifiedIneqHolds` 就是注册表里那条字面命题。 -/
theorem certifiedIneqHolds_eq_table_of_mem {id : String} (h : id ∈ idsLpIneqs) :
    ∃ q ∈ lpIneqTable, q.1 = id ∧ CertifiedIneqHolds id = q.2 :=
  lpIneqProp_eq_of_mem h

/-- 中层骨架 4'：lp_ineqs 注册表侧（Lp/Tablelp/Lp_aux 标签 + `"6170936724"`
特例、剔除 deprecated_quads，127 条，IdLists.lean:484-611）。
资产状态：混合——在库 G4 证书 `3253650737` / `2570626711` / `5490182221`；
试点案 `3397113841` 的**分量归属已对账（2026-11-06 lp-registry 车道）**：
该记录在 `ineq.hl:2055` 是 `skip { … }`（不是 `add`），故不进
`!Ineq.ineqs`、也就不进 `lp_ineqs`——其 Lp_aux/Tablelp 标签因此不生效；
`lpIneqProp` 只把它保留为 LP 清单外的历史试点键（`certifiedIneqHoldsPilotCase`）。
-- NEEDS: 127 条逐条接线 + 证书；3397113841 归属对账；清单内多数条目归
92 prep 家族重做口径。 -/
theorem nliLpIneqsIds : AllCertified lpIneqsIds := sorry

/-! #### 分量 5/6 `PackIneqDefA`（5 条；YSSKQOY.hl:24-28） -/

/-- 中层骨架 5：HOL `pack_ineq_def_a` 接口分量的当前形态（§2a `:= True`
占位；`fcdjdot`/`textCapstone` 的前提件）。真化 = `packIneqDefAIds` 代入 +
查表接线（同分量 4 形）。
退化防线：**不得**经占位 `True` 平凡闭合。
-- NEEDS: ~~语义真化（`PLACEHOLDER(P6-E)` → 注册表折算）~~ 已兑现 2026-11-15
（nli-triage-w1）：三项组件全部在库真证，本体改为纯接线（见证体注释）。 -/
theorem nliPackIneqDefA : PackIneqDefA :=
  -- 2026-11-15 nli-triage-w1 真闭合（纯接线，零新增公理）：
  -- `packIneqDefAP22 = UKBRPFE_bank ∧ WAZLDCD_bank ∧ BIEFJHU_bank`，三个
  -- 合取项各自的组件均已在库真证（名字见下）：
  --   UKBRPFE_bank = bank_6096597438b ∧ bank_6096597438a（本节 nliRest6096597438b/a）
  --   WAZLDCD_bank（`Kepler.Text.packIneqAWAZLDCD`，PA22PackIneqA:190）
  --   BIEFJHU_bank = bank_1965189142a ∧ bank_1965189142x34（本节 nliRest1965189142a/x34）
  -- 探针 `#print axioms` = [propext, Classical.choice, Quot.sound]。
  ⟨⟨nliRest6096597438b, nliRest6096597438a⟩,
    Kepler.Text.packIneqAWAZLDCD,
    ⟨nliRest1965189142a, nliRest1965189142x34⟩⟩

/-- 中层骨架 5'：pack_ineq_def_a 注册表侧（YSSKQOY.hl:24-28，Flypaper ∩
{UKBRPFE,WAZLDCD,BIEFJHU} ≠ ∅，5 条，IdLists.lean:618-623）。
资产状态：混合——`1965189142 34` 证书在库（Cases.C1965189142x34），其余
deferred-compute。
-- NEEDS: 5 条逐条接线 + 证书；C1965189142x34 补粘合引理。 -/
theorem nliPackIneqDefAIds : AllCertified packIneqDefAIds := sorry

/-! #### 分量 6/6 `KcblrqcIneqDef`（28 条；tame_lemmas-compiled.hl:34-46） -/

/-- 中层骨架 6：HOL `kcblrqc_ineq_def` 接口分量的当前形态（§2a `:= True`
占位；`mqmsmab`/`textCapstone` 的前提件）。真化同分量 5。
退化防线：**不得**经占位 `True` 平凡闭合。
-- NEEDS: 语义真化（无既有 Lean 对应物，新造注册表折算）。 -/
theorem nliKcblrqcIneqDef : KcblrqcIneqDef := sorry

/-- 中层骨架 6'：kcblrqc_ineq_def 注册表侧（tame_lemmas-compiled.hl:34-46，
Flypaper ∩ {KCBLRQC} ∪ extra_ids、剔除 deprecated_quads，28 条，
IdLists.lean:630-658）。
资产状态：混合——`3253650737` / `5490182221` / `2570626711` 三条证书在库，
其余 deferred-compute/残余清单。
-- NEEDS: 28 条逐条接线 + 证书；KCBLRQC 消费链（`mqmsmab` 填实）所需最小
闭合集待定级。 -/
theorem nliKcblrqcIneqDefIds : AllCertified kcblrqcIneqDefIds := sorry

/-- **会师点（自上而下 ↔ 自下而上第一例）**：§2a 查表键 `"3397113841"` 的
非空洞闭合——接口语义自此含一个由 G4 内核证书（`C3397113841_pos`，1504 叶
bb_arb）+ 粘合引理支撑的真条目（`#print axioms` = 标准三公理）。后续
自下而上波逐键扩表后，本形即量产样板。 -/
theorem certifiedIneqHoldsPilotCase : CertifiedIneqHolds "3397113841" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_neg (by decide : ¬ ("3397113841" ∈ lpIneqIds))]
  rw [if_pos rfl]
  exact ineq_3397113841

/-! ### 2d. LP 接口结构化（方向 D，2026-09-21）

HOL 蓝图（tame/linear_programming_results.hl）：`linear_programming_results` 的
证明 = 计算层（`Verify_all.verify_all` 逐图 LP，15+ 小时）产出逐图
`tame_linear_result` 实例 + 纯逻辑桥 `tame_result_lemma`（MESON 一步）。
Lean 镜像同构：唯一新接口 = 逐图证书总库（Phase 3 持久化填实，现 24k/43058；
桥章 formal_lp/hypermap 的 KCBLRQC/BDJYFFB/CRTTXAT 群为填实依赖）；
`linear_programming_results` 本体降级为纯逻辑真推导。 -/

/-- 中层骨架（**T2 展开波 2026-10-08**）：`lpArchiveCertificates` 的具名债点，
签名 = 冻结接口逐字。资产状态：deferred-compute（LP 重跑，等强机器）+
语义桥缺口。旁挂骨架层 = `Kepler.Text.LP.*`（Assembly 零 import 纯旁挂，
无循环）：记录清单数据 `LPIds`（43,078 条终端记录 = root 19,237 + easy
4,403 + hard 19,438，盘点与 STATUS 43,078 口径逐项吻合；infeasible 189）
+ per-record 独立具名叶 43,078 枚（`LPLeaf*`，open sorry，NEEDS 逐叶
deferred-compute）+ 内核真证量化装配 `LPAll`（`lpTerminalBoundAll`
42,889 bound 形 + `lpAllInfeas` 189 infeasible 形，master 清单分治覆盖）。
-- NEEDS: ①42,889 bound 叶逐条以重跑产物（`socert.py --col-major` 形，
PilotCM204880136538 样板）转发闭合 + 189 不可行证书通道定形；
②覆盖桥 = HOL formal_lp（verify_all/lp_certificate 链）的 Lean 移植：
per-record 总量 → 本骨架语句（每图终端树在 Contravening V + iso L
语境下的分支覆盖）。 -/
theorem lpArchiveCertificatesDebt (hlpineq : LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (L : fgraph ℕ),
      L ∈ tameArchiveLists → FanHypermapIsoList V hfan L → ¬Contravening V := by
  sorry

/-- 接口占位：逐图 LP 证书总库（HOL `Verify_all` 的 Lean 形——每张 archive 图
的 `tame_linear_result` 实例；前提 `LpIneqs`/`lp_main_estimate` 对应 HOL 证书
定理的 DISCH 假设）。**T2 展开波（2026-10-08）**：冻结签名一字未动，
证明体由匿名 `sorry` 重接线为具名债点 `lpArchiveCertificatesDebt`
（债务记账粒度自接口级下沉至 per-record 级，见 §3''）。 -/
theorem lpArchiveCertificates (hlpineq : LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (L : fgraph ℕ),
      L ∈ tameArchiveLists → FanHypermapIsoList V hfan L → ¬Contravening V :=
  lpArchiveCertificatesDebt hlpineq hmain

/-- HOL `tame_result_lemma` + `linear_programming_results_th` 最终装配
（纯逻辑部分真证明；债务集中于 `lpArchiveCertificates`）。 -/
theorem linearProgrammingResultsOf (hnl : TheNonlinearInequalities)
    (hcert : ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (L : fgraph ℕ),
      L ∈ tameArchiveLists → FanHypermapIsoList V hfan L → ¬Contravening V) :
    LinearProgrammingResults :=
  fun V hfan ⟨_, _, ⟨L, hLa, hiso⟩⟩ => hcert V hfan L hLa hiso

/-! ## 3. 接口装配层（原三接口冻结 2026-09-19；§2b/2c 的骨架占位为
2026-09-21 方向 A 深挖新增，均计入主定理可达债务图）。
2026-10-08 T1 自上而下第一波：接口 1 `nonlinearInequalities` 已展开为
§2a' 具名骨架件的显式装配（冻结签名不变，单根 sorry 分解为按分量记账的
骨架节点）。 -/

/-- **接口 1 → T1 显式装配（2026-10-08；冻结签名 2026-09-19 一字未动）**。
证明体 = 六分量骨架件（§2a'）逐个引用的显式构造；原单根 `sorry` 由此分解：
sorryAx 仅自 14 枚开放骨架节点流入（1a-1d 切片组、2/2'、3/3'、4/4'、5/5'、
6/6'），分量 1 本体与 §2a 查表会师点为真推导/真叶。
债务归属（原冻结注记，继续有效）：Phase 4 / G4 粘合（P6-E）。消除顺序：
先填六个 ID 清单与 `CertifiedIneqHolds` 语义——**LP 分量已于 2026-11-06
完成**（127 条真命题注册表 + 覆盖定理），其余五分量仍待填；
再逐条闭合证书（自下而上波经 §2a 查表对接）。 -/
theorem nonlinearInequalities : TheNonlinearInequalities :=
  ⟨nliPackNonlinearNonOx3q1h, nliOx3q1h, nliMainNonlinearTerminalV11, nliLpIneqs,
    nliPackIneqDefA, nliKcblrqcIneqDef⟩

/-- 接口 2 → 真推导（2026-09-21 方向 D）：`linear_programming_results` 从
非线性接口的 `LpIneqs` 分量与 `main_nonlinear_terminal_v11`→`lp_main_estimate`
链 + 逐图证书库真推导；剩余债务集中于 `lpArchiveCertificates` 单枚接口
（Phase 3 计算层）。原 P6-D 桥与 P6-C `hypermapOfList` 构造依赖移入
`lpArchiveCertificates` 的填实路径。 -/
theorem linearProgrammingResults (hnl : TheNonlinearInequalities) :
    LinearProgrammingResults :=
  linearProgrammingResultsOf hnl (lpArchiveCertificates hnl.2.2.2.1
    (nonlinear_imp_lp_main_estimate_p16_discharged hnl.2.2.1))

/-- HOL `Good_list_archive.good_list_archive`（HOL 侧由计算求得 archive 每张图
满足 `good_list`）。**已闭合（P6-C，2026-09-19）**：19715 张图（Tri 9 / Quad 1253 /
Pent 16080 / Hex 2373）逐片 `native_decide`（`Kepler/Assembly/GoodListShard*.lean`，
23 分片，DECISIONS.md 2026-08-10 scoped exception + 2026-09-19 P6-C 扩展），
纯内核组合器 `Kepler/Assembly/GoodListAll.lean` 的 `goodListArchiveAll` 收拢。 -/
theorem goodListArchive : AllGoodList tameArchiveLists := goodListArchiveAll

/-! ## 4. 装配定理 -/

/-- **装配定理**：HOL `kepler_conjecture_with_assumptions_and_archive`
（the_kepler_conjecture.hl:69-85）的镜像。

HOL tactic 脚本逐步对应：
- `INTRO_TAC kepler_conjecture_with_assumptions [`tame_archive_lists`];
   DISCH_THEN MATCH_MP_TAC` ↦ `hTC tameArchiveLists`；
- `ASM_REWRITE_TAC[GSYM import_tame_classification_tame]`
  （`import_tame_classification = tame_classification tame_archive_lists`，:46-52）
  ↦ 第一分量由 Phase 2 **已证**定理 `Kepler.Graphs.tame_classification`
  （TameClassification.lean:23-25）给出——`Archive`（RelativeCompleteness.lean:110）
  与 `{y | y ∈ tameArchiveLists}` 定义上相等；
- `ASM_REWRITE_TAC[good_linear_programming_results; GSYM linear_programming_results]`
  ↦ 第二分量拆为 `⟨goodListArchive, hLP⟩`；
- `MP_TAC Good_list_archive.good_list_archive` ↦ 引用已闭合的 `goodListArchive`。 -/
theorem assembly (hNL : TheNonlinearInequalities) (hLP : LinearProgrammingResults)
    (hTC : TextCapstone) : TheKeplerConjecture := by
  refine hTC tameArchiveLists ⟨?_, ⟨goodListArchive, hLP⟩, hNL⟩
  intro g hpg ht
  exact Kepler.Graphs.tame_classification hpg ht

/-- 闭合形态：消费三个接口占位 + 已闭合的 `goodListArchive` 后的主定理。
`#print axioms` 的 sorryAx 清单即全项目债务图（docs/phase6-spine.md §1）。 -/
theorem the_kepler_conjecture_from_interfaces : TheKeplerConjecture :=
  assembly nonlinearInequalities (linearProgrammingResults nonlinearInequalities)
    textCapstone

/-! ## 5. 公理审计 -/

#print axioms assembly
#print axioms contraveningFan
#print axioms the_kepler_conjecture_from_interfaces
#print axioms Kepler.the_kepler_conjecture

end Kepler.Assembly

#print axioms Kepler.Assembly.nliCell3CIHTIUM
#print axioms Kepler.Assembly.nliRestJSPEVYT
