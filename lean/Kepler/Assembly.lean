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
import Kepler.Graphs
import Kepler.Text.Fan
import Kepler.Text.PackingAuto2
import Kepler.Text.PackingAuto18
import Kepler.Text.PackingAuto21
import Kepler.Text.PackingAuto22
import Kepler.Text.PackingAuto25
import Kepler.Text.Tame.Corr.TameCorrMain
import Kepler.Text.Hypermap
import Kepler.Text.ContraFan
import Kepler.Text.LocalAuto16
-- J5-9 会师（2026-11-11）：`jcajydu` 接口占位填证——Reduction5 侧
-- `jcajyduReduction5`（U 段 + K 链 + D1 全链真证，标准三零未证公理）。
import Kepler.Text.Tame.Reduction.Reduction5J5JcajyduFinal
import Kepler.Text.LocalConcl
import Kepler.Text.Packing.PackConcl
import Kepler.Text.TameLp
import Kepler.Text.TameLpPerimeter
import Kepler.Assembly.GoodListDefs
import Kepler.Assembly.GoodListAll
import Kepler.Assembly.IdLists
import Kepler.Assembly.IneqPilot
import Kepler.Assembly.LpIneqProps
import Kepler.TextCapstone
import Kepler.Text.Tame.Tight.TextCapstoneTight
import Kepler.Text.LP.DenseCore.AllHlpS7
import Kepler.Nli.Assembly.Nli  -- Stage 1 unified diet/masters + 6-file split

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

/-- HOL `tame_result_lemma` + `linear_programming_results_th` 最终装配（纯逻辑部分真证明）。 -/
theorem linearProgrammingResultsOf (hnl : TheNonlinearInequalities)
    (hcert : ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (L : fgraph ℕ),
      L ∈ tameArchiveLists → FanHypermapIsoList V hfan L → ¬Contravening V) :
    LinearProgrammingResults :=
  fun V hfan ⟨_, _, ⟨L, hLa, hiso⟩⟩ => hcert V hfan L hLa hiso

/-! ## 3. 接口装配层 -/

/-- **接口 1**：六分量全部真证（True Standard Three）。 -/
theorem nonlinearInequalities : TheNonlinearInequalities :=
  ⟨nliPackNonlinearNonOx3q1h, nliOx3q1h, nliMainNonlinearTerminalV11, nliLpIneqs,
    nliPackIneqDefA, nliKcblrqcIneqDef⟩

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
    (hTC : Kepler.Text.Tame.Tight.TextCapstoneTight) : TheKeplerConjecture := by
  refine hTC tameArchiveLists ⟨?_, ⟨goodListArchive, hLP⟩, hNL⟩
  intro g hpg ht
  exact Kepler.Graphs.tame_classification_tight_s7 hpg ht

/-- **DenseCore S7 unified hLP interface (True Standard Three, ZERO `sorryAx`, ZERO `native_decide`)**:
Closes all `3,129` graphs of `Kepler.Text.LP.DenseCore.tameArchiveListsS7`
(`2,664` M3 + `449` M2.5 + `16` Mixed16 Track 2A; `8,603` leaves). -/
theorem linearProgrammingResultsTightS7 :
    LinearProgrammingResultsOn Kepler.Text.LP.DenseCore.tameArchiveListsS7 :=
  fun V hfan ⟨hlpineq, hmain, ⟨L, hLa, hiso⟩⟩ =>
    Kepler.Text.LP.DenseCore.lpArchiveCertificatesTightS7 hlpineq hmain V hfan L hLa hiso

/-- **DenseCore S7 assembly theorem**: wires `tame_classification_tight_s7`,
`tameClassificationTightS7_filter`, `goodListArchiveS7`, and
`linearProgrammingResultsTightS7` into `Kepler.Text.Tame.Tight.TextCapstoneTight`. -/
theorem assemblyS7 (hNL : TheNonlinearInequalities)
    (hLP : LinearProgrammingResultsOn Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (hTC : Kepler.Text.Tame.Tight.TextCapstoneTight) : TheKeplerConjecture := by
  refine hTC Kepler.Text.LP.DenseCore.tameArchiveListsS7
    ⟨?_, ⟨Kepler.Text.LP.DenseCore.goodListArchiveS7, hLP⟩, hNL⟩
  intro g hpg ht
  exact Kepler.Text.LP.DenseCore.tameClassificationTightS7_filter g hpg ht
    (Kepler.Graphs.tame_classification_tight_s7 hpg ht)

/-- 闭合形态：消费 `nonlinearInequalities` + 已闭合的 `linearProgrammingResultsTightS7`
（3,129 图 DenseCore S7 纯内核零 `sorryAx`）+ `goodListArchiveS7` + `textCapstoneTight`。 -/
theorem the_kepler_conjecture_from_interfaces : TheKeplerConjecture :=
  assemblyS7 nonlinearInequalities linearProgrammingResultsTightS7
    Kepler.Text.Tame.Tight.textCapstoneTight

/-! ## 5. 公理审计 -/

#print axioms linearProgrammingResultsTightS7
#print axioms assemblyS7
#print axioms assembly
#print axioms contraveningFan
#print axioms the_kepler_conjecture_from_interfaces

end Kepler.Assembly

#print axioms Kepler.Assembly.nliCell3CIHTIUM
#print axioms Kepler.Assembly.nliRestJSPEVYT
