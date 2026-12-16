# DELIVERY — LA1 registry `*_concl` root triage (read-only)

**结论（一段话）。** `LocalAuto1.lean` 的 `*_concl` registry 共 **97** 条
(90 `theorem` + 7 `def : Prop`)，其中 **79 条 theorem 仍是裸 `sorry`**（体一律
`:= by sorry`，无部分证明）；但**这 79 条里只有 6 条真正位于锥的上游** ——
`TUAPYYU/WGDHPPI/WKZZEEH/PWEIWBZ/VASYYAU/YEBWJNG`，它们的 LA25 波次 donor
是裸转发回 registry sorry（`LocalAuto25.lean:2251/1798/2396/2537/2549/2561`）。
其余 73 条的 `LocalConcl.<X>_discharged` 绑定指向**独立的波次 donor**
（`<X>_pNN`），donor 体从不引用 registry 根；因此 LA32/LA26/LA20 车道把根归因
到 `LocalAuto1.*_concl` 属于**误判**：`JCYFMRP_concl`、`RRCWNSJ_concl`、
`JLXFDMJ_concl`、`TFITSKC_concl` 在 `LocalAuto1.lean` 之外**零代码引用**，真正
的债主是 `JCYFMRP_p27`（LA27:495）、`RRCWNSJ_p26`（LA26:829）、
`TFITSKC_p27`（LA27:331）。按「孪生是否干净」二分：**B 类 50 条**（twin =
`[propext, choice, Quot.sound]`，零新数学）、**A 类 29 条**（twin 含
`sorryAx`）；B 类中 **9 条**存在 import 闭包缺口（donor 不在消费方波次闭包
内），其余 41 条连缺口都没有、是纯死重。所以 TOP-1 应是一条**机械的
B 类 import 边车道**（8 条无环边 + 1 个 `OdxlstcBridge` 式桥模块，0 行数学），
TOP-2 才是 `VASYYAU.hl` 的 LA1+LA21 根簇。

## 根集合基数

| 口径 | 数量 |
|---|---|
| `*_concl` 声明总数 | 97 |
| 其中 `theorem` | 90 |
| 仍 `sorry` 的 `theorem *_concl`（**根集合**） | **79** |
| 无 sorry（7 个 Prop `def` + 11 条已证） | 18 |
| 有 `_discharged` 孪生 | 79 / 79 |
| 孪生干净（B 类） | **50** |
| 孪生带 `sorryAx`（A 类） | **29** |
| 孪生 donor 不在某消费方 import 闭包内 | **17**（B 9 / A 8） |
| A 类中 donor 就是 registry 自身（LA25 循环） | **6** |
| `BLOCKED`（无 HOL 证明块，仅 appendix 语句） | **3**（`HFNXPZA`/`EFLYGAU`/`BJTDWPS`） |
| `DEFHOLE` | **0** |

## 与 `general_482_deformation_p21` 的关系

**同源，且是它的下游。** `VASYYAU.hl` 在 6 处调用 `Cuxvzoz.CUXVZOZ`
（`:309, :1403, :1511, :1974, :2231, :2297`），全部落在
`WKZZEEH`/`PWEIWBZ`/`VASYYAU` 的证明块内。Lean 侧 `CUXVZOZ_p21`
（LA21:1203）由 `general_482_deformation_p21`（LA21:1178，HOL
`CUXVZOZ.hl:3649`，640 行）在 LA21:1219 / :1243 实例化得到，而后者仍
`sorry`（`LocalConcl.lean:4721` 亦注明「debt flows」）。因此
`VASYYAU/PWEIWBZ/WKZZEEH/YEBWJNG` 四条**必须**并入「LA1+LA21 根簇」，
而 `TUAPYYU`（HOL 无 mnt11）与 `WGDHPPI`（HOL 无 mnt11 且极短）可先独立做；
注意 `TUAPYYU` 的 HOL 证明依赖 `Jotswix.NEHXMWH`/`BZQNDMN`，Lein 侧
`NEHXMWH_p23`/`BZQNDMN_p23` 实测带 `sorryAx`，所以也不是零依赖。

另需用户裁决：这 4 条的 Lean registry 形**没有** `main_nonlinear_terminal_v11`
前提，而 HOL 证明**需要**它（SF-63/67/68 是加前提的先例）。

## 与 LA20 / LA16 的关系

- **LA20**：`SCS_6M1_IMP_SCS_6T1`（LA20:1627）的 NEEDS 注释点名
  `RRCWNSJ_concl`/`JCYFMRP_concl`/`JLXFDMJ_concl`，但这三条在 LA20 的闭包里
  只是**同名注释**；LA20 实际消费的是 `RRCWNSJ_discharged` 等，其 donor
  `RRCWNSJ_p26`（LA26）自带 sorry。故 LA20 的真根在 LA26/LA27，不在 LA1。
  `LKGRQUI` 是 LA20 唯一有干净 donor 的（`LKGRQUI_p27`，LA27），但
  **LA27 已 import LA20**，直接加边成环 → 需桥模块。
- **LA16**：消费 LA32/LA33/LA29 的箭头链。`ARDBZYE`/`FYSSVEV`/`NWDGKXH`/
  `YOBIMPP`/`MIQMCSN`/`HIJQAHA` 是 A 类（donor 自身 dirty，加 import 边无用）；
  `AUEAHEH`/`VQFYMZY`/`BNAWVNH`/`RAWZDIB`/`MFKLVDK`/`RYPDIXT` 是 B 类
  （donor `_p33` 干净），只差 `LocalAuto16 → LocalAuto33` 一条**无环**边。

## 交付物

| 文件 | 内容 |
|---|---|
| `ROOTS.tsv` | 79 行 × 14 列（任务要求 9 列 + A/B 类 + donor 模块 + HOL 行数 + 直接/间接锥） |
| `RANKED.md` | 排名、A/B 二分、同源判定、TOP-2 车道建议与验收 |
| `EVIDENCE.md` | 全部 grep 原文、`#print axioms` 原文、BFS 闭包、`#check` 探针、HOL 锚点 |
| `DELIVERY.md` | 本文件 |

## 只读合规

主仓 tracked 零改动；仓内无新增未跟踪文件（`git status --porcelain` 全程为空
或仅显示他车道的 staged 项，现为空）。未运行任何 `lake` 子命令，未触碰
`lean/.lake/`，未写其它车道 scratch。所有探针均为单进程串行 standalone
`lean`，`LEAN_PATH` 取自 `/tmp/lfainteg/asm_check/leanpath.txt`（只读）。

## HEAD 漂移说明（重要）

开工时 HEAD = `45c6d93c`（任务给定），收工时 HEAD = `8635c297`（他车道提交）。
已核验：`git diff --stat 45c6d93c..HEAD` 触及的 Lean 文件**只有**
`lean/Kepler/Text/PackingAuto22.lean`，以及 `DECISIONS.md`/`docs/*` 归档；
`LocalAuto1.lean`、`LocalConcl.lean`、全部 `LocalAuto*.lean`、
`LocalBridge.lean`、`OdxlstcBridge.lean`、`docs/e2e-reachability-map.tsv`、
`lean/scripts/local/` **零改动**。因此本次全部结论在 `45c6d93c` 与
`8635c297` 上逐字等价；且所有 donor 均不位于 `PackingAuto22`，无影响。
