# DELIVERY — lane BF：PA2 `RVFXZBU2_concl`（2026-10-23）

**结论：路线 B 交付（SF 提案草案）；路线 A 经核实不可行。主仓 PA2 零改动、PA24 零改动。**
**实测收益超出预期：换接后 PA24 `REUHADY1` 不止"少一跳"，而是转全净（标准三）。**

## 0. 一句话

交付 `pa24-rvfxzbu2-prefix.patch`（单文件 PA24，+47/−20）：新增 private 真证
`p24_rvfxzbu2_prefix`（AJRIPQN + PA11 LEPJBDJ 串联，标准三），并把
`p24_edgeX_of_leaf23`（k∈{2,3} 臂）内对 PA2 `RVFXZBU2_concl`（sorry 桩）的唯一活消费
（PA24:4688）换接到该件。净版克隆验证：可贴、可编、`p24_edgeX_of_leaf23` 与
`REUHADY1` 均转 `[propext, Classical.choice, Quot.sound]`。

## 1. 路线 A 判不可行（任务书"先核实"项的结论，含勘误）

1. **架构性成环实证**：PA2 import 闭包 = Polytope / Fan / PackingJGXZYGW /
   Statement / Mathlib（PA2:109-113）。PA10:59、PA14:57、PA17:1、PA24:131 均
   import PA2——所需证明件全部在 PA2 下游，PA2 永不可达。
2. **DEP_MAP 第 24 行前提勘误（随本波入档）**：该行称 "`RVFXZBU2_concl` =
   PA10 RVFXZBU 的 `_concl` 推论形"。实测不成立：HOL `RVFXZBU`（RVFXZBU.hl，
   HL 33-198）是"**置换 ⟹ 胞不变**"方向；`RVFXZBU2_concl`（pack_concl.hl:145-147）
   是反方向**刚性命题**（非零测同指标胞重合 ⟹ 存在置换）。二者互不推出。
   即便解除成环让 PA2 import PA10，PA10 件（`RVFXZBU`/`LEFT_ACTION_LIST_PROPERTIES`）
   也不构成缺口主体——刚性方向的最少件 = PA17 `AJRIPQN`（正测度同指标胞重合 ⟹
   胞相等；HL AJRIPQN.hl:89-1048 五阶段覆盖装配，PA17:683-939）+ PA11 `LEPJBDJ`
   （胞的 V 点 = 首段顶点集；HL LEPJBDJ.hl，PA11:858）。前者结构上位于 PA2 下游。
3. **HOL 侧无证明体**：本地 reference（= flyspeck/flyspeck 全量）中
   `RVFXZBU2_concl` 只在 pack_concl.hl:145 有语句绑定；全 reference grep 无任何
   HL 文件证明或消费它（leaf_cell/marchal3/TSKAJXY1/OXLZLEZ3/AJRIPQN 消费的是
   反方向 `Rvfxzbu.RVFXZBU`）。Web 检索同空。
4. **PA2 本地同族件全为 sorried 桩**：RVFXZBU1_concl（:5486）、SLTSTLO2_concl
   （:5474）、LEPJBDJ_concl（:5515）；i=0/1 情形另需 Voronoi 根唯一性理论
   （GLTVHUM/TIWWFYQ 级）。路线 A 实为"在最底层模块从定义层重建 Marchal 覆盖
   理论"，与 DEP_MAP 的"(b)机械 60-120 行"定级不符。

## 2. 冻结陈述一致性核答（依据 1，含"只记录不修"项）

- **逐前提一致 ✓**：Lean 冻结形（PA2:5494-5500）与 HOL（pack_concl.hl:145-147）
  前提逐项对应（saturated / packing / barV×2 / ¬NULLSET(同指标胞 ∩) / 结论
  `?p. permutes ∧ vl = left_action_list p ul`），无误植、无前提形差。
- **编码差异一处，只记录不修（SF 通道备查）**：Lean `permutes`（PA2:165）= 弱
  按点形 `∀x, x ∈ s ↔ p x ∈ s`；HOL = complement-fixing。本件结论是 ∃p 形，
  式弱化使存在量词更易满足 ⟹ Lean 陈述弱于 HOL（**不变假**），与同族
  RVFXZBU3_concl 的 ENCODING-FIX 注记（PA2:5508-5513，反向补 hfix）相容，
  无需 SF 修正提案。
- **"R3 类 SF-20"（PA24:4559）读解**：指该消费点的记账方式——把 PA2 sorry 桩
  按 R3 污染类（LEFT_ACTION_LIST_PROPERTIES → PA10.RVFXZBU / PA14.QZKSYKG1
  家族）shim 逐件入账（SF-20 的 inherited-taint 记账惯例），非陈述缺陷指控。

## 3. Route B shim 的语义边界（诚实记账）

- `p24_rvfxzbu2_prefix` 只闭合**消费面实际使用的首段集合形**：
  `1 ≤ k ≤ 4 → ¬nullSet (mcell k V ul ∩ mcell k V vl) →
  setOfList (truncateSimplex (k-1) ul) = setOfList (truncateSimplex (k-1) vl)`。
  证明 = `AJRIPQN`（体相等）+ `LEPJBDJ`（V 点抽取）串联，约 20 行。
- PA2 的 `RVFXZBU2_concl` sorry 桩**原位不动**（冻结陈述不删不改）。其唯一活
  代码消费点经本 patch 移除后，PA20/PA24 链不再经过它；PackingConcl:388
  `RVFXZBU2_concl_discharged`（孪生）是另一条独立链，不在本波范围、未触。
- patch 后 `p24_setOfList_trunc_leftAction`（十三发波 kit 件 3）零消费，按
  "既有行不动"保留；后续清理波可议（已记 VALIDATION §5）。

## 4. 交付物清单（本目录）

| 文件 | 说明 |
| --- | --- |
| `pa24-rvfxzbu2-prefix.patch` | SF 提案草案补丁（`git apply` 可贴，净版克隆验证） |
| `VALIDATION.md` | 全量验证日志（基线/换接/净版复核/纪律扫描/零改动核验） |
| `APPLY.md` | 应用处方（LANE_FILES / GATE_ROOTS / THM） |
| `MD5SUMS` | 全部哈希 |
| `PROGRESS.md` | 波次进度记录 |

## 5. 风险与后续

- 本 patch 属**换接既有非 sorry 行**（闸 rule 2 拒直接改），必须走 SF 裁决应用；
  建议闸参数：`SF_ITEM=47`（RVFXZBU2 消费换接），审计对象 `Kepler.Text.PackingAuto24`，
  验收 = PA24 `lake build` 零新错 + `#print axioms Kepler.Text.REUHADY1` = 标准三。
- PA2 `RVFXZBU2_concl` 桩在换接应用后变为"零活消费 sorried 桩"（与 GRUTOTI1_concl
  同类沉睡态）；其冻结全形是否另行立项（或按 DEP_MAP 勘误改判级），留编排者裁决。
- PA24 文件级 bare sorry 计数不受本 patch 影响（PA24 本就 0 tactic sorry；
  换接只改依赖边，不新增不删除 sorry）。
