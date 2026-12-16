# DELIVERY — notame7 整棵死子树剪枝路线离线普查（P0）

车道 `notame7-census-w1`（用户 2026-11-20 批「批p0」）。工单 =
`strategy/trust585-pruned-kernelization-20261120.md` §3（路线数学）+ §7 P0 + §5（停机闸）。
工作区 `/tmp/notame7-census-w1/`，产物本目录。

**纪律对账**：零 Lean 编译（连一个 `#check` 都没跑）；主仓零改动
（`git status` 干净，本车道未写主仓任何路径）；零 certtm；普查纯 CPU
单进程 `nice -n 19`；检索一律 `~/.kimi-code/bin/rg`；`.lake` 只读（未触碰）。

**诚实账声明**：每条判词带出处或证据等级标签：
[exact] = 全量枚举实测（非抽样）；[sampled] = 抽样实测；
[constructed] = 构造探针种群；[SRC] = 源码/文档直读；UNRESOLVED = 未测。
所有 Python 时间均**不是** Lean 时间（工单明令：不把 python 时间当 Lean 时间）。

---

## 0. 结论行（§5 判读，先给裁决）

| 量 | Tri 五根 [exact] | Pent 中根 idx=100 [exact] | §5 闸要求 |
|---|---:|---:|---:|
| notame7 命中率（按 pops） | **40.4%**（126,365/312,757） | **48.98%**（57,857/118,123） | — |
| 剪枝因子（pops/剪枝后 pops） | **1.68×**（312,757→186,392） | **1.96×**（118,123→60,266） | 20–30×（复合） |

**裁决：不升级 P1/P2，如实判停。** notame7 剪枝的实测收益（Tri 1.68× /
Pent 1.96×）距离 §5 的 20–30× 复合闸差一个数量级；即使按 §5 表的
最乐观 per-pop 档（42–61 ms）折算，剪枝后仍 ≈ **13,021–18,990 核时**
（21,875–31,903 / 1.68）——farm 级结论不变。缺口（~10–18×）若要补齐，
只能靠每 pop 成本优化（§4 杠杆：enumTab 缓存、反射检查器重设计）——
那是**独立未测项**，不是 notame7 路线的贡献，且按 §5 原文两条同时不满足
（剪枝不足 20–30× ∧ 成本未进 ≤2 ms/pop 档）即应停止全量计划。

但 P0 的两个**方法学结论仍然成立**（对任何后续重启有用）：
1. **剪枝 soundness 实证侧全绿**：五根 Tri + Pent idx=100 的原 walk vs
   剪枝 walk 终图集**逐根完全相等**（501 + 65 张，零缺失零多余）——
   与库内 `inv_notame`/`untame_notame`/`filterout_untame_succs'` 模板
   （GeneratorProps.lean:758-879, 968-999）所支撑的 P1 通用定理完全自洽。
2. **死因 100% 单桶**：全部 184,222 个命中都是 C 款（is_tame13a，
   squanderLowerBound ≥ 15410），命中时 lb 落在 [15410, ~30761]
   （≈1–2× 目标）。机制：lb 沿生成步单调上升（`next_plane0_incr_squander_lb`），
   预算耗尽发生在树的中后段（Tri 命中集中深度 13–20 / 树深 21；
   Pent 集中 9–14 / 树深 18）——**预算边界穿过时树的大部分已经生成**，
   这就是剪枝弱（1.68–1.96× 而非 10×+）的机制性原因。

---

## 1. 任务 1：notame7 的 Python 逐字移植 + 保真验证（效度瓶颈）

### 1.1 移植方法 [SRC]

- 谓词链全部从 **Lean 本体**逐字转写（`notame7_port.py`，每函数带
  `文件:行号` 引注）：`notame7` = `!(tame10ub && tame11b && is_tame13a)`
  （Generator.lean:154）；分量 `tame10ub`（Tame.lean:137）、`tame11b`
  （Tame.lean:144-145）、`is_tame13a`（Generator.lean:148）→
  `squanderLowerBound`（Generator.lean:144-145）→ `faceSquanderLowerBound`
  （Generator.lean:15-16）+ `ExcessNotAt`（Generator.lean:137-141）→
  `ExcessTable`/`ExcessAt`/`excessAtType`（Generator.lean:41-44, 35-37,
  26-32，**Nat 截断减法保留**）→ `deleteAround`/`removeKeyList`
  （Generator.lean:48-53；ListAux.lean:68-74，`removeKey = filter` 全删语义）
  → `squanderVertex`/`squanderFace` 常量表（Tame.lean:27-43, 46-51）→
  图原语（Graph.lean:60-143）。
- 三方同形确认 [SRC]：AFP `Generator.thy:89-90` 与 Lean `Generator.lean:154`
  与仓内既有 Python 镜像 `pipeline/graphs/enumerate.py:425-426` 三处
  `notame7 ≡ ¬(tame10ub ∧ tame11b ∧ is_tame13a)` 逐字一致。
- `ExcessNotAtRec` 按纯递归实现 = Lean 燃料形（fuel = len+1 恒足，
  因递归调用总是先摘表头、deleteAround 只会缩短尾表——Generator.lean:56-58,
  69-73；等价性由仓内 `ExcessNotAtRec_cons` :121-134 背书）。

### 1.2 验证锚结果（validate_port.py，62 s，VERDICT=PASS）[exact]

| 锚 | 内容 | 结果 |
|---|---|---|
| ① 语义锚（notame7 ⇒ ¬tame 的反向抽样） | **全部归档 tame 图**：TriData 9 / QuadData 1253 / PentData 16080 / HexData 2373（ArchiveData，19,715 张，fgraph→Graph 忠实转换：纯成员关系重建 faceListAt，notame7 各分量对顺序不敏感） | **零命中** ✓ |
| ①（续） | **Tri 五根原 walk 全部 501 个终图**（is_tame 终图；真公理另断言全过 checkFinal 桶+iso = archive-tame） | **零命中** ✓（远超 N≥20 要求） |
| ② 反向抽（构造 untame 终图） | 强制终图化（全部面置 final）的 walk 节点种群 2,006 个 [constructed]；untame 判定独立走全量可执行 tame 检查 `E.tame` | 全部 untame（E.tame=false）；**1,969/2,006 命中 notame7（98.2%）**；37 个不命中全部是 nv<13 浅图（tame10 违例）。**方向注记**：untame ⇒ notame7 并非仓内定理（`untame_notame` :852-879 是单向的），浅图不命中是预期数学而非移植缺陷；硬不变量 **fires ∧ tame = 0 零违例** ✓ |
| ③ 仓内 notame7 地面事实对照 | `rg` 全仓 [SRC]：只有 def（Generator.lean:153-154）与定理陈述（GeneratorProps.lean:758-879），**无具体图地面事实**（无 `example : notame7 <literal> = …`） | 无可对照项，如实记录 |
| ④ 双实现交叉 | 本移植（从 Lean 转写）vs `enumerate.py:notame7`（AFP 镜像，独立来源）在**上述全部图**上逐图比对 | **0 分歧** ✓（后续 Tri/Pent 普查逐节点再核，累计 >50 万节点零分歧） |

Tri 根 3/4 顺带发现：**根本身 notame7 = true（死根）**——这就是 research-w1
实测「tri_shard_3/4 闭包 = 1 pop、子代 = 0」的原因：frontier 处预算已超。

---

## 2. 任务 2：Tri 五根普查（census_tri.py，290 s，零红旗）[exact]

p 参数 = 0；根字面量逐字取自 `CertData/TriTop.lean`（同 research-w1 探针）。

| 根 | pops | 命中 | 命中率 | 剪枝后 pops | finals 原=剪 | 剪枝因子 |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 175,767 | 72,182 | 41.07% | 103,585 | 151 = 151 ✓ | 1.70× |
| 1 | 90,242 | 34,998 | 38.78% | 55,244 | 300 = 300 ✓ | 1.63× |
| 2 | 46,746 | 19,185 | 41.04% | 27,561 | 50 = 50 ✓ | 1.70× |
| 3 | 1 | 0（死根） | — | 1 | 0 = 0 ✓ | — |
| 4 | 1 | 0（死根） | — | 1 | 0 = 0 ✓ | — |
| **合计** | **312,757** | **126,365** | **40.40%** | **186,392** | **501 全等** | **1.68×** |

- **AFP 对账**：五根闭包 pops 与 research-w1 探针及 AFP `ArchStat.thy:69`
  Tri 计数逐位吻合（312,757 + seed 1 + top 6 = 312,764）[exact]。
- **dedup = no-dedup 逐根复验**：去重 BFS 节点数 = 无去重 worklist pop 数
  （公理 loop 语义）——research-w1 的 Tri 验证独立复现，零红旗。
- **finals 双口径全等**：原 walk vs 剪枝 walk（`next_tame_pruned` 语义：
  生成时按 `!notame7` 过滤子图）终图集逐根**完全一致**——剪枝 soundness
  的实证侧检验通过 [exact]。
- **live ≡ pruned 逐根相等**（103,585=103,585 等）：原 walk 中非命中节点数
  恰等于剪枝 walk 的 pops——`inv_notame` 单调性（命中节点的全部后裔必命中，
  GeneratorProps.lean:758-841）的实证体现 [exact]。
- **死因分布**：126,365/126,365 全部 C 款（is_tame13a，lb ≥ 15410）；
  A/B 款（tame10ub/tame11b）在 walk 结点上**结构性不可能触发**——
  `generatePolygonTame` 已在生成侧过滤 `notame`（= ¬tame10ub ∨ ¬tame11b，
  Generator.lean:151,161），`next_tame` 又对 final 子代过滤 `is_tame`
  （含 is_tame13a，TameEnum.lean:12-17）[SRC+exact 互证]。
- **命中深度分布**：集中在深度 13–20（树深 21）；lb 超额十分位
  [15410, 17569, 17959, 21347, 21425, 22659, 25208, 28986, 29513, 29903, 30693]。
- Python 计时（≠Lean）：root0 next_tame 0.135 ms/pop、notame7 0.051 ms/pop。

---

## 3. 任务 3：中等 Pent 根外推（census_pent.py）[exact + sampled]

### 3.1 选档依据（如实）

- AFP `ArchStat.thy:59-72` **只有类级计数**（Pent 1,401,437,009 pops /
  301,560 finals），无 per-root 数据 [SRC 实查]——无法按工单首选的
  ArchStat per-root 计数选档，改用实证探针。
- 波 1（11 根等距抽样，cap 80k 节点/100 s）+ 波 2（30 根细扫，
  cap 900k/45 s）[sampled]：闭包规模**极偏**——完整收口根从 1 到
  ~16.5k pops 不等；巨根（如 idx=0）在 cap 内不收口（>334,243 pops，
  单层爆 cap）——如实排除。
- 选定 **idx=100**：118,123 pops 完整收口，最接近类均值
  （1.4e9/7,263 ≈ 193k）的完整可测根，全普查流程 33 s（≪1 h 档）。
- 解析器保真：PentTop.lean:1536+ 的 7,263 根 Lean 字面量逐行解析
  （0.8 s），随机 50 根双实现零分歧；根级扫描全程 7,263 根双实现零分歧。

### 3.2 根级扫描（7,263 根全扫）[exact]

**343/7,263（4.72%）死根**（root notame7=true，全部 C 款）。
解读边界（如实）：585 条公理陈述的是**未剪枝**闭包；死根信息只惠及
「未来替换证明」的内核重放侧（死根 shard 的剪枝闭包 = 根本身，1 pop）。
死根 shard 的未剪枝闭包规模合计**未测** [UNRESOLVED]，故 4.72% 不能
直接折算成总量收益。另注：343 死根若走 tri_shard_3/4 式快速减项通道
（先真证 notame7(root) ⇒ 闭包平凡），是**零 Lean 副作用的逐 shard 小件**，
留给编排者另行定夺（本车道未动任何 shard）。

### 3.3 idx=100 全量普查 [exact]

| 量 | 值 |
|---|---:|
| pops（dedup = no-dedup，dup_ratio 0.0，双语义都收口） | 118,123 |
| 命中 / 命中率 | 57,857 / **48.98%**（全 C 款） |
| finals（原 = 剪枝，逐位相等） | 65 = 65 ✓（finals_hit=0） |
| 剪枝后 pops / 剪枝因子 | 60,266 / **1.96×** |
| 深度 | 树深 18；命中集中 9–14 |
| 命中时 lb 十分位 | [15557 … 30761]（1–2× 目标） |
| Python 计时（≠Lean） | next_tame 0.083 ms/pop、notame7 0.020 ms/pop |

**外推判读**：Pent 中根命中率（49%）高于 Tri（40%），剪枝因子 1.96×
vs 1.68×——同档改善，**同一机制（预算单调耗尽于中后段）**，量级不变。
波 1/2 抽样的完整根命中率带 0.22–0.64（小根噪声大），大根稳定 0.39–0.49
[sampled]。结论：**Tri 结论可外推到 Pent，且 Pent 略优但不改量级**；
Quad/Hex 未测（工单未派），机制相同（同一生成器同一预算单调性），
无理由预期数量级跃变 [UNRESOLVED as 预测，非实测]。

---

## 4. §5 停机闸判读（复核原文口径）

按 §5：复合收益 = 剪枝比例 × 每 pop 优化空间，对照 §5 表；
不足 20–30× 且成本仍高于 ~2 ms/pop → 停止扩张。

- 剪枝比例实测：Tri 1.68×、Pent 中根 1.96× [exact]。
- 复合算术（EST，沿 §5 表口径）：42–61 ms/pop 档 → 剪枝后 ≈
  **13,021–18,990 核时**（Tri 因子）/ **11,162–16,277 核时**（Pent 因子）——
  仍 farm 级。若仅靠剪枝达 20–30×，需命中率 ≥95–97%（实测 40–49%）。
- 每 pop 优化（§4.1 enumTab、§4.3 分批/反射检查器）是**独立杠杆、未实测**，
  不属于本工单的 notame7 路线；即便未来与 1.7–2× 剪枝叠乘，主导项也
  必须是 per-pop 侧的 10–18×，其可行性须另走定标（P1-S0 式实测）。
- **结论：判停。** notame7 剪枝路线单独不改变全量决策；保留
  trust585-research-w1 的「tri 5 件 GO（585→580）+ 580 NO-GO/翻案条件」
  总判定不动。死根侧的 343+2 个「1 pop 快速件」候选与 finals 全等的
  soundness 实证，是本次仅有的增量正资产。

---

## 5. 局限与未做项（诚实账）

1. Python 时间不是 Lean 时间（已逐处标注）；命中过滤本身有成本
   （python 侧 ≈ next_tame 的 15–38%），内核侧重放会同步增加每子代一次
   squanderLowerBound 计算——P2 若重启需把这项计价，本报告未折算。
2. Quad / Hex 类未测（工单只派 Tri 五根 + 一个 Pent 根）；外推为机制论证
   非实测 [UNRESOLVED as 预测]。
3. Pent 死根 shard 的未剪枝闭包规模合计未测 [UNRESOLVED]。
4. 构造 untame 种群（锚②）为 force-finalize 探针种群，非仓内既有数据
   [constructed]；inv 对该种群按「结构保持的标志翻转」假设成立，
   未逐图核 inv（仓内定理的 inv 假设由 pipeline 血统背书）。
5. mega 根（如 idx=0 >334k 不收口）未全量普查——选档记录在案。
6. 本车道未跑任何 `#print axioms`（零 Lean）；未把任何离线结果记作
   已减公理——585 基座一根未动。

## 6. 产物索引

| 件 | 位置（本目录） |
|---|---|
| Lean 逐字移植（带 file:line 引注） | `notame7_port.py` |
| 移植保真验证（锚①②③④） | `validate_port.py` + `logs/validate.json` + `logs/validate.log` |
| Tri 五根普查 | `census_tri.py` + `logs/census_tri.json` + `logs/census_tri_stdout.log` |
| Pent 解析/根扫/探针/普查 | `census_pent.py` + `logs/pent_root_scan.json` + `logs/pent_probes.json` + `logs/pent_census.json` + `logs/pent_{scan,probe,select2,census}_stdout.log` |
| 证据指针汇编 | `Evidence.md` |

（无 `patch.diff`：本车道零主仓改动，无 diff 可交。）
