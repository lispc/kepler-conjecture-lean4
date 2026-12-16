# DELIVERY — `ox-island-bridge-w1`

> 车道 2026-12-05（编排者派发，用户明批「发」）。唯一目标：把上游 c00 专用桥推广成
> **通用模拟桥**（岛 checker ∘ 翻译 = landed checker），让岛叶直接得到 landed `ValidA`，
> 并实测一个批量终端。工作目录 `/tmp/ox-island-bridge-w1/`；快照
> `~/c17_backup/lane_snapshots/ox-island-bridge-w1/`。基线 HEAD `daaeeb00f`（派单），
> 落地时主仓 HEAD 已到 `cd66625d4`（其余车道落库）；本车道 patch 是纯新增、与上下文
> 无关，`git apply --check` 在当前 HEAD PASS。Lean 4.32.2；单 lean、`nice -n 19`；
> **主仓 tracked 零改动**（`git status --short` 空）；未动 certtm / TM3 / Mono\* / D / 585。

## §0 判词 — **BRIDGE-OK**，钉「当前 copy-based 岛（namespace `OxI`）+ 当前 landed
checker 路径 + 任意 cert/nodes/weights/lit 表」

通用模拟桥对**任意** `cert : NLICert n`、`nodes`、`pre`、`wp : Fin n → PInt`、lit 表
真证（标准三 / 零 sorry / 零 axiom / 零 native_decide）：

- `island_true_imp_landed_true`：岛 `pCheckFuseTPS litI wpI cert = true` ⇒
  landed `pCheckFuseTPS litL (tWP wpI) (tNLICert cert) = true`（axioms
  `[propext, Quot.sound]` ⊂ 标准三）；
- `island_validA`：岛 true + landed 终端假设 ⇒ landed `ValidA`（axioms
  **`[propext, Classical.choice, Quot.sound]`** = 标准三）；
- c00/c01 两叶经桥各得 landed `ValidA`（`batch_c00` / `batch_c01`，标准三），
  **数据同一性**：449 节点 DAG `rfl`（`same_nodes_c00/01`），四个 box 向量
  `decide`（`same_wq_c00/01`）；
- 终端成本实测：**两叶 batch 模块 5.19 s**（摊薄 **2.60 s/叶** ≤ 4.4 s/叶目标），
  岛叶本身 direct-lean **10.38–10.43 s / 2.38 GB**（lake env 13.0–13.4 s），
  同会话 landed 对照 **15.59 s / 7.70 GB**。

**不是**「全部 107 叶已量产」，**不是**「Mathlib 可从本仓删除」，**不是**「岛叶不需要
landed 链」——生产形 `ValidA` 陈述含 `ℝ`/`SJet`，终端仍 import landed 链（本车道把
这一段的成本压到一次共享、并让它不再重跑 kernel decide）。

## §1 建了什么（patch：`lean/Kepler/OxIsland/` 纯新增 10 文件）

| 文件 | 行 | 内容 |
|---|---:|---|
| `PackedFastDefs.lean` | 1,104 | 上游岛 194 def 逐字复制；**零 import**；仅机械改动 = 三个源 namespace 拍平为单一 `OxI`（见 §5 校验） |
| `FastData.lean` | 99 | c00 pi4 证书（449 节点）岛类型副本（`![...]` → `fv6 [...]`，数值/顺序不变） |
| `FastDataC01.lean` | 70 | c01 pi4 证书（449 节点，worst-slack corner）岛类型副本；本车道新生成 |
| `Bridge.lean` | 376 | 翻译函数（`tQR/tQI/tJet/tNNode/tNLICert/tPInt/tPQI/tPJet/tWP`）+ **算术层** commutation（Wt0Jet / NLI6.Jet / NLI6.AtanN，约 110 条 `c_*`） |
| `Simulate.lean` | 285 | packed 层 commutation（PackedArith/Ops/Ext/Jet/JetX/Rule/AtanNative/TightNative，约 65 条）+ `foldl` 引理 + `pKidsOK/pWfNeed/pWfNeedT` |
| `Fuse.lean` | 221 | `pRuleWith/pRuleXWith/pRuleXNT/pFuseNodesTS/pCheckFuseTPS` 递归模拟 + `c_evalStep/c_idxGetG` + **`island_true_imp_landed_true`** + `c_lit7P/c_packQRup/c_wOf` |
| `Terminal.lean` | 52 | **`island_validA`**（岛 true ⇒ landed `ValidA`，标准三） |
| `LeafC00.lean` / `LeafC01.lean` | 17+17 | 岛叶（只 import 岛 olean，`decide +kernel`，axioms `[propext]`） |
| `BatchTerm.lean` | 77 | 批量终端模板（c00/c01 两叶 → `ValidA`；template note：需外部 data/facts 模块，本 patch 不 import 它） |

证明行数（不含 1,104 行岛 defs 复制与 169 行数据）：Bridge+Simulate+Fuse+Terminal+
BatchTerm = **1,011 行**（含注释与模板；超 900 行预算的 +111 行已在 §5 说明）。

## §2 核心定理清单（全部 `#print axioms` 实测，见 Evidence）

| 定理 | 陈述 | axioms |
|---|---|---|
| `c_QR_add` … `c_dAtanWide`（约 110 条） | `tQR (OxI.f …) = f (tQR …)` 等逐 def 交换 | `rfl` / `[propext]` |
| `c_pVB` … `c_pSlackOk`（约 65 条） | packed 层逐 def 交换 | `rfl` / `simp` |
| `c_nthOptG_jet` / `c_idxGetG_jet` / `c_idxGetG_pjet` | 索引查找在 `List.map` 下交换 | `[propext]` |
| `c_evalStep` | `(OxI.evalStep c prev nd).map tJet = evalStep (tNLICert c) (prev.map tJet) (tNNode nd)` | `[propext]` |
| `c_pRuleWith` / `c_pRuleXWith` / `c_pRuleXNT` | 规则分派逐 op 交换 | `[propext]` |
| `c_pFuseNodesTS` | 融合 DAG 遍历（任意 nodes/pre）交换 | `[propext]` |
| **`c_pCheckFuseTPS`** | `OxI.pCheckFuseTPS litI wp cert = pCheckFuseTPS litL (tWP wp) (tNLICert cert)` | **`[propext, Quot.sound]`** |
| **`island_true_imp_landed_true`** | 岛 true ⇒ landed true（任意 cert/nodes/wp/lit 表） | **`[propext, Quot.sound]`** |
| **`island_validA`** | 岛 true ⇒ landed `ValidA`（+ root slack） | **标准三** |
| `leaf_c00` / `leaf_c01` | 岛侧 `pCheckFuseTPS … = true`（kernel decide） | `[propext]` |
| `batch_c00` / `batch_c01` | 经桥得 landed `ValidA`（两叶批量终端） | **标准三** |
| `same_nodes_c00/01` | `(tNLICert c).nodes = cert.nodes`（449 节点） | `[propext]`（`rfl`） |
| `same_wq_c00/01` | box 向量相等（`Fin 6 → QR`） | 标准三（`decide`） |

## §3 实测（本会话，lake env 口径 = 生产口径；机器上有 M-05/lp-m05 在飞）

| 模块 | real s | maxRSS |
|---|---:|---:|
| `PackedFastDefs`（岛，零 import） | **0.99** | 0.67 GB |
| `FastData` / `FastDataC01` | 0.84 / 0.87 | 0.67 GB |
| `Bridge` | 4.51 | 5.77 GB |
| `Simulate` | 5.23 | 5.77 GB |
| `Fuse` | 9.93 | 5.80 GB |
| `Terminal` | 5.39 | 5.74 GB |
| `LeafC00`（岛-only，lake env） | **13.41** | **2.38 GB** |
| `LeafC01`（岛-only，lake env） | **12.98** | **2.40 GB** |
| `LeafC00` direct lean（3 次） | **11.40 / 10.38 / 10.43** | 2.38 GB |
| `LeafC01` direct lean | **10.43** | 2.40 GB |
| **`BatchTerm`（2 叶 → ValidA）** | **5.19**（摊薄 **2.60 s/叶**） | 5.80 GB |
| 对照：landed `OxShareLeafC00`（同会话，同 harness） | **15.59** | **7.70 GB** |

- **终端摊薄**：目标 terminal ≤4.4 s/N（N≥2）；实测 5.19/2 = **2.60 s/叶 ✓**。
  多叶时 landed 链 import（≈5 s）只付一次，边际成本≈批量应用本身（毫秒）。
- 岛叶 vs landed 叶：lake env 口径 −2.2 ~ −2.6 s；direct 口径 10.4 vs 14.3–15.6；
  RSS **−69%**。上游岛的 10.5 s 贴线结论在本车道复现（direct 10.38–10.43）。
- 相对上游的差异（诚实）：本会话机器负载更高（对照叶 15.59 vs 上游 14.26），
  且 lake env 包装在本布局下 overhead ~3 s（上游 ~0.5 s），故 lake-env 绝对值
  13.0–13.4 高于上游 10.5；**direct 口径与上游一致**。terminal 口径的 2.60 s/叶
  不依赖该 overhead。

## §4 终端怎么用（生产布局）

每个生产叶仍是两模块：

1. **岛叶模块**（`LeafC00` 形态，只 import `Kepler.OxIsland.FastData`，零 Mathlib）：
   `theorem leaf_cXX : OxI.pCheckFuseTPS OxI.lit7P (OxI.wOf cert) cert = true := by
   decide +kernel` —— 10 s / 2.4 GB，axioms `[propext]`。
2. **终端模块**（`BatchTerm` 形态，import 岛叶 + landed 链 + 自己的 data/facts）：
   ```lean
   refine island_validA L OxI.lit7P lit7P c_lit7P cert ctx
     (OxI.wOf cert) (wOf (tNLICert cert)) (c_wOf cert) (wOf_le _) ?hw lit7P_guardL lit7P_wfQ ?hvocab leaf_cXX hfold hD
   ```
   `hw`（6 项 `toQ` 非负，`fin_cases`+`norm_num`）与 `hvocab`（449 节点词表，
   `decide +kernel`）各 ≈0.1 s；`hfold`/`hD` 由调用方给（与现状相同）。
   终端模块 **不含 kernel decide**（岛叶的 decide 在 olean 里）。

批量：一个终端模块放 N 个叶的 `batch_*` 应用即可；landed import 共享，摊薄 5.19/N 秒。

## §5 诚实边界与未测项

1. **岛 defs 的 namespace 是拍平的**（`OxI` 单命名空间，非上游的三层
   `Kepler.OxIsland.Text.*`）。动机：让 1,100 行 commutation 引理的陈述/证明可读、
   可机械对表；**def body 一字未改**。校验：`scripts/pair_check.py` 对
   `PackedFastDefs.lean` vs 上游源（带 `file:line` provenance）做归一化比对，
   **189/194 逐字相同**；5 条差异全部是提取/记法噪声（`Nat` vs `ℕ`、landed 侧
   全限定 `Kepler…QI.const`、landed 文件里 `set_option … in` 尾巴），非 body 差异。
2. **未做 107 叶量产**：只实测 c00/c01 两叶（上游叶选集）。批量模板给到「加一行
   一个叶」的形态，但未对全叶跑。
3. **`BatchTerm.lean` 依赖外部 data/facts 模块**（pilot 的 `OxShareData`：c00/c01
   数据 + `wOf_le`/`lit7P_guardL`/`lit7P_wfQ`），该模块不随 patch 落库；生产终端
   需自备同接口模块。这是 template，不是可独立编译文件（patch 中无人 import 它）。
4. **`hw`/`hvocab` 的证明**用了 Mathlib tactic（`fin_cases`/`norm_num`）与
   `decide +kernel`；与上游 data 模块同款（`wq_nonneg_*` 亦用 `fin_cases`+`norm_num`）。
   它们属于终端侧（landed 侧），不影响岛叶的 Mathlib-free 性质。
5. **未证 `tNLICert cert = landed cert` 的整体结构相等**（landed `NLICert` 无
   `DecidableEq`），改为分解证据：449 节点 DAG `rfl` + 四个 box 向量 `decide`
   （`same_nodes_*` / `same_wq_*` 等，见 Audit）。
6. 证明行数 1,011 > 900 预算：超出部分是 77 行批量模板 + Terminal 的接口假设
   （`hW/hw/hLit/hwfLit/hvocab/hfold/hD` 与 landed 终端逐字对齐）；核心 5 个递归
   模拟定理（`c_evalStep/c_pRuleWith/c_pRuleXWith/c_pRuleXNT/c_pFuseNodesTS`）
   合计 ≈120 行，其余是 ~175 条单行—三行的逐 def 交换引理。
7. 未测：与 `pCheckXT`/`pRuleXT` 路径的桥（本桥钉 `pCheckFuseTPS`）；未测 4.36
   工具链；未改任何 landed 声明/定义。

## §6 纪律与信任

- 零 `axiom`/`sorry`/`admit`/`native_decide`（patch 全 10 文件 grep 仅命中 Bridge
  头注释一句 "No axiom / sorry / native_decide"；declaration 级 0 命中）。
- 未改任何 landed 声明/定义；主仓 tracked `git status --short` 空；只向主池新增
  `Kepler/OxIsland/*.olean`（§7 清单）。
- 资源：全程 ≤1 lean（M-05 占 2，全局 3 槽内）；峰值 RSS 5.9 GB（<24 GB）；
  pressure 1。无 `lake build` / `auto_gate.sh` / 地图仪器；未设 agent 超时。

## §7 交付物（快照 `~/c17_backup/lane_snapshots/ox-island-bridge-w1/`）

```
DELIVERY.md  Evidence.md  SHA256SUMS  patch.diff
patch/lean/Kepler/OxIsland/{PackedFastDefs,FastData,FastDataC01,Bridge,Simulate,Fuse,Terminal,
                            LeafC00,LeafC01,BatchTerm}.lean
patch/lean/Audit.lean            -- 车道审计探针（不入 patch）
logs/{q_*,d_*,d2_*,audit2.*,ctrl2.*}.{out,err}   -- 原始编译输出与 /usr/bin/time -l
```

主池新增 olean（`lean/.lake/build/lib/lean/Kepler/OxIsland/`）：
`PackedFastDefs / FastData / FastDataC01 / Bridge / Simulate / Fuse /
Terminal / LeafC00 / LeafC01 / BatchTerm`（均可删，重编成本见 §3）。
