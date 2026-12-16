# DELIVERY — `ox-mathlib-free-island-w1`

> 车道 2026-12-05（编排者派发，用户明批「Mathlib-free 岛：试试」）。唯一目标：判定
> Mathlib-free 岛能否把 Ox **独立叶模块**从 14.1–14.4 s 压到 **≤10.5 s**，并给出可落地
> 切法与代价；不判数学、不重写 Mathlib。工作目录 `/tmp/ox-mathlib-free-island-w1/`；
> 快照 `~/c17_backup/lane_snapshots/ox-mathlib-free-island-w1/`。基线 HEAD `e6c232fa3`；
> Lean 4.32.2；单 lean、`nice -n 19`、`/usr/bin/time -l`；无 `lake build` / `auto_gate.sh` /
> 地图仪器；**主仓 tracked 零改动**（`git status` 空）；未动 certtm / TM3 / Mono\* / D / 585。

## §0 判词 — **ISLAND-OK（贴线）**，钉「当前 copy-based 岛 + c00 实例」

- **Mathlib import 地板被整段切掉**：岛模块 `PackedFastDefs.lean`（1,116 行、1.29 MB
  olean）**零 import**，编译 0.69 s；`FastData`（101 行、1.61 MB olean）编译 0.42 s；
  独立叶 `FastLeafC00` **direct-lean real 9.96 s**（RSS 2.38 GB）。
- 同会话 control（lane 跑，同 harness）：landed c00 叶 **14.26 s**（RSS 7.55 GB）。
  岛叶经 `lake env` 包装复跑 6 次 = **10.49 / 10.50 / 10.55 / 10.59 / 10.63 / 10.65 s**
  （中位 10.57，RSS 2.37 GB）。**按生产口径（lake build 直起 lean）= 9.96 s ≤ 10.5 ✓**；
  按上一车道同款 `lake env` 包装口径 = 10.49–10.65，中位 **+0.07 s 贴线**（噪声带 ±0.15）。
- 相对 14.26 s 基线：**−3.6 ~ −4.3 s（−25 ~ −30%）**，RSS 从 7.55 GB 降到 2.37 GB（−69%）。
- **Bridge 已真证**（c00，零 sorry、零 axiom）：`bridge_fast_true`（岛侧 = true）与
  `bridge_fast_true_imp_landed_true`（岛 true ⇒ landed true）均 `#print axioms` =
  **`[propext]`**（标准三子集）；另 `data_same_c00`（449 节点逐字段跨类型相等）内核判真
  = `[propext]`。三项均在 `root/OxIsland/`、13.64–33.70 s 一次性编译。
- **诚实边界**：岛叶是 **checker-only**（Bool 证书），不是生产形 `ValidA` 终端。
  生产叶的 `ValidA` 陈述含 `ℝ`/`SJet`（landed 类型），仍必须 import landed 链（4.1 s
  地板）。生产化需要一条**通用模拟桥**（`岛checker∘翻译 = landed checker`，见 §5，
  估 400–700 行，本车道未写），或接受「岛叶 10 s + 薄终端 ~4.4 s」双模块布局。**岛本身
  不判数学、不改任何 landed 声明**。

## §1 Phase 0（零 Lean）— import 图、Mathlib 分类、最小切

### 1.1 复算方法

自写解析器 `/tmp/.../scripts/graph.py`：只解析 **import 前导**（剥嵌套 `/- -/` 与行注释；
支持 `module` 前导与 `public (meta) import`），BFS 全闭包；`Kepler.*`→`lean/Kepler/**`，
`Mathlib.*`→`.lake/packages/mathlib/Mathlib/**`，`Batteries/Aesop/...`→各包。计数为
**模块数（.lean 文件数）**。

> **与派单数字的差异（勘误）**：派单写 `PackedFuseTight` = 161 项目模块 / 1,054 Mathlib
> 文件；本车道复算 = **156 项目模块 / 3,024 Mathlib 文件**（非 meta import 口径 2,977）。
> 差异在 Mathlib 计数，成因应是解析口径（是否展开 `public/meta import` 的传递闭包）。
> 本车道脚本对 `Mathlib.Tactic.Linarith` 单根闭包给 566、`import Mathlib` 给 8,713（全库
> 8,712 个 .lean），自洽；定性结论（4.1 s 地板由 Mathlib 证明依赖贡献）与派单一致。

| 根 | 项目模块 | Mathlib 文件 |
|---|---:|---:|
| `PackedFuseTight` | 156 | 3,024 |
| `NLI6.Jet6` | 120 | 3,024 |
| `NLI6.Sound` | 125 | 3,024 |
| `PackedArith` | 132 | 3,024 |
| `PackedJet` | 134 | 3,024 |
| `PackedRule` | 135 | 3,024 |
| `PackedRuleX` | 146 | 3,024 |
| `PackedAtanTightNative` | 153 | 3,024 |
| `PackedFusePack` | 154 | 3,024 |
| `QitnpeaTermKit` | 151 | 3,024 |

所有切点闭包都含同一大 Mathlib 集：**所有切点都在同一个 Mathlib 地板之上**（项目模块间
增量 import ≈ 0.1–0.2 s，见 §2）。

### 1.2 Mathlib 文件分类（3,024 文件，按顶层目录）

`Algebra 645 / Data 355 / Topology 330 / Analysis 317 / Tactic 260 / Order 220 /
MeasureTheory 176 / LinearAlgebra 165 / RingTheory 147 / CategoryTheory 109 / GroupTheory 66 /
Basic 48 / Logic 38 / SetTheory 30 / 其余 ≤25`。

**关键区分**：这 3,024 里绝大多数是**外围 Text 锥**（S1Trace→JetTrace→Trace、LeafGenKit/
AlignKit/Gamma4Val/SphereKit 等）拖进来的，不是 checker 自身模块链。checker 链自己的
**直接** Mathlib import 只有 **11 个模块、全部是证明层**：

| Mathlib 模块 | 直接来源（Kepler 文件） | 类别 |
|---|---|---|
| `Tactic.FinCases / Linarith / NormNum / Positivity / Push / Ring` | `Wt0JetKit` | 证明 tactic，类型/def 层不需要 |
| `Algebra.BigOperators.Fin` | `Wt0JetKit`、`PackedAtanNative` | 只用于证明里的 `Finset.sum` 引理 |
| `Algebra.Order.Floor.Ring` | `Wt0JetKit` | 证明（floor/ceil 引理） |
| `Analysis.Real.Sqrt` | `Wt0JetKit` | 证明（`ℝ` sqrt 引理） |
| `Analysis.SpecialFunctions.Trigonometric.ArctanDeriv` | `AtanN` | 证明（`deriv arctan`） |

**类型层判定：零 Mathlib。** `QR`/`QI`/`Jet`/`NNode`/`NLICert` 的字段只有
`Int`/`Nat`/`Fin n →`/`List`（`QR` = `⟨n : Int, d : Nat⟩`，`QI` = 两个 `QR`，
`Jet` = `QI` 三元组），不出现 `ℝ`/`ℚ`/`Finset`/`Set`。`ℝ` 只出现在 `SJet`/`NLCtx`
（soundness 层），`ℚ` 只出现在 `atanCoefQ`/`atanPolyQ`/`atanNLoQ'`/`atanNHiQ'`
（**证明专用**，执行路径不经过）。经验证明：`NullTypes.lean`（类型 + 常量 + 守卫的
逐字副本）零 import 编译 **0.78 s**。

### 1.3 最小切与最小 Mathlib 集

**最小 Mathlib 集 = ∅。** 只含可执行 checker 所需类型 + defs 的模块，除 Lean core
（`Int`/`Nat`/`List`/`Fin`/`Bool`）外**不需要任何 Mathlib 文件**。

去 Mathlib 的改动面（全部机械，无语义改动）：

| 改动 | 量 |
|---|---|
| 复制可执行 def 链（194 个 def/structure，逐字） | **1,116 行**（`PackedFastDefs.lean`） |
| 复制类型层（`QR`/`QI`/`Jet`/`NNode`/`NLICert` + 常量/守卫）+ `roundB` | 含在上行（`roundB` 从 `Wt0RoundKit:34` 一行） |
| 命名空间重定位（`Kepler.OxIsland...`）与显式前缀剥离 | 脚本机械替换 |
| 省略：全部 theorem/lemma、`ℚ` 系数 def、`wfI/wfP/wfJet` 等 Prop-only def、`toQ` 桥 | 0 行（不进岛） |
| 数据复制（c00 pi4 证书） | **101 行**（`FastData.lean`）；`![...]`（Mathlib Fin 向量记法）→ 本地 `fv6 [ ... ]`，数值/顺序不变 |

## §2 Phase 1 — import 曲线（单 lean，`lake env lean`，`/usr/bin/time -l`）

| tag | 内容 | real s | maxRSS |
|---|---|---:|---:|
| `null_Core` | 空文件 | 0.72 | 0.67 GB |
| `null_Types` | **零 import**：类型层逐字副本（`equiv NullTypes.lean`） | **0.78** | 0.67 GB |
| `null_Mathlib` | `import Mathlib` | **4.10** | 5.47 GB |
| `null_Jet6` | `import NLI6.Jet6`（类型层入口） | **4.33** | 5.55 GB |
| `null_Sound` | `import NLI6.Sound` | 4.21 | 5.55 GB |
| `null_PackedArith` | `import PackedArith` | 4.22 | 5.56 GB |
| `null_PackedJet` | `import PackedJet` | 4.23 | 5.56 GB |
| `null_PackedRule` | `import PackedRule` | 4.10 | 5.56 GB |
| `null_PackedRuleX` | `import PackedRuleX` | 4.18 | 5.56 GB |
| `null_PackedAtanTightNative` | `import PackedAtanTightNative` | 4.11 | 5.56 GB |
| `null_PackedFuseTight` | `import PackedFuseTight` | 4.09 | 5.57 GB |
| `null_fastdata_lake` | `import FastData`（岛） | **0.71** | 0.67 GB |

分解：**4.07–4.33 s 地板全部由 Mathlib import 提供**（`import Mathlib` 4.10；只 import
`Jet6` 就 4.33）。项目 checker 模块之间的增量 ≈ 0（4.09–4.23 全在噪声内）。
零 Mathlib 类型层 = 0.78 s ⇒ **地板可整体切掉**。

## §3 Phase 2 — 岛原型与实测

### 3.1 构建（全部机械复制，无一条手写数学）

- `root/OxIsland/PackedFastDefs.lean`（1,116 行，零 import）：194 个 def/structure 逐字
  抽取自 `Wt0JetKit`/`Wt0MatanData`/`NLI6.Jet6`/`NLI6.Sound`（`nthOptG`/`idxGetG`/
  `evalStep` 全文，含 tag 8/9/10/11 分支）/`NLI6.AtanN`/`PackedArith`/`PackedOps`/
  `PackedExt`/`PackedJet`/`PackedJetX`/`PackedRule`/`PackedRuleX`/`PackedAtanNative`/
  `PackedAtanTightNative`/`PackedFusePack`/`PackedFuseTight`/`QitnpeaTermKit` +
  `piV`/`sol0V`（T11Pilot）+ `roundB`。每块带源 `file:line` 注释；抽取器
  `scripts/build_island.py`。
- `root/OxIsland/FastData.lean`（101 行）：c00 pi4 证书（449 节点）逐字复制自
  `ox-leaf-share-pilot-w1/root/OxShareData.lean`（本身逐字来自 `ox-bprime-residual-w1`
  的 `s_fuse_c00` bench）；`c00Lo/Hi/Cq/Wq` 的 `![...]` 改 `fv6 [ ... ]`（数值不变）。
- 语义保真：所有 def body 一字未改；岛 checker 的调用链与 landed 相同
  `pCheckFuseTPS → pFuseNodesTS → pRuleXNT → pRuleXWith → pRuleWith → evalStep`。
  省略的只有证明与证明专用 def（`atanCoefQ/atanPolyQ`、`toQ` 桥、`wfI/wfP/wfJet`）。

### 3.2 实测（c00，449 节点，`decide +kernel`）

| 文件 | 构建 | real s | RSS | 内核输出 |
|---|---|---:|---:|---|
| `PackedFastDefs.lean`（-o olean，零 import） | 一次性 | **0.69** | 0.45 GB | 0 error |
| `FastData.lean`（-o olean） | 一次性 | **0.42** | 0.43 GB | 0 error |
| `FastLeafC00.lean`（direct lean，生产口径） | 每叶 | **9.96** | 2.38 GB | `t_fast_c00: [propext]` |
| `FastLeafC00.lean`（`lake env`，6 次） | 每叶 | **10.49–10.65**（中位 10.57） | 2.37 GB | `[propext]` |
| control landed `OxShareLeafC00`（同会话） | 每叶 | **14.26** | 7.55 GB | `[propext]` |

分解（lake env 口径）：岛 import 地板 0.71 + decide ≈ 9.9 s。landed 14.26 = 4.2 地板
+ data/facts 精化 + decide 10.17；岛把前两项整体消掉，decide 本身略降（环境小）。

## §4 Bridge（c00，真证）

`root/OxIsland/BridgeC00.lean`（import landed `PackedFuseTight` + `QitnpeaTermKit` +
pilot `OxShareData` + 岛 `FastData`，33.70 s 一次性）：

- `bridge_fast_true`：岛 `pCheckFuseTPS I.lit7P (I.wOf I.cert_c00_pi4) I.cert_c00_pi4
  = true` — `decide +kernel`，`#print axioms` = **`[propext]`**。
- `bridge_fast_true_imp_landed_true`：上式 ⇒ landed
  `pCheckFuseTPS lit7P (wOf cert_c00_pi4) cert_c00_pi4 = true` — `decide +kernel`，
  axioms **`[propext]`**。
- `root/OxIsland/DataSameC00.lean`：`data_same_c00` = 岛证书与 landed 证书**逐字段
  相等**（Box/Cq/Wq 四向量 + 449 节点 × {op,a,b,p0..p3,n0,n1,lit 全 jet} 跨类型相等），
  `decide`，axioms **`[propext]`**，13.64 s。

这三条把「同数据 + fast true ⇒ landed true」在 c00 上钉死；**零 sorry / 零 axiom /
零 native_decide**（`propext` ⊂ 标准三）。

## §5 判词钉对象与生产化缺口

判词对象 = **当前 copy-based 岛 + c00 实例 bridge**。不是「全部 107 叶已量产」，也不是
「Mathlib 可从本仓删除」。

1. **岛叶是 checker-only**：生产形终端 `pCheckFuseTPS_validA`（`ValidA`/`SJet`/`ℝ`）
   在 landed 链里；landed 类型无法在零-Mathlib 模块中陈述。生产叶因此仍需 landed import。
2. 生产布局选项（供编排者决策）：
   - **(A) 双模块**：岛叶（10.0 s，2.4 GB）+ 薄终端（import landed 4.2 s + 通用桥应用
     ≈ 0.2 s）。每叶 CPU ≈ 14.4 s（与现状持平），**wall ≈ 10–10.5 s（两模块可并行）**，
     终端模块 RSS 仍 ~7.6 GB。
   - **(B) 单模块**：现状 14.26 s，无收益。
   - **(C) 通用模拟桥**：证 `I.pCheckFuseTPS∘翻译 = pCheckFuseTPS`（及 wOf/lit7P 的
     交换），一次性。估算：翻译函数 60 行 + ~45 个 def 的交换引理 ~250–400 行 +
     `pRuleXNT/pFuseNodesTS/evalStep` 归纳 ~150–250 行 ⇒ **400–700 行**；本车道按
     450 行止损线未写。没有它，薄终端无法把岛真值搬回 landed 真值（除非重新 decide
     10 s）。
3. 岛叶 itself 的 10.5 s 线：direct 9.96 ✓；`lake env` 包装中位 10.57（+0.07 噪声带）。
   decide ≈ 9.9 s 是剩余地板的主项，已不是 import 问题（checker 算法问题，本车道不判）。

## §6 纪律与信任

- 零 `axiom`/`sorry`/`admit`/`native_decide`（岛源、叶、bridge、data-same 全 grep 0 命中；
  `#print axioms` 均 `[propext]`）。
- 未改任何 landed 声明/定义；主仓 `git status` 空；只向 `/tmp` 写 olean（§7 清单）。
- 资源：全程 ≤1 lean（M-05 占 2，guard `n≤2` 放行，`logs/guard.log` 无等待记录）；
  峰值 RSS 9.6 GB（bridge，含 landed 链）< 24 GB；pressure 1。
- 无 `lake build` / `auto_gate.sh` / 地图仪器；无超时设置。

## §7 交付物（快照 `~/c17_backup/lane_snapshots/ox-mathlib-free-island-w1/`）

```
DELIVERY.md  Evidence.md  SHA256SUMS
root/OxIsland/{PackedFastDefs.lean, FastData.lean, FastLeafC00.lean, BridgeC00.lean, DataSameC00.lean}
root/null/{NullCore,NullMathlib,NullJet6,NullSound,NullPackedArith,NullPackedJet,NullPackedRule,
           NullPackedRuleX,NullPackedAtanTightNative,NullPackedFuseTight,NullTypes,NullFastData}.lean
root/scripts/{graph.py, extract.py, build_island.py, build_data.py, run_one.sh}
logs/*.out *.err *.time  (原始命令输出与 /usr/bin/time -l)
```

oleans（只在 `/tmp/ox-mathlib-free-island-w1/out/`，**未写主池**）：
`PackedFastDefs.olean`(1,291,320 B) `FastData.olean`(1,611,344) `FastLeafC00.olean`(7,736)
`BridgeC00.olean`(11,240) `DataSameC00.olean`(124,136)。
