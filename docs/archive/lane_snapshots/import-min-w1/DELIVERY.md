# DELIVERY — lane `import-min-w1`

> 工单：用户问「不要 import mathlib，import 些更小的东西行吗？」——测 Tsk 4.36
> 编译时间的 import 固定费能否用更小的 import 集替换，收益多少、blast radius 多大。
> 工具链 Lean **4.36.0**（`611c117bfa`）/ Mathlib **`fc4f59e577fe`**（Batteries
> `b4b25a38` 同 rev）。主仓 HEAD `a88dadbf`。**不落库、不 push、主仓 0 改动。**

## 0. 结论（TL;DR）

1. **可以。** `Kepler.Interval.Basic:81` 的 `import Mathlib`（8,712-module 闭包）
   可替换为 **4 行 closure-minimal prelude**（等价的显式列表 25 行），闭包
   **2,586 modules（−70%）**，空模块 floor **3.52 s / 5.77 GB → 1.70 s / 2.77 GB**
   （**−1.83 s / −52%**，同机交错 3 对，极稳）。
2. **Tsk 闭包全链编译通过**：`Basic, Div, Ball, Sqrt, Trans, Expr, Cert, CertTM`
   + `Cases/TskXLLIPLSAtan1Base` + 真实叶 `TskXLLIPLSAtan1PLeaf410`
   + `PointTMFG`（Design P 检查器，787 行）**12/12 rc=0、0 error**（lite 岛）。
   叶的 `#print axioms`：`check= [propext]`、`pos = [propext, Classical.choice,
   Quot.sound]`（标准三、0 sorryAx）；`#print` 陈述与 base 变体**逐字节相同**。
2b. **共享库核验证**：非 Tsk 的 Interval 支持模块 `CertDisj, CertBool, PosTree,
   CertGD, CertG, CertMixed, HullTreeC, CertTMDiv2, MonoCorner, MonoTree` 与真实
   shard 家族 `C1117202051/{Base,Shard1..5}` **16/16 rc=0、0 error**（lite 岛）。
   `Tools.FillParams` 在 **base 与 lite 都失败**（`String.trim` 不存在，4.36 的
   `Init` 已无此定义）⇒ **主仓 4.36 的既有缺陷，与 import 改动无关**。
2c. **4 行 closure-minimal prelude 单独全量验证**（`island-min4`）：12/12 rc=0、
   0 error；叶 axioms 与 25 行版逐字节相同；prelude floor 1.68 s（同 1.66–1.72）。
3. **真实叶级 A/B（同机交错 2 对）**：28.02/27.93 s → **26.06/26.22 s**
   （**−1.71 ~ −1.96 s/叶**）；RSS **10.34/10.36 GB → 7.35 GB（−3.0 GB）**。
   `PointTMFG` A/B：4.58/4.64 → 2.75/2.78 s（−1.83/−1.86 s）。
4. **投影**：6,612 叶 × 1.84 s ≈ **3.38 CPU·h**；Design P 14.57 h → **≈11.2 h
   （−23%）**；M1 P3 口径（6,412 叶 × 29 s = 51.6 h）→ **≈48.2 h（−6.6%）**。
   附带：叶 RSS 7.35 GB ⇒ **3 槽并发可行**（3×7.35 = 22.05 GB ≤ 24 GB 硬闸；
   现 10.34 GB 只能 2 槽）。
5. **Blast radius**：`Basic` 可达 **7,990** 模块（Tsk 家族 6,816 + 非 Tsk 1,174）。
   非 Tsk 侧只经 **15 条边界 import** 进入 Interval 栈；Interval.Cases 的 753 个
   非 Tsk 模块只经 **21 个 `*.Base`**。共享库核 **18 个可用模块**全部在本车道
   验证（Tsk 链 8 + 共享库 10；第 19 个 `Tools.FillParams` 是 4.36 既有缺陷，
   base/lite 同错）；最坏情况 umbrella 回退 ≤46 文件，**不需要动 50+ 共享模块**。
   建议落库前对 753 个 Cases 做一次 census（或按 `*.Base` 21 个加回 `import Mathlib`）。
6. 未落库；`patch.diff` 为**草案**（`a/lean/... b/lean/...`，`git apply --check`
   在 HEAD 上 PASS，仅 check 未应用）。

## 1. 环境勘误（重要，影响所有 4.36 探针）

主仓 `lean/.lake` 的**外层 package oleans 已被剥离**：`batteries` 只剩 1 个
olean（`OpenPrivate`），`Qq/aesop/proofwidgets/importGraph/LeanSearchClient/
plausible/Cli` 全为 0。⇒ 任何从源码 `import Mathlib`（或 `import
Kepler.Interval.Basic`）的探针都会报
`Batteries.olean ... does not exist`。**read-only 规避**：LEAN_PATH 用 Mathlib
自带的同 rev 嵌套包构建（`lean/.lake/packages/mathlib/.lake/packages/*/.lake/
build/lib/lean`，187+14+132+16+38+4+13 oleans），顺序放在外层包之前。本车道
未写 `.lake`（`find lean/.lake -newermt "-2 hours"` 为空）。
复现路径存于 lane 快照根目录的 `leanpath.txt`（含 nested package 顺序）。

## 2. 基线（4.36 island，同一 LEAN_PATH，热态）

| 探针 | wall s | user | sys | RSS GB |
|---|---:|---:|---:|---:|
| empty | 0.17 | 0.08 | 0.08 | 0.40 |
| `import Mathlib` | 3.18–3.23 | 1.45–1.49 | 1.68–1.77 | 5.77 |
| `import Kepler.Interval.Basic` | 3.19 | 1.45 | 1.73 | 5.77 |
| `import Mathlib.Tactic` | 1.65 | 0.87 | 0.77 | 2.98 |
| `import Mathlib.Data.Real.Basic` | 0.86 | 0.49 | 0.36 | 1.47 |
| **prelude（25 条显式列表）** | **1.68–1.72** | 0.85–0.88 | 0.79–0.83 | **2.77** |

## 3. Phase 1 原型（lane-local，主仓零改动）

- 新增 `Kepler/Interval/TskPrelude.lean`（候选 import 集；`CANDIDATES.md`）。
- 车道副本 `Basic.lean` 仅改 1 行：`import Mathlib` → `import Kepler.Interval.TskPrelude`；
  其余 11 个闭包模块与主仓源**逐字节相同**（sha256 核对；`PointTMFG` 主仓不存在，
  取自 `tsk-opt-b-realize-w1` 快照）。
- 缺失符号逐轮迭代：
  - **轮 1**（Trans，5 error）：缺 `Real.hasSum_sin` / `Real.hasSum_cos`
    （Trans:257/393）、`Real.hasSum_arctan`（Trans:306）
    ⇒ 加 `Mathlib.Analysis.SpecialFunctions.Trigonometric.Series` 与
    `Mathlib.Analysis.SpecialFunctions.Complex.Arctan`。
  - **轮 2**：全闭包 12/12 rc=0、0 error，无新 warning（与 base warning 集逐条相同）。
- 关键发现：候选 25 条的**传递闭包 = 2,586 modules**；其中 **4 条模块的闭包与之
  完全相同**（`Artanh`、`Complex.Arctan`、`Trigonometric.Series`、`Real.Pi.Bounds`）
  ⇒ closure-minimal 列表 = 4 行（见 `CANDIDATES.md` §3b，min4 岛单独验证）。

## 4. 测量（4.36 island，同机；A/B 为交错串行 1 lean）

### 4.1 floor（空体 import 探针，3 对交错）

| 对 | base (`import Mathlib`) | lite (`TskPrelude`) | Δ wall | Δ RSS |
|---|---:|---:|---:|---:|
| 1 | 3.50 s / 5.77 GB | 1.70 s / 2.77 GB | −1.80 | −3.00 |
| 2 | 3.51 / 5.77 | 1.70 / 2.77 | −1.81 | −3.00 |
| 3 | 3.56 / 5.77 | 1.70 / 2.77 | −1.86 | −3.00 |

### 4.2 真实叶 `TskXLLIPLSAtan1PLeaf410`（`decide +kernel`，2 对交错）

| 对 | base | lite | Δ |
|---|---:|---:|---:|
| 1 | 28.02 s / user 25.65 / sys 2.45 / 10.34 GB | 26.06 / 24.84 / 1.31 / 7.35 GB | **−1.96 s / −3.0 GB** |
| 2 | 27.93 / 25.68 / 2.34 / 10.36 GB | 26.22 / 24.98 / 1.31 / 7.35 GB | **−1.71 s / −3.0 GB** |

### 4.3 `PointTMFG`（Design P 检查器，2 对交错）

| 对 | base | lite | Δ |
|---|---:|---:|---:|
| 1 | 4.58 s / 5.91 GB | 2.75 s / 2.90 GB | −1.83 s / −3.01 GB |
| 2 | 4.64 / 5.91 | 2.78 / 2.90 | −1.86 / −3.01 |

### 4.4 全闭包逐模块（lite vs base 全量重编，供参考；非交错，受背景负载影响）

| 模块 | base s | lite s | Δ | base GB | lite GB |
|---|---:|---:|---:|---:|---:|
| Basic | 3.83 | 1.84 | −1.99 | 5.84 | 2.84 |
| Div | 4.09 | 2.12 | −1.97 | 5.87 | 2.86 |
| Ball | 4.01 | 1.88 | −2.13 | 5.84 | 2.83 |
| Sqrt | 4.08 | 1.83 | −2.25 | 5.82 | 2.81 |
| Trans | 10.36 | 8.35 | −2.01 | 6.09 | 3.10 |
| Expr | 4.13 | 2.32 | −1.81 | 5.91 | 2.90 |
| Cert | 3.56 | 1.77 | −1.79 | 5.82 | 2.81 |
| CertTM | 11.49 | 9.80 | −1.69 | 6.41 | 3.39 |
| TskXLLIPLSAtan1Base | 5.82 | 4.14 | −1.68 | 6.00 | 2.99 |
| Leaf410 | 28.27 | 27.52 | −0.75 | 10.34 | 7.36 |
| PointTMFG | 4.49 | 2.88 | −1.61 | 5.91 | 2.90 |

> 说明：4.4 的全量重编两次不在同一时间窗口（背景有另一车道重件），叶的 Δ 被
> 负载噪声压到 0.75 s；**以 §4.2 的交错 A/B（−1.71 ~ −1.96 s）为准**。

### 4.5 4 行 closure-minimal prelude（`island-min4`，全量重编）

| 模块 | wall s | RSS GB | rc / err |
|---|---:|---:|---|
| TskPrelude(4) | 1.68 | 2.77 | 0 / 0 |
| Basic | 1.96 | 2.83 | 0 / 0 |
| Div | 2.27 | 2.86 | 0 / 0 |
| Ball | 1.85 | 2.83 | 0 / 0 |
| Sqrt | 1.88 | 2.81 | 0 / 0 |
| Trans | 8.52 | 3.09 | 0 / 0 |
| Expr | 2.31 | 2.90 | 0 / 0 |
| Cert | 1.69 | 2.82 | 0 / 0 |
| CertTM | 9.69 | 3.37 | 0 / 0 |
| TskXLLIPLSAtan1Base | 4.01 | 2.99 | 0 / 0 |
| Leaf410 | 26.58 | 7.37 | 0 / 0 |
| PointTMFG | 2.88 | 2.91 | 0 / 0 |

叶与 PointTMFG 的 `#print`/`#print axioms` 输出与 25 行版 **逐字节相同**
（`logs/ST_leaf_min4.out`、`logs/ST_pt_min4.out`）。

### 4.6 共享库 / 非 Tsk shard 家族（lite）

`CertDisj, CertBool, PosTree, CertGD, CertG, CertMixed, HullTreeC, CertTMDiv2,
MonoCorner, MonoTree` + `C1117202051/{Base,Shard1..5}`：**16/16 rc=0、0 error**，
wall 1.7–8.6 s，RSS 2.8–3.0 GB（`logs/build-extra.log`）。

### 4.7 既有缺陷（与改动无关）：`Tools.FillParams`

`Kepler/Interval/Tools/FillParams.lean:438` 用 `ln.trim`，4.36 的
`Init.Data.String` 无 `String.trim`（`#check String.trim` 在 `import Mathlib`
下也 unknown）。**base 与 lite 同错**（`logs/base-FillParams.out` /
`logs/extra-FillParams.out`）⇒ 4.36 迁移遗留，需独立修复（如
`String.trimAscii`/手写 trim）；4 个引用它的 `Cases/*/Base` 不在本改动验证面。

## 5. Phase 2：投影与 blast radius

### 5.1 CPU·h 投影

- 单叶 Δ（交错 A/B 均值）≈ **1.84 s**；floor Δ = 1.80–1.86 s。
- **6,612 叶** × 1.84 s = 12,166 s ≈ **3.38 CPU·h**。
- Design P 投影 **14.57 h → ≈11.2 h（−23.2%）**；M1 P3 口径 51.6 h（6,412 叶 ×
  29 s）→ ≈48.2 h（−6.6%）。
- 若只按 floor 差（1.80 s）保守算：6,612 × 1.80 = 11,902 s = **3.31 CPU·h**。
- 整个 Tsk 族（6,819 模块）每模块付一次 floor：6,819 × 1.83 s ≈ **3.47 CPU·h**。

### 5.2 内存/槽位（可能比 CPU 更大）

- 叶 RSS **10.34–10.36 → 7.35 GB**（−3.0 GB，−29%）。
- 24 GB 硬闸下：现状 10.3 GB ⇒ 2 槽（20.7 GB）；lite 7.35 GB ⇒ **3 槽
  （22.05 GB）**。若 3 槽成立，6,612 叶的墙钟吞吐可再提 ~1.5×（需 3 槽 pilot
  验证 CPU/内存实际行为，本车道未测并发）。

### 5.3 Blast radius（源码 import 图，HEAD `a88dadbf`）

| 集合 | 数量 | 说明 |
|---|---:|---|
| `reach(Kepler.Interval.Basic)` | **7,990** | 改 Basic 一行的影响面 |
| — TskXLLIPLS 家族 | 6,816 | 共享本车道验证的 12 模块链 |
| — Interval.Cases 非 Tsk | 753 | 经 **21 个 `*.Base`** + 共享库 |
| — Text | 310 | 唯一边界：`Kepler.Text.Gamma4Val → Kepler.Interval.Trans`（1 条） |
| — Nli | 89 | 12 个直接入口模块 |
| — Interval 非 Cases | 18 | 17 库模块 + `Tools.FillParams`（+ Basic 自身） |
| — Assembly / Final | 3 | 2 Assembly + 1 Final，4 条直接 Case import |
| **非 Interval → Interval 边界 import** | **15 条** | 2 Assembly + 12 Nli + 1 Text |

**结论**：共享库核 18 个可用 Interval 非 Cases 模块在本车道用 lite 全部编译验证
（`Basic..CertTM` 8 + `CertBool/CertDisj/CertG/CertGD/CertMixed/CertTMDiv2/
HullTreeC/MonoCorner/MonoTree/PosTree` 10）；第 19 个 `Tools.FillParams` 在
**base 与 lite 都编译失败**（`String.trim` 在 4.36 不存在）⇒ 既有缺陷、不计入
本改动的 blast radius（BLOCKED，独立工单）。剩余风险集中在 753 个非 Tsk Cases
（生成器同款 `(by decide)` 树，已抽 `C1117202051` 家族 6 模块全过）与 15 条边界
入口。最坏情况 umbrella 回退（给 `*.Base` 21 + 入口 15 + 库 10 加回
`import Mathlib`）≤ **46 个文件**，仍低于工单 50 文件止损线；**不需要全仓改**。

### 5.3b 「只改 Tsk 闭包 import」可行吗？

**不可单独成立**：每个 Tsk 叶 `import Cases.TskXLLIPLSAtan1Base + Interval.CertTM`，
而 `CertTM → Cert → Expr → Trans → {Div, Ball} → Basic` 全是共享模块。要么改
`Basic`（1 行，影响 7,990），要么把 8 个共享模块复制成 Tsk 私有链——但同一份
FQN 在 `Kepler.lean`/`Final` 根面会与 umbrella 版冲突，不可行。因此**落库形态
必然是「Basic 换 lite + 局部 umbrella 回退」**；本车道已把该形态的全部共享库核
（18 模块）与 Tsk 链（含真实叶 + PointTMFG）验证完。

**必须保留 umbrella 的候选**（仅在需要额外 Mathlib 面时）：`Tools.FillParams`
（已 pre-broken，另案）、其 4 个 `Cases/*/Base` 消费者、`Text.Gamma4Val`
（310 个 Text 的唯一入口）、12 个 Nli 入口、2 个 Assembly 入口；共 ≤19 个
回退点。当前实测只有 FillParams 需要（且它 base 同错）。

### 5.4 落库建议（未来，不本车道执行）

1. 主改动只有 2 个文件：新增 `Kepler/Interval/TskPrelude.lean`（4 或 25 行）+
   `Basic.lean` 改 1 行（`patch.diff`）。
2. 落库前先跑一次 753 个非 Tsk Cases 的 census（或直接给 21 个 `*.Base` 加
   `import Mathlib` 回退，成本可忽略）。
3. 15 条边界入口（Text.Gamma4Val / 12 Nli / 2 Assembly）按需加 `import Mathlib`。
4. 不碰信任面：import 不是公理；陈述/定义零改动；叶 axioms 已对拍标准三。

## 6. 限制 / 未闭合

- **只验证了 1 个真实叶**（410）与 1 个 Design P 检查器（PointTMFG）；6,612 叶
  的其余叶共享同一 `TskXLLIPLSAtan1Base + CertTM + decide` 形状，但未逐叶编译。
- 非 Tsk Cases 只抽了 `C1117202051` 家族（5 shard）与共享库 10 模块；
  Hull/Mono 家族未抽。
- 3 槽并发未实测（RSS 算术上可行）。
- 外层 `.lake` 包 oleans 剥离是本机环境问题，与改动无关；复现必须用 nested 路径。
- 4 行 closure-minimal 依赖 Mathlib 的传递 import 结构（`Pi.Bounds` 间接拉入
  `Linarith`/`Real.Basic` 等）；25 行显式列表更稳健，floor 相同。建议落库用
  25 行（或二者都留，min4 仅作 closure 证据）。

## 7. 交付物

`DELIVERY.md` / `GATE.md` / `PLAN.md` / `CANDIDATES.md` / `patch.diff`（草案）/
`results.tsv`（103 行实测台帐）/ `leanpath.txt` / `islands-manifest.txt`（60 个 olean
的字节+sha256）/ `logs/`（231 件逐编译 `.out`/`.time` + 构建日志）/ `scripts/`
（bench/build_island/build_extra/ab/repeat/mkprobes）/ `probes/`（42 个探针源码）/
`src/lite`（25 行版源副本，仅 Basic 1 行不同）/ `src/min4`（4 行版）/ `SHA256SUMS`
（347 件全 OK，0 symlink）。
