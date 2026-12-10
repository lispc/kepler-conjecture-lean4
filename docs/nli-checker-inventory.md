# NLI Checker 引擎总账与「黄金 4 件套」规范

> **LIVE** — 确立于 2026-12-10（实测 `6388e29d0` 后的 0 重编清淤基线）。
> 配套算法选型决策树见 [`nli-algorithm-playbook.md`](nli-algorithm-playbook.md)；实时债务计数以 [`priority-queue.md`](priority-queue.md) 为准。

---

## 1. 一句话架构政策（防再长第 8 代分叉）

1. **新 NLI 债一律只用「黄金 4 件套」（`ACTIVE`）**——禁止再在 `Kepler/Text/TaylorCert/` 或 `Kepler/Text/TaylorSecond/` 下派生 `K3`、`K2TX`、`S2`、`PackedRuleX3` 等新分叉。
2. **新引擎目录铁律**：今后若确需新增通用 NLI 检查器框架，一律放进 **`lean/Kepler/Nli/Engines/`**，严禁继续放进 `lean/Kepler/Text/`。
3. **老引擎冻结不动（`FROZEN LEGACY`）**：以下标为 `FROZEN` 的引擎背后压着 16+ GB 已编 `.olean`（最高达 5,554 个 `Final` 模块），**禁止改路径或重构源码**以免炸编译；老债继续沿用，等算法瘦身替换清空其消费者（`IN_FINAL = 0`）或未来升级工具链全量重编时再一次性退役。

---

## 2. 官方「黄金 4 件套」（`ACTIVE` — 新 NLI 债唯一准入）

| 引擎 | 核心路径 | 适用场景 | 现状规模（2026-12-10） |
|---|---|---|---|
| **① `BernPoly`** | `Kepler/Text/TaylorSecond/NLI6/BernPoly.lean` | 纯多项式、去根号多项式、导数正定、正组合 `comboF`（0–10 叶，无 `atan` 或多项式夹逼 `atan`） | 活跃主力（已闭 `C549G5`/`C2570626711`/`782`+`1_1_1`，Wave P1 在飞） |
| **② `K2T` 数值栈** | `Kepler/Text/TaylorCert/PackedToNLI6LeafKitK2T.lean` + `PackedFuseSymK2T.lean` + `NLI6/Cover6.lean` + `NLI6/AtanHalf.lean` | 通用 6D/2D 数值叶（含 `atan`/`dih`/`sol`/`taum`），带紧凑 `noncomputable def` + 批量 `decide` | 活跃主力（`TSKAJXY-XLLIPLS` 52 叶、最新 T11/Taum/C* 债） |
| **③ `Has1MonoKit` / `Has1DeltaZ`** | `Kepler/Text/TaylorSecond/NLI6/Has1Family/` + `NLI6/T11Branch755.lean` | 含 `1`-slot / `4`-slot / `0`-slot 的单调性降维（6D → 3D/4D） | 活跃主力（`T11-has1` / `1_1_1` / `1_1_3` / `1_1_4`） |
| **④ 紧凑 `OxIsland`（准入中）** | 验收后落入 `Kepler/Nli/Engines/`（原原型 `ox-compact-emitter-w1`） | `Ox` 103 债专用（替代 `17 s/叶` 的 `OxV4`） | 基准验收中（目标是把 Ox 103 债从 5,000–6,800 h 压到 400–750 h） |

---

## 3. 历史活引擎台账（`FROZEN LEGACY` — 绝对冻住，禁新债引用）

| 代际 | 模块 / 入口 `check*` | `Final` 爆炸面 | 下游 `.olean` | 支撑的老债 | 何时可删 / 退役 |
|---|---|---:|---:|---|---|
| **1 代：`Interval` 核心** | `Kepler/Interval/{Expr,CertDisj,CertBool,CertGD,CertMixed}.lean`（`checkPos`） | **788** | **1.78 GB** | 750 个早期 `Interval/Cases/*` | 随老 `Interval/Cases/*` 被瘦身替换清空后退役 |
| **1 代：`CertTM`** | `Kepler/Interval/CertTM.lean`（7,310 行，`checkPosTM*`）+ `CertTMDiv2.lean` | **82** | 含于上表 | 早期 TM 证书叶（42–82 个模块） | 同上（注意 `AGENTS.md` §4 的 certtm hold 纪律） |
| **2 代：`Wt0JetKit` / `TaylorSecond`** | `Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean`（`checkNLI`）+ `GenericSound.lean`（`checkNLI2`）+ `W1DC*` | **5,554** | **1.13 GB**（+ 托着全部 NLI6） | `W1DC` 221 片 + 整棵 `NLI6` 树 | **核弹底座**：仅随工具链升级统一整理路径 |
| **3 代核心底座：`NLI6`** | `Kepler/Text/TaylorSecond/NLI6/{Jet6,TaylorN,Sem,AtanN,Steps,Sound,SegKit,AccKit,Cover6,MatanS,AtanHalf}.lean`（`checkNLI6`/`Seg`/`Acc`） | **5,468** | **13.55 GB**（4,540 模块） | 全部 `NLI6/*` 证书（`K2T` 栈也复用的只读底层） | **只读底层**：不搬不改，升工具链时再迁 `Kepler/Nli/Engines/` |
| **3 代旧变体：`Packed*` 旧版** | `Kepler/Text/TaylorCert/Packed*{无后缀,K,K2,X}` + `S1*` + `Trace*` + `JetTrace` | **3,463** | 含于 NLI6 13.55 GB | `T11Pilot755` (232 片用 `K`)、`T11Pilot` (1,241 片用 `K2`)、`LP829Family`、`Wkg2D` | 禁止新债再用 `K`/`K2`/`S1`；旧债若被替换可逐代退役 |
| **3 代专用老栈** | `Kepler/Text/TaylorCert/{Hl23*,Qitnpea*,QA*,OxAtanBridge}`（`checkNLI6M`） | **679** | **0.16 GB** | 已闭 `Qitnpea` / `Hl23` / `QA` 债 | 老债已闭，冻结不动 |

---

## 4. 已归档淘汰代际（`ARCHIVED` — 2026-12-10，0 重编移入 `lean/legacy/`）

以下 **199 个文件（~4.5 万行）**经全树静态引用审计确认 `IN_FINAL = 0` 且对所有活跃模块、脚本及在飞车道均为 0 外部引用，已原样 `git mv` 迁入 `lean/legacy/`（0 编译代价，`git mv` 可逆）：

| 已归档批次 | 文件数 | 原位置 | 淘汰原因 |
|---|---:|---|---|
| **整套 `Hess829`（8 个死 Hessian checker）** + `Assembly/Hess829RootBridge.lean` | **53** | `Kepler/Text/TaylorSecond/Hess829{,.lean}` + `Kepler/Assembly/Hess829RootBridge.lean` | `8293089898` 最终由 `LP829Family`/`LP829Res`（`Packed*K2` 栈）闭合，8 个试验版 Hessian checker 从未接入 `Final` |
| **`NLI6/` 根目录离线基准与探针** | **41** | `Kepler/Text/TaylorSecond/NLI6/`（根目录由 58 压至 17 全活文件） | 早期 `Measure*` (11)、`AccCheck229/264`、`ChainCheck264`、`CollapseCheck`、`MVTCollapse*`、`Audit*`、`Probe`、`Cell6`、`Cert6*`、`Cost*`、`IxpotpaLeaf5*`、`SegChain` |
| **`TaylorCert/` 离线原型 + `NLI6/C549/` 残叶** | **100** | `Kepler/Text/TaylorCert/`（88 文件，含 `C549Pilot/*`、`Toy*`、`NliToy3`/`NliUnified*`、`Ox*` 18 个死原型、`DcT2*`、`MTree*`、`PackedBench*` 等）+ `NLI6/C549/`（12 残叶） | `C549` 已由 0 叶 `BernPoly` 替代落库（`d53cdfc5b`），其余为历代已废弃 toy/benchmark/pilot |
| **`Interval/` 核心离线模块** | **5** | `Kepler/Interval/{MonoCorner,MonoTree,PointTMFG,PointTMFGSound,Tools/FillParams}.lean` | 早期未接线草稿/旧工具 |
