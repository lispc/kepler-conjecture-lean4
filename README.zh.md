# 开普勒猜想：Lean 4 重证项目

[English README](README.md)

在 **Lean 4 + Mathlib** 中以证书化计算范式从零重造的**开普勒猜想**端到端形式化证明：

> 三维欧氏空间中全等球堆积的密度上确界 = **π / √18 ≈ 0.74048**。

**里程碑（2026-12-14，commit `bd14a8c26`）：真·标准三已达成！**
端到端主定理 `Kepler.the_kepler_conjecture_e2e`（`lean/Kepler/Final.lean`）已在
Lean 4 内核完成验证，**零 `sorryAx`**、**零 `native_decide`**、**零自定义公理**：

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
-- 'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

数学蓝图来自 Hales《Dense Sphere Packings》（Cambridge, 2012），原版 Flyspeck
（HOL Light / Isabelle, 2014）仅作只读参考。全部计算性断言（tame 图枚举、线性规划、
非线性不等式）均由**单一 Lean 4 内核内的小型可信 checker** 核验，不信任任何外部
生成器、求解器或第二证明助手。

## 原版 Flyspeck（HOL Light / Isabelle）vs 本项目（Lean 4）对比

| 维度 | 原版 Flyspeck（Hales 等, 2014 / *Forum Math. Pi* 2017） | 本项目 Lean 4 重证（`kepler-conjecture-lean4`, 2026） |
|---|---|---|
| **证明助手与系统架构** | 拆分为**两个**证明助手：**HOL Light**（文字证明、LP、NLI）+ **Isabelle/HOL**（tame 图枚举 `Flyspeck-Tame`） | **单一统一证明助手（Lean 4 + Mathlib）**，四大支柱（Text、Graphs、LP、NLI）与三合一外部陈述桥全部同核闭环 |
| **可靠性（Soundness）/ 可信基（TCB）假设** | • HOL Light OCaml 内核 + Isabelle/HOL 内核<br>• **跨系统接口假设**：Isabelle 的 tame 图分类结论作为外部假设（`import_tame_classification`）引入 HOL Light<br>• Isabelle 图档核验依赖反射 / SML 代码求值 | • **单一 Lean 4 内核**（`[propext, Classical.choice, Quot.sound]`）<br>• **零 `sorryAx`**、**零 `native_decide`（`Lean.ofReduceBool`）**、**零自定义或跨系统公理**<br>• Stage 5 规划三内核独立复核（`leanchecker` C++ + `nanoda` Rust + `lean4lean`） |
| **全量冷编译验证速度** | **~5,000+ CPU·小时**（主要为非线性不等式，需 Microsoft Azure 云集群） | **~30–38 CPU·小时** *(Stage 1–2 收尾后目标，不含 Mathlib；8–12 核工作站约 3–5 小时墙钟——**提速 >130×**)* |
| **Phase 2：tame 平面图枚举** | Isabelle/HOL 中运行 Bauer–Nipkow `PlaneGraphs` 生成器（`19,715` 张 tame 图；去对称前 `23,509` 张） | • 纯内核 **Iso-DAG（`ProdCert`）** + **`TameTight S7`** 紧化筛（**`19,715 → 3,129` 图，缩减 `6.3×`**），零 `native_decide`<br>• Route B2 **`StaticPeel`**（基于 Jordan 曲线定理直接在 `fgraph` 静态剥离，退役 ~15.5 万行动态 `JCAJYDU`/`PlaneGraphs`，正在收尾落库） |
| **Phase 3：线性规划（`hLP`）** | ~50,000 道 GLPK 线性规划在 HOL Light 中逐一核验，覆盖 `19,715` 张图（~30–100+ CPU·h） | 零-Mathlib **`DenseCore`** 精确整数 Farkas 对偶检查器 + Strong Branching（`Mixed16` Track 2A）：全部 **`3,129` 张 `S7` 图 / `8,603` 叶仅需 `2.87 CPU·h`**（零 `native_decide`） |
| **Phase 4：非线性不等式（`NLI`）** | HOL Light 统一采用**一阶仿射 Taylor 区间**（`m_taylor_interval` + 全箱 Hessian 界），~985 道不等式、数百万细分叶、~5,000 CPU·h | 按数学结构分治的**多范式证书引擎栈**：<br>• **`BernPoly`**：0 叶精确整数多元 Bernstein 张量正性验证<br>• **`FlatCore (flat56)`**：56 位定点扁平数组内核 Taylor 求值器（比 96 位有理数快 `4×–18×`）<br>• **参数化母定理（Masters）**：`230` 道 `OXLZLEZ` 坍缩为 **`4` 条母定理**（`48×` 瘦身），`31` 道 `Rest+T11` 坍缩为 `7` 条母定理（`34×` 瘦身）<br>• **降维 / Schläfli / Möbius / `Has140` / `K2T`** |
| **代表性 NLI 单题实测对比** | • `8293089898`：`598.3 CPU·h` / `279 万` 叶<br>• `WKGUESB`：`383.3 CPU·h` / `636,861` 叶<br>• `OXLZLEZ`（230 题）：`160 万` 叶<br>• `QITNPEA3725403817`：`117 万` 叶 | • `8293089898`：**`23.8 分钟`** / `1,356` 叶（**快 `1,500×`**）<br>• `WKGUESB`：**`44.6 秒`** / `330` 叶（**快 `30,900×`**）<br>• `OXLZLEZ`：**4 条参数化母定理**（`55.8 MiB` `.olean`）<br>• `QITNPEA3725403817` + `FWGKMBZ`：**`2` 张 `BernPoly` 叶** |
| **顶层定理陈述覆盖** | Flyspeck 计数形式（`the_kepler_conjecture`） | **三合一**：Flyspeck `the_kepler_conjecture_e2e` + **SAIR / `Sphere-Packing-Lean`**（`SpherePackingConstant 3 = ENNReal.ofReal (π / √18)`，含无条件 FCC 下界）+ **`lean-eval`**（`Δ 3 = π / √18`） |

## 设计原则

- **真·标准三（`[propext, Classical.choice, Quot.sound]`）**：
  整条端到端证明**零 `sorryAx`、零 `native_decide`**。历史过渡的 585 条图枚举
  `native_decide` 分片已全部通过纯内核 Iso-DAG 证书（`Kepler/Graphs/ProdCert/*`）
  清零；严禁再新增任何 `axiom` / `sorry` / `admit` / `native_decide`。
- **证书化计算**：不受信任的外部工具生成紧凑证书（Iso-DAG 证明步、精确整数 Farkas
  对偶、多元整数 Bernstein 张量、56 位定点扁平 Taylor 树），由 Lean 内核直接核验。
- **陈述保真与顶层外部陈述桥**：核心定理 `Kepler.the_kepler_conjecture_e2e` 与
  Flyspeck `the_kepler_conjecture` 逐条对齐（见 [`docs/statement-fidelity.md`](docs/statement-fidelity.md)）。
  此外，[`lean/Kepler/DensityBridge.lean`](lean/Kepler/DensityBridge.lean) 在标准三下
  从 `the_kepler_conjecture_e2e` 直接推出 **SAIR / Sphere-Packing-Lean** 陈述
  （`SpherePackingConstant 3 = ENNReal.ofReal (Real.pi / Real.sqrt 18)`，含无条件 FCC 下界）
  与 **lean-eval** 陈述（`Δ 3 = Real.pi / Real.sqrt 18`）。
- **诚实记账与后续打磨**：达成真·标准三后的清理、可复现打包（`v1.0-std3`）、Route B2
  `StaticPeel`、Lean 4.37+ 升级与 Text 重构均记录于
  [`docs/polishing-roadmap.md`](docs/polishing-roadmap.md) 与
  [`docs/priority-queue.md`](docs/priority-queue.md)。

## 仓库结构

```
kepler-conjecture-lean4/
├── README.md / README.zh.md
├── AGENTS.md                 # 现行硬规则与工程宪法
├── DECISIONS.md              # 顶部 Active ADRs 速查表 + 追加式历史决策日志
├── lean/                     # Lean 4 工程（默认 v4.32.2；4.36 纯 Text 池存档于 .lake-436/）
│   ├── Kepler/Statement.lean       # Phase 1：与 Flyspeck 对齐的定理陈述
│   ├── Kepler/DensityBridge.lean   # 三合一顶层桥（SAIR / Sphere-Packing-Lean + lean-eval + FCC 下界）
│   ├── Kepler/TextCapstone.lean    # 纯 Text 入口（textCapstone：标准三、零 sorryAx）
│   ├── Kepler/Assembly.lean        # Phase 6：总装脊柱
│   ├── Kepler/Final.lean           # Phase 6：端到端根定理 the_kepler_conjecture_e2e
│   ├── Kepler/Graphs/              # Phase 2：tame 图枚举 + ProdCert 纯内核 Iso-DAG 引擎
│   ├── Kepler/LP/                  # Phase 3：LP 证书检查器
│   ├── Kepler/Nli/                 # Phase 4：NLI 总装、bank、kernel 与新引擎（Nli/Engines/）
│   ├── Kepler/Interval/            # 1 代区间/TM 检查器（冻结）
│   ├── Kepler/Geom/                # 体积、测度与方位角地基
│   ├── Kepler/Text/                # Phase 5：文字证明模块（索引见 docs/text-hol-index.md）
│   ├── legacy/                     # 零引用退役模块只读归档
│   └── scripts/                    # AxiomAudit.lean、闸门、生成器
├── pipeline/                 # 不受信任的生成器与求解器封装
├── certificates/             # 证书登记处（SHA-256 与复现元数据）
├── reference/                # 只读参考克隆（Flyspeck、AFP Flyspeck-Tame）
└── docs/
    ├── README.md                    # 文档地图
    ├── priority-queue.md            # ★ 唯一实时账本（SORRIED 计数、在飞车道、日志）
    ├── nli-algorithm-playbook.md    # ★ NLI 算法选型决策树与最佳实践（BernPoly / K2T / Has1）
    ├── nli-checker-inventory.md     # ★ NLI 黄金 4 件套与历史引擎冻结总账
    ├── text-hol-index.md            # ★ Kepler.Text ↔ HOL Light .hl 双向索引与爆炸层级
    ├── archive/                     # 只读历史归档（旧计划、旧战略稿、已完结战役与快照）
    └── history/                     # 按月车道日志与历史交接档
```

## 验证与编译

前置：[elan](https://github.com/leanprover/elan)（**Lean v4.32.2**，由 `lean/lean-toolchain` 锁定）。

> **重要提示（严禁裸跑 `lake build`）**：`lake` 无并发上限，默认全核扇出编译重型证书分片会耗尽 36 GB 内存。`make build` / `make check` / `make reprove` 已刻意设为闸门拒绝执行（`exit 1`）。

请使用受护的单模块编译与验收命令：

```sh
# 1. 静态目标与配置自检（22 条断言）
make acceptance-check          # python3 scripts/check_acceptance_targets.py

# 2. 端到端根定理公理面探针（基于已有 .lake 池）
cd lean && lake env lean scripts/AxiomAudit.lean

# 3. 单模块受护编译示例
cd lean && nice -n 19 lake env lean --threads=1 -o .lake/build/lib/lean/Kepler/DensityBridge.olean Kepler/DensityBridge.lean
```

五槽编译护栏与岛协议详见 [`docs/tools.md`](docs/tools.md) 与 [`AGENTS.md`](AGENTS.md) §4–5。

## 项目状态

> **工具链**：默认池为 **Lean 4.32.2**（`lean/.lake`）。更早的 Lean 4.36.0 纯 Text 世界（`Kepler.TextCapstone`，885/885 `.olean`，标准三）完整存档于 `lean/.lake-436/`，见 [`docs/MIGRATION-436.md`](docs/MIGRATION-436.md)。**Lean 4.37+** 统一升级（v4.34+ 强化内核）已排入 [`docs/polishing-roadmap.md`](docs/polishing-roadmap.md) Stage 4。

端到端定理 `Kepler.the_kepler_conjecture_e2e` 已达成**真·标准三**（`bd14a8c26`），唯一客观验收式为：

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
-- 'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**后续打磨路线与详细台账见 [`docs/polishing-roadmap.md`](docs/polishing-roadmap.md) 与 [`docs/priority-queue.md`](docs/priority-queue.md)。**

| Phase | 内容 | 状态 |
|---|---|---|
| 1 | 定理陈述与外部桥 | ✅ Flyspeck 对齐陈述 `Statement.lean` + 标准三 `DensityBridge.lean`（SAIR + `lean-eval` + 无条件 FCC 下界） |
| 2 | tame 平面图枚举 | ✅ **真·标准三（零 `native_decide`）**——纯内核 `ProdCert` Iso-DAG + `TameTight S7`（`3,129` 图）；Route B2 `StaticPeel` 正在收尾落库 |
| 3 | 线性规划（`hLP`） | ✅ **真·标准三（零 `sorryAx`）**——零-Mathlib `DenseCore` + `Mixed16` Track 2A，`2.87 CPU·h` 覆盖全部 `3,129` 张 `S7` 图 |
| 4 | 非线性不等式（`nli*`） | ✅ **真·标准三（零 `sorryAx`）**——`BernPoly` + `FlatCore (flat56)` + `Ox4M`/参数化母定理 + `Has140`/`K2T`；Stage 1 遗留清理与回迁推进中 |
| 5 | 文字证明形式化 | ✅ **真·标准三（零 `sorryAx`）**——`Kepler.Assembly.textCapstoneTight` |
| 6 | 总装与验收 | ✅ **真·标准三（零 `sorryAx`、零 `native_decide`）**——`Kepler.the_kepler_conjecture_e2e` 已验收；`v1.0-std3` 复现打包推进中 |

## 参考资料

- T. Hales,《Dense Sphere Packings: A Blueprint for Formal Proofs》, Cambridge, 2012
- T. Hales et al.,《A Formal Proof of the Kepler Conjecture》, Forum of Mathematics, Pi, 2017
- Flyspeck：`flyspeck/flyspeck`、`flyspeck/kepler98`；AFP Flyspeck-Tame；mathlib4
