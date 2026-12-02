# 开普勒猜想：Lean 4 重证项目

[English README](README.md)

在 **Lean 4 + Mathlib** 中以证书化计算范式重造的**开普勒猜想**端到端形式化证明：

> 三维欧氏空间中全等球堆积的密度上确界 = **π / √18 ≈ 0.74048**。

本项目不重新发明证明：蓝图是 Hales《Dense Sphere Packings》（Cambridge, 2012，
为形式化而写的书），Flyspeck 项目（HOL Light/Isabelle，2014）作为只读对照参考
而非输入。所有计算性断言（图枚举、线性规划、非线性不等式）均由**证书 + 已验证
checker** 支撑——不信任任何生成器/求解器的代码本身。

## 设计原则

- **证书化计算**：不受信任的生成器（plantri/nauty、SoPlex / QSopt_ex、dReal、
  Arb/FLINT）产出证书，Lean 侧 checker 在内核中核验。可信基 = Lean 内核 +
  小 checker，仅此而已。
- **`native_decide` 全项目禁用**（它会把编译器纳入可信基），唯一特许例外 =
  Phase 2 图枚举分片（**585 条 shard 公理**，2026-11-09 定格；足迹登记于
  `DECISIONS.md` / `docs/trust-base.md`）。
- **陈述保真是唯一质量阀门**：终版陈述与 Flyspeck `the_kepler_conjecture`
  语义一致；所有折算登记于 `docs/statement-fidelity.md`；陈述改动仅经 SF 通道
  （`docs/statement-fix-proposals.md`）。
- **诚实记账**：sorry 必须带 `-- NEEDS` 注记；实时运营账本
  （`docs/priority-queue.md`）与端到端定理的实时公理面是客观进度刻度。
  不可复现的证据一律降级，不保留。数字要么带 commit 与日期实测，要么标 stale
  ——**禁止在文档之间手抄**。

## 仓库结构

```
kepler-conjecture-lean4/
├── README.md / README.zh.md
├── PLAN.md                 # 2026-10-10 计划快照（不是当前状态）
├── DECISIONS.md            # 决策日志（根级唯一 current 文档）
├── lean/                   # Lean 4 工程（默认 toolchain v4.36.0；v4.32.2 legacy 保留在 .lake-432/）
│   ├── Kepler/Statement.lean     # Phase 1：定理陈述
│   ├── Kepler/Final.lean         # Phase 6：端到端定理 the_kepler_conjecture_e2e
│   ├── Kepler/Assembly.lean      # Phase 6：装配脊柱（四接口）
│   ├── Kepler/Graphs/            # Phase 2：tame 图枚举 checker
│   ├── Kepler/LP/                # Phase 3：LP 证书 checker
│   ├── Kepler/Interval/          # Phase 4：区间/Taylor 证书 checker
│   ├── Kepler/Geom/              # 体积/测度/方位角地基
│   ├── Kepler/Text/              # Phase 5：文字证明移植模块
│   └── scripts/                  # 闸门 / 账本 / 生成器
├── pipeline/               # 不受信任的生成器与求解器封装（永不入可信基）
├── certificates/           # 证书登记处（SHA-256 + 复现命令）
├── reference/              # 只读参考克隆（flyspeck 等，LOCK.md 锁 hash）
└── docs/
    ├── README.md           # 导航：想查什么去哪个文件
    ├── priority-queue.md   # 唯一实时账本：在飞 + 排队 + 最近日志
    ├── archive/            # 历史（scouts / handoffs / projects / lane-archives /
    │                       #   根级旧总览）。只读证词，不是当前状态。
    ├── assets/             # 产物/草稿/探针日志
    └── statement-fix-proposals-patches/  # SF 通道补丁存档（活跃）
```

## 构建与验证

前置：[elan](https://github.com/leanprover/elan)（工具链由
`lean/lean-toolchain` 锁定，当前 **Lean v4.32.2**）。

```sh
make build     # cd lean && lake build
make check     # 构建 + 公理审计（无 sorryAx、除特许 shard 外无自引入公理）
make reprove   # 从零重建 + 审计——Definition of Done
```

注：重型重计算（LP 重跑、非线性证书重放）当前挂起等强机器，见 `PLAN.md`
§5 计算约束表；纯 Lean 编译工作在本机基线（笔记本）上全部可行。

## 状态（2026-11-16）

> **2026-11-27 工具链切换（用户裁决）**：默认 **Lean 4.36.0 + Mathlib `fc4f59e`**，
> 默认构建 **Text-only**（`KeplerText`，root `Kepler.TextCapstone`，闭包 885 模块）。
> **Text 锥已全量编过（885/885 oleans）**，`#print axioms Kepler.Assembly.textCapstone`
> = `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`、无 native）。下文 589 根面 /
> 48-sorry 是 **4.32 legacy artifact** 口径（`lean/.lake-432/` 保留）；NLI/LP/Tsk/CertShards
> 不再默认编译。详见 [`docs/MIGRATION-436.md`](docs/MIGRATION-436.md)。

端到端对象 `Kepler.the_kepler_conjecture_e2e` 已立。实时公理面 = **589 行**
= **585 个 `native_decide` 图枚举 shard 公理**（信任基座，2026-11-09 定格：
580 shard-range + 5 tri-single-seed，仅 2 种形状）+ `propext` + `Classical.choice` +
`Quot.sound` + `sorryAx`（锥内 **48 条 = 47 `nli*` + 1 hLP，全在 Assembly；Text 层 0**
——唯一真债；wt1 全量 DC 证书闭合后 2026-11-26 `4bcbd7ad`；此前 wt2A 小模块验收
2026-11-20 `1ec06b28` 时为 49；AQ 基线 `e4c384e6` 时为 51）。
**2026-12-02 更新**：现役计数只在 [`docs/priority-queue.md`](docs/priority-queue.md)
文件头维护一份——SORRIED **370**（声明级，Assembly 370 + Text 0；
记账链 472→471→466→465→462→459→457→456→453→445→443→442→370）。同日 non-LP `True` 回落 DEF-FIX
退役三条锥外 VACUOUS 影子接口，FHB sym23 归约使 `nliRestFHBVYXZa` 由
`nliRestFHBVYXZv2a` 派生，3 条 LP 债经 T11 同 id 共享证明闭合，8 条派生闭账
（3 条 LP `181212899` 反演对 + 5 条 Ox 严格包含），2 条 Kc azim 原子经
`azimDart → dihY` 几何桥真证（`kc-geom-bridge-w1`），`nliT11_OMKYNLT_3336871894`
经锐角点 + 单调性 + 144 叶 TM-hull 真证（`sharp-exact-pilot-w1`），72 条 Ox
经 `ox-derive-72-w1` 派生（其中 28 条 alias-only，上游 representative 仍 sorry，
按用户 2026-12-02 账本口径计入）；文件桩口径为 367（367 + 3 = 验收锥 370）；
上文 48 条是 2026-11-26/27 时点快照，按历史读。

**终局标准（用户 2026-11-06 裁决，见 `AGENTS.md` §1）**：不比 Flyspeck/Isabelle 更差——
即 585 条声明信任基座（与 Isabelle `by eval` 同类、同数据）+ 零 `sorryAx` 目标，
**不是**「只剩标准三公理」（"真·标准三"明确不做；goodList 23 条已改 kernel 证明追平 HOL）。

阶段级状态（定性——**实时数字只有一个出处**）：

| Phase | 内容 | 状态 |
|---|---|---|
| 1 | 定理陈述 | ✅ 陈述已定稿 |
| 2 | tame 平面图枚举 | ✅ 19,715 图 + 完备性真证；585 条 shard 公理 = 声明信任基座（数据与原版三路对账 SAME） |
| 3 | 线性规划 | ✅ 43,078 终端 LP 证书已核；LP 检查器内核 soundness 真证；灌装债 = `lpArchiveCertificatesDebt`（锥内） |
| 4 | 非线性不等式 | 🟡 **锥内 48 条 `nli*`（主战场；2026-12-01 起拆子债记账，现役 SORRIED 443 = 398 未闭子债 + 直挂 + hLP，见 pq 文件头）**：TSKAJXY 全盒装配**已落地**（6,612 叶 + 202 装配模块；`nliTskXLLIPLS` 标准三，SORRIED 52→51）、math5 五债连打（件 1 corner 已闭、件 2 挂起）、CertTM2 引擎路线已被 Gate-0 实测 NO-GO 关闭；sqrt/atan 档重型农场重放挂起（原版同为农场） |
| 5 | 文字证明移植 | ✅ **Text 锥内 sorry 清零**（基线 AQ，2026-11-18）；锥外孤儿 5 条文件级 sorry（TameLp 1 + LA23 4）诚实保留不删 |
| 6 | 集成与交付 | 🟡 e2e 已立且总装链真证；根面 589；SORRIED 48 = 47 `nli*` + 1 hLP（全 Assembly；wt1 全量证书闭合 2026-11-26；**2026-12-01：现役 443，见 pq 文件头**）；信任基座 manifest `--check` 全绿 |

**数字在哪读**：唯一实时账本是
[`docs/priority-queue.md`](docs/priority-queue.md)——在飞车道、排队、最近落库、
塔群看板。指标定义与 cone / union 可达基线在
[`docs/e2e-reachability-map.md`](docs/e2e-reachability-map.md)。旧看板
（`STATUS.md` / `HANDOFF.md` / `DEBT.md`）已归档到
[`docs/archive/root/`](docs/archive/root/)，冻结于 2026-10-23，只作证词。
决策见 [`DECISIONS.md`](DECISIONS.md)；阶段计划见 [`PLAN.md`](PLAN.md)
（2026-10-10 快照，不是当前状态）。

主定理的实时债务图仍然是一条命令：

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
```

## 参考资料

- T. Hales,《Dense Sphere Packings: A Blueprint for Formal Proofs》, Cambridge, 2012
- T. Hales et al.,《A Formal Proof of the Kepler Conjecture》, Forum of Mathematics, Pi, 2017
- T. Hales,《Some algorithms arising in the proof of the Kepler conjecture》, arXiv:math/0205209
- Flyspeck：`flyspeck/flyspeck`、`flyspeck/kepler98`；mathlib4：`leanprover-community/mathlib4`
- 工具：plantri/nauty、SoPlex、QSopt_ex、VIPR、dReal、Arb/FLINT
