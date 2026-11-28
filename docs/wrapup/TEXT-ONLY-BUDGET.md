# Text-only 全量重编预算（TEXT-ONLY-BUDGET）

> 状态：**已落库（2026-11-27，`9cd83ba4`）**。本文保留预算口径；落地形态见 §2.2。
> 目标：在“只交 Text、不带 NLI/LP/tame-graph 完整计算”的口径下，估算
> `textCapstone` 的可编译闭包、族级成本、单件峰值与拆分选项。
> 实时账本仍以 `docs/priority-queue.md` 为准。

---

## 0. 口径修正：Text ≠ `Kepler.Text` 目录

`W1DC/TaylorSecond` 虽然在 `Kepler.Text.TaylorSecond/` 下，但它是 **NLI 的
`nliCell3QZECFICwt1` 证明资产**：

- `lean/Kepler/Assembly.lean:41`：`import Kepler.Text.TaylorSecond.W1DCAssemblyFinal
  -- nliCell3QZECFICwt1 真证`；
- `Assembly.lean:435`：`nliCell3QZECFICwt1 := ... W1DCAssemblyFinal.wt1_bank`；
- 依赖扫描：除 `Kepler.Assembly` 外，**没有任何 Text 模块 import TaylorSecond/W1DC**；
- `textCapstone` 证明项地图：**0 个 TaylorSecond 声明**。

⇒ Text-only 预算**排除** TaylorSecond/W1DC（66 MB）与 Tsk（66 MB）。Tsk 只属于
完整 589 根面的 NLI 分支，不属于 `textCapstone`。

本文的 Text 目标 = **`Kepler.Assembly.textCapstone`**：

```lean
theorem textCapstone : TextCapstone
-- TextCapstone := ∀ a, TameClassification a ∧ GoodLinearProgrammingResults a
--                      ∧ TheNonlinearInequalities → TheKeplerConjecture
```

它是**条件定理**：三个计算接口作为假设；Text 章本身的证明是零 sorry、零 Kepler 公理
（标准三），Probe A 已亲测。

---

## 1. 实测：Text 证明项锥

命令（**不要加 `--run`**；脚本没有 `main`）：

```bash
cd lean
REACH_ROOT=Kepler.Assembly.textCapstone \
  nice -n 19 lake env lean -M 24576 scripts/e2e_reach_map.lean > /tmp/textmap.out
```

2026-11-27 实测（`/tmp/textmap.out`，762 行）：

| 指标 | 值 |
|---|---:|
| K_REACH | 34,412 |
| K_SORRIED | **0** |
| K_AXIOM (Kepler) | **0** |
| K_MODULES | **743** |
| K_UNIVERSE | 387,267 |
| 口径 II | 34,412 / 0 / 0 |

证明项族分布（声明数）：

| 族 | 声明数 |
|---|---:|
| Text.LocalAuto | 13,393 |
| Text.other | 11,734 |
| Text.PackingAuto | 6,806 |
| Graphs（核心） | 1,006 |
| Text.ConformingAuto | 547 |
| 其它 | 926 |

**0 个 TaylorSecond、0 个 Tsk、0 个 Hull、0 个 CQITNPEA。**
结论：Text 章本身已是“标准三 + 0 sorry + 0 native”的真证明；计算半部只以
`TextCapstone` 的三个假设出现。

---

## 2. 编译闭包：三个口径

| 口径 | 模块数 | 说明 |
|---|---:|---|
| 直接编 `Assembly.lean` | **9,136** | Assembly 的 import 扇出包含 NLI/Tsk/CertShards/LP 等；不是 Text-only |
| 证明项 742 模块的 import 闭包（去掉 `Kepler.Assembly`） | **1,781** | 仍被 `Text.TameSpine.TameList1` / `GoodGraph` 的 `import Kepler.Graphs` 拖入 580 CertShards + 118 Top + 206 Archive + 25 Cases |
| **收缩两个 umbrella import 后的实测闭包** | **868** | 两处 `import Kepler.Graphs` 已换成窄 import（`9cd83ba4`）；不含 Tsk/TaylorSecond/CertShards/Top/Archive shard |

### 2.1 868 模块的族级构成（2026-11-27 实测源码；NLI P1 后闭包 885 模块 / 678,581 行，本节构成为旧口径）

| 族 | 模块 | 行数 | 源码 | 备注 |
|---|---:|---:|---:|---|
| Text.LocalAuto | 90 | 207k | 9.8 MB | 含 `LocalAuto35` 41,149 行 |
| Text.other | 373 | 180k | 8.7 MB | 含 `Hypermap`/`BernsteinRoot*` 等 |
| Text.PackingAuto | 24 | 128k | 6.3 MB | 含 `PackingAuto21`/`25` |
| Text.TameSpine | 268 | 74k | 3.8 MB | tame 文字章 |
| Text.ConformingAuto | 23 | 25k | 1.2 MB | |
| Graphs.other（核心） | 32 | 20k | 0.9 MB | 只核心图定义，不含 CertShards |
| Cases.other | 25 | 4k | 1.0 MB | 少量 Interval 小件 |
| ArchiveData（原始数据） | 4 | 20k | 4.5 MB | `Hex/Pent/Quad/Tri.lean`，非 585 shard |
| Interval.other | 9 | 5k | 0.2 MB | `Interval.Trans` 等 |
| NLI.banks | 3 | 1k | 0.1 MB | 仅被 Text 引用的 1–2 个声明 |
| 其它 | 16 | 9k | 0.4 MB | Assembly 辅助/ `IdLists` 等 |
| **合计** | **868** | **~670k** | **~36 MB** | 实测（deps 闭包，2026-11-27） |

> 868 是实际闭包（`Kepler.TextCapstone` 的 741 个 import + 依赖；两处
> `Kepler.Graphs` umbrella 已收窄）。无 CertShards / Top / Tsk / TaylorSecond。

### 2.2 落地形态（`9cd83ba4`）

| 项 | 内容 |
|---|---|
| 新模块 | `lean/Kepler/TextCapstone.lean`（6,195 行，741 imports，namespace `Kepler.Assembly`） |
| 搬迁 | 接口 defs + Text/tame helper 块 + `textCapstone`，从 `Assembly.lean` 逐字搬入（保留 `copied from Assembly.lean:a-b` 行号标记） |
| Assembly | 7,409 → 1,972 行（textcap-split）→ **318 行**（P4）；顶部 `import Kepler.TextCapstone` + `import Kepler.Nli.Assembly.Nli`；NLI/LP 骨架与全根保留（NLI 债区在 `Kepler/Nli/Assembly/Nli.lean`） |
| P4（2026-11-28） | `Kepler/Nli/Assembly/Nli.lean` 1,756 行（113 个 NLI 债声明，原 `Assembly.lean:188–1842` 逐字节）；4.32 岛协议实测 Nli 42.4 s / 8.4 GB、Assembly 6.1 s、Final 6.1 s |
| TameSpine | `TameList1` / `GoodGraph` 的 `import Kepler.Graphs` 换成 21 个核心 Graph import（import-only） |
| 公理面 | `#print axioms Kepler.Assembly.textCapstone` = 标准三；`assembly` = **588**（585 native + 标准三，0 sorryAx）；根面 `the_kepler_conjecture_e2e` = **589**（585 + 标准三 + sorryAx） |
| 编译 | `TextCapstone` 11.06 s / 6.38 GB；`Assembly` 36.20 s / 8.84 GB（4.32，岛协议） |
| 静态闸 | `check_acceptance_targets` / `sorry_census` / `trust_manifest` 全 PASS |

---

## 3. 族级编译预算（4.32）

| 族 | 实测/估算 | 单件峰值 | 依据 |
|---|---|---|---|
| Text.LocalAuto | **1.55 CPU·h**（90 件） | `LocalAuto35` **1,093 s / 10.0 GB** | compile-speed 实测 |
| Text.PackingAuto | **0.5–1.5 CPU·h** `[EST]` | `PackingAuto21` **483–519 s / 16.3 GB** | 实测单件 + 外推 |
| Text.other | **1–2 CPU·h** `[EST]` | `Hypermap` 1,246 声明；`BernsteinRoot1100` 22.5k 行 | 未逐件测 |
| Text.TameSpine | **0.5–1 CPU·h** `[EST]` | 多为小模块 | 268 件 / 3.8 MB |
| Text.ConformingAuto | **10–20 min** `[EST]` | 小 | 23 件 / 1.2 MB |
| ArchiveData | **0.7–1.2 CPU·h** `[EST]` | **`ArchiveData.Pent` 1,756 s / 20.86 GB** | 今日实测 Pent；其余三件未单独计时 |
| Cases.other | **15–30 min** `[EST]` | 小 | 25 件 / 1 MB |
| Graphs 核心 | **10–20 min** `[EST]` | 小 | 32 件 / 0.9 MB |
| 其它 | **5–10 min** `[EST]` | 小 | |
| **合计** | **≈5–8.5 CPU·h** | 最高 **20.86 GB**（Pent） | 2 车道墙钟 **≈3–5 h** |

**排程硬约束**：

1. `ArchiveData.Pent` 20.86 GB + 任何 >3 GB 的 Lean ⇒ 破 24 GB 护栏 ⇒ **独占单槽**。
2. `PackingAuto21` 16.3 GB ⇒ 也只能与 ≤7 GB 的小件配对，实际按**独占单槽**排。
3. `LocalAuto35` 10.0 GB 可与 ≤10 GB 的小件配对（总 ≤20 GB）。
4. 其余 2–6 GB 模块可 2 槽并行；总并发仍 ≤3 lean / ≤24 GB。

---

## 4. `LocalAuto35` / `PackingAuto21`：是什么、能不能拆

### 4.1 `LocalAuto35.lean`

- 来源：HOL `scripts/local/QKNVMLB.hl`（10,699 行，53 定理；Truong/Hales 2012，
  Local Fan 附录的 ear/diagonal 组合：沿对角切 `scs_v39`、half-slice 构造、
  `is_scs`/`BBs`/`MMs` 传播、图重标号、taustar 超加性、sum-azim 恒等式）。
- 形态：单文件 lane 35，源序保留，全部名字 `_p35` 后缀；**不新增定义**（`scs_v39`
  工具在 LocalAuto1）。41,149 行 / 254 个 theorem/lemma 级声明 / **718 个 private**。
- 成本：1,093 s / 10.0 GB（实测）。
- **能拆吗**：机械上可以（按源序拆成 4–6 个子模块 + 一个 `LocalAuto35.lean`
  umbrella 重导出，下游 import 不变）；**但 718 个 private 是硬点**——private 名字
  是模块级的，后续子模块不能引用。需要：
  1. 先做 prefix-compile 探针，确认峰值来自“环境累积”还是单个定理；
  2. 若来自累积，按使用关系把跨段 private 改为 public（只改可见性，不改陈述/证明），
     或只在无 private 交叉的边界切；
  3. 预计 0.5 天探针 + 1–2 天拆分为 4–6 段 + 全链重编验证。
- **建议**：Text-only 不拆也能跑（10 GB < 24 GB），先不拆；若要做 2 槽并行再评估。

### 4.2 `PackingAuto21.lean`

- 来源：HOL `scripts/packing/TSKAJXY2.hl`（731 行，0/3/4-cell 特例）+ `TSKAJXY3.hl`
  （2,288 行，1/2-cell + capstone）。17,432 行 / 183 个 theorem/lemma / **252 个 private**；
  `TSKAJXY_034`（0/3/4 cell）与 `TSKAJXY` capstone 在文件尾。
- 成本：483–519 s / **16.3 GB**（全仓第二重单件；第一是 `ZTGJoint0000CornersP`
  503.5 s / 21.25 GB，不在 Text 锥）。
- **能拆吗**：同样可以按源序拆成 3 段（kit / `TSKAJXY_034` / capstone）+ umbrella；
  但 **16.3 GB 峰值是否来自单个 `TSKAJXY_034` 尚未归因**。若峰值是单定理的
  elaboration，拆文件不会降峰值，只能拆定理（proof refactor，不是机械拆分）。
  先做 prefix-compile：编到 `TSKAJXY_034` 前 / 后各测一次 RSS。
- **建议**：Text-only 先按单槽排；不把“拆分”当成降内存的保证。

---

## 5. 已完成的 import 探针（`9cd83ba4`）

两个 Text 模块 import 了 `Kepler.Graphs` umbrella，而 umbrella 经
`Kepler.Graphs.TameClassification` 拉入 CertHex/CertTri/CertPent/CertQuad →
580 CertShards + 118 Top + 206 Archive shard：

```lean
-- lean/Kepler/Text/TameSpine/TameList1.lean
import Kepler.Graphs
-- lean/Kepler/Text/TameSpine/GoodGraph.lean
import Kepler.Graphs
```

**动作（已完成）**：两行已换成 21 个核心 Graph import，并重编两件：

1. `GoodGraph` / `TameList1` 单文件 `lake env lean -M 8192` 均 RC=0 / 0 error；
2. 闭包实测 **868**，不含 CertShards / Top / Tsk / TaylorSecond / Archive shard；
3. `textCapstone` = 标准三；`assembly` = 588（0 sorryAx）；根面 = 589。

**这是 import-only 改动**，不碰陈述/证明；已随 `9cd83ba4` 落库。

---

## 6. 与完整 589 / 其他口径的关系

| 口径 | 需要什么 | 成本 |
|---|---|---|
| **Text-only（本文，已落库）** | `textCapstone` + **868** 模块闭包 | **≈5–8.5 CPU·h / 2 车道 3–5 h**；零 sorry、零 Kepler 公理 |
| 完整 589 | Text + NLI（47 条）+ LP（hLP）+ 585 native + tame/graph | 现账 48 sorry；Tsk/W1DC/CertShards 等 |
| 带 Tsk 的 Text | 不需要：Tsk 不在 `textCapstone` 锥 | — |
| 带 W1DC 的 Text | 不需要：W1DC 只被 Assembly 的 NLI 分支 import | — |

**明确排除**（Text-only 闭包外）：

- Tsk 6,814 模块（66 MB）；TaylorSecond/W1DC 262 模块（66 MB）；
- CertShards 580（585 信任基座）、Top* 118、Archive shard 200+；
- NLI.banks 大件、Text.LP 205、CQITNPEA/CQITNPEA Cert*、Hull 17；
- 完整 `Assembly.lean` 的 9,136 模块闭包。

---

## 7. 判词

- **Text-only 已落库（`9cd83ba4`）**：`textCapstone` 是 743 模块、0 sorry、0 Kepler
  公理的证明项；`Kepler.TextCapstone` 编译 **11.06 s / 6.38 GB**，闭包 **885 模块 / 678,581 行（NLI P1 后）**（原 868 模块 / 36 MB 为 2026-11-27 实测），2 车道 3–5 h。不需要 Tsk/W1DC/CertShards。
- **入口**：`Kepler.TextCapstone` 模块 / `Kepler.Assembly.textCapstone`（namespace
  不变）。`Assembly.lean` 7,409→1,972 行并 import 它；全根 589 不变。
- **风险**：`ArchiveData.Pent` 20.86 GB 与 `PackingAuto21` 16.3 GB 必须单槽；
  `LocalAuto35` 10 GB 需配对 ≤10 GB。违反就会顶破 24 GB。
- **拆分**：`LocalAuto35`/`PackingAuto21` 都能按源序拆 + umbrella，但 private
  跨段与单定理峰值未归因；Text-only 不需要先拆。若未来要压墙钟/内存，先做
  prefix-compile 归因（0.5 天），再决定是否投入 1–2 天拆分。
- **结论**：这条路线可以作为“优雅收工”的 Text-only 交付；与当前 589 条件
  capstone 方案不冲突，二者共用 `textCapstone`。
