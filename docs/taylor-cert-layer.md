# TaylorCert：证书携带 Hessian / Taylor model 层（近期重点）

> **2026-12-02 用户定调**：下一阶段重点 = 把叶数做到 HOL 量级；不走单族捷径，
> 先把通用工具磨锐利，再回头批量收债。本文件是该工具的目标、设计、阶段与验收；
> **实时数字仍以 `docs/priority-queue.md` 与车道快照为准**，本文件只引用不抄账。

## §1 一句话

把「认证 Hessian / Taylor 数据的**生成**（C / Python）」与「**局部算术检查**（Lean）」
分离：生成器不受信，Lean 只核证书的局部算术与余项，标准三、零 `sorryAx`。
第一个实例 = **order-2 point-center Taylor model**，与 HOL `m_taylor_interval` 同形；
`leafCheckWith` 的显式 `w` 就是为换 Hessian 数据源留的接口。

## §2 依据：为什么是现在

1. **叶数是 Ox S2a 的全部缺口**：fleet y4 单族 **8,608 叶**；per-leaf 分段
   269.61–338.92 CPU·s = HOL 372.5 s 的 **0.72–0.91×**（我们每叶不慢）；
   8,608/族 = HOL 总叶数的 **445×**。P0 三签名重扫 8,608 / 8,608（同一分裂树）/
   8,486 叶 ⇒ **叶数对 B 不敏感**，8.6k 是结构性下限。
2. **HOL 叶层机制已经在库**：`HOL2JetN`（`Sem.lean:79`，centre v / centre g / box e）
   = HOL `m_taylor_interval`；`dInfl/dVB`（`Jet6.lean:76-80`）=
   `eval_m_taylor_error/bound`（`informal_taylor.hl:123-165`）；
   `dSlackOk` + `pos_of_slackN`（`Jet6.lean:89` / `Sem.lean:552`）= `check_cell` pass 分支；
   fleet 的 `lb = v.lo-(sum2q+errq/2)` 与最宽维中点二分逐式相同。
3. **唯一瓶颈 = 认证 Hessian 通道的区间依赖膨胀**：depth-6 最坏 cell
   `max|e_kit|=490.96` vs 真 `H=0.0346`（**14,181×**），`errq/2=33.876` vs 真二阶项
   2.051e-3（**16,515×**）；tightest leaf（depth 13）`e` 76×、`errq/2` 72×、
   slack +4.96e-7。fleet 的 `halfq` **不是** 2⁻²⁵⁶ 舍入（~1e-73），是依赖膨胀。
4. **精确 Hessian oracle = 72 叶 = 119.6×**（同分裂规则、同目标）⇒ 10×+ 在数学/表示上
   可达；72 叶已接近 HOL 每 item ~32–68 叶的量级。**oracle 是上限，不是证书**。
5. **两条朴素收紧已失败**：order-3 Taylor root `max|e₃|=2.05e41`、`max|t₃|=2.07e42`；
   符号微分 AST + 二阶 kit `max|e_grad|=1.12–1.58e7`（真 `|T|=0.29–0.58`）。
   ⇒ 不能靠“再加一阶/二阶机制”或“朴素符号微分”解决，必须换数据表示。
6. **跨 bank 复用**：T11 Hessian 通道占 kernel 99.5%（A2/混合都卡在紧度/e 通道）；
   WKGUESB branch cert 的 fat/λ 本质是二阶数据；FHB γ4；ZTG/QITNPEA 二阶模型；
   后续任何 6D 盒二阶不等式。**这不是 Ox 单族优化，是共用工具。**

## §3 HOL 的路线对应哪个方案

HOL = **order-2 point-center Taylor model + interval remainder + adaptive bisection**：

- `m_taylor_interval`：中心点 `c` 的值 / 梯度 / 二阶数据按**点**算，余项用**区间界**
  （`informal_taylor.hl:118-155`；误差 `eval_m_taylor_error/bound`）；
- 分裂 = 最宽维二分 + 断点对位（`recurse.cc:539-553`）；生产 `try_mono = failwith`
  （`informal_search.hl:129`），无单调剪枝；
- 它**不是 Hessian oracle**；oracle 是我们把点数据理想化后的诊断上限。
  HOL 的紧度来自点精确二阶数据，不是分裂规则。

所以本工具的 Phase 1 = HOL 同形的 order-2 point-center 实例；Phase 2 再把它升级为
可插拔的 affine / Taylor model 高阶多项式部分。

## §4 工具设计（TaylorCert）

### §4.1 证书格式（生成器 → Lean）

- **叶级数据**：中心点 `c`（dyadic）、多项式部分系数（有理 / 二进小数）、
  余项 interval、局部算术链（每步的系数/界/结论）。
- **生成器**：C / Python（`mpmath` / `flint`）算紧数据；发射 Lean 可读的 packed `Nat`
  或有理字面量；生成器**不受信**。
- **Lean 检查器**：`tmCheck` 只核局部算术（多项式求值、余项包含、符号结论）→
  `tmCheck_sound`（标准三、零 `sorryAx`）；不重算全局 DAG。
- **接口**：`leafCheckWith` 的显式 `w`（Hessian 数据源）接入；order-2 是第一个数据源；
  Phase 2 换 affine/Taylor model 时检查器与 soundness 不重写。
- **信任**：零新 `axiom` / `sorry` / `admit` / `native_decide`；证书检查全部在内核。

### §4.2 明确不做

- 不写单族 Ox 专用证明；不调分裂规则（oracle 用同一分裂规则已给 72 叶）；
- 不做 order-3 朴素 Taylor（已失败）；不做 Lean 内全 affine 算术（除非 Phase 2
  证明必要；先用证书携带的局部检查）。

## §5 阶段与验收

| 阶段 | 内容 | 验收 / 闸 |
|---|---|---|
| **Phase 0**（零 Lean，1–2 周） | 证书格式规范；Python 生成器原型；在 700-node AD 上分开扫 `ε_H`（Hessian enclosure 宽度）与 `ε_3`（三阶余项）→ 叶数曲线 | 格式规范 + 基准表；确定 ≤100 叶的 `ε_H`/`ε_3` 阈值；不写 Lean |
| **Phase 1**（Lean，3–6 周） | `TaylorCert` 检查器 + `soundness`；order-2 point-center 实例；`leafCheckWith` 接入；Ox pilot 族 | 标准三、零 `sorryAx`；pilot 族 **≤100 叶**（≥86×）；总 CPU·h ≤ 当前 1/10；数据 ≤ KB/叶；负控拒绝 |
| **Phase 2**（复用） | 可插拔 affine/Taylor model 高阶多项式部分；T11 / WKGUESB / FHB 跨 bank pilot；同一检查器接口 | 每个 bank 的叶数 / 每叶 / 总 CPU·h / 数据字节 / 信任类对比 |

**验收锚**：精确 Hessian oracle **72 叶**；target **≤100 叶**；per-leaf 与总 CPU·h
**双报**（防止“叶数降了、每叶变贵”）；标准三、零 `sorryAx`。

## §6 跨 bank 复用

| bank | 现状 | 本工具的用法 |
|---|---|---|
| Ox S2a 378 族 | 8,608 叶/族；820k 行 EST | order-2 point-center pilot；成功后按族铺开 |
| T11 `755` 农场 35 条 | 叶数比 943×–1,698×；A2 叶级条件 GO | Hessian/二阶数据通道；A2 的 `meanValueN` 可复用 |
| T11 直挂 / Batch C | 500–900 CPU·h | 同一 TaylorCert 检查器；按叶数/每叶选型 |
| WKGUESB branch cert | pilot/R&D 冻结；fat/λ trade-off | branch 级二阶数据；case 子域证书 |
| FHB γ4 | 6–10 CPU·h 全量 | γ4 的 Hessian 通道；轻量复用 |
| ZTG/QITNPEA | 二阶模型 recon；紧凑分子前置 | Taylor model 多项式部分；跨 bank 试点 |

## §7 风险 / UNRESOLVED

- **atan / 三角点值的紧有理 enclosure**：目标 `-f''/S` 的点 Hessian 含 `atan`；
  dyadic 有理逼近的位数/误差未定。
- **三阶区间余项是否 ≤2×**：oracle 只理想化二阶数据，没有回答余项；Phase 0 必须
  分开扫 `ε_H` 与 `ε_3`。
- **局部检查的每叶成本**：若 `tmCheck` >30 s/叶，会吃掉叶数收益；需实测。
- **数据总量**：KB/叶 × 42,889 终端（或 378 族 × ~100 叶）的 olean/源字节未定。
- **HOL 点数据的精确口径**：`m_taylor_interval` 的 center/error 具体算术（HOL 内部
  interval/float）需 T1 复核，不能只凭 recon 转述。
- **p=3..6 / 其它 bank 的适配**：当前 pilot 只在 Ox y4 族 / box1；跨 bank 迁移未测。

## §8 与已否证路线的关系

- **A1（round 中间量）FAIL**、**box-memo FAIL**：都不改变运算次数/数据源，对叶数无效。
- **A2（一阶导数通道）**：kernel 5.5–6.8×，但一阶丢 0.57 裕度；本工具是其二阶推广，
  且用证书携带避免 Lean 重算 Hessian DAG。
- **混合证书 FAIL**：97 H + 52 F 仍 44.9 s，e 通道 16.4 s；本工具不做“部分节点精确”，
  而是**全部叶用同一紧数据源**（order-2 point-center）。
- **order-3 Taylor / 符号微分**：已实测失败，不作为路线。
- **分裂规则微调**：oracle 用同一分裂规则已给 72 叶，不作为主线。

## §9 证据与快照

- Ox S2a / P0：`~/c17_backup/lane_snapshots/ox-s2a-box1-rescan-w1/`
  （`rescan.tsv`、`rescan_signatures.tsv`、`out/` 4 张叶表）。
- HOL 叶引擎：`~/c17_backup/lane_snapshots/ox-hol-faithful-engine-w1/`
  （`DELIVERY.md`、`Evidence.md`、`src/`、`patch.diff` 4 文件 753 行）。
- 机制考古：`docs/priority-queue.md` 的 `hol-search-recon-w1` 行与快照。
- T11 分解：`~/c17_backup/lane_snapshots/t11-755-decomp-audit-w1/`。
- LP 类比：`docs/wrapup/INTERFACES-LP.md`（packed checker / 数据叶 / 共享 align）。
