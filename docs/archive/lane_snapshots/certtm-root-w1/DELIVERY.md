# DELIVERY — Lane certtm-root-w1（CertTM 根落地波：W1 记账 + W2 勘边，2026-11-03 深夜）

基线：HEAD `0c445f94`（certtm-mat-scout 交付笔，2026-11-03 19:16 +0800），
工作树全程 tracked 零改动（前后 `git status --porcelain` 均空；kit 在本目录，
`git apply --check` PASS）。执行侦察交付的两波工单：W1 全部完成；W2 按任务书
优先序勘定后判 **诚实 NO-GO（禁造边）**。

> **并发注记（如实）**：本波收尾时主仓 HEAD 推进至 `aafb4d83`（19:44:42，
> 编排者「物化双侦察收工 + 续264」笔，**纯 docs、零 .lean 变化**）——本波
> 全部测量读数基于 `0c445f94` 的共享 oleans，不受影响；kit.diff 已 rebase
> `aafb4d83`（queue 条目按排期改号 **续 265**，续 264 已被双侦察收工笔使用），
> 对 `aafb4d83` `git apply --check` PASS 复验。

---

## 0. 判决

| 波 | 判决 | 一句话 |
|---|---|---|
| **W1**（根表登记 + island 复测） | **完成** | island 复测与侦察交付**逐字节一致**（618 对齐）；根候选 R1/R2/R3 与锥实测登记入册（归档册随 kit） |
| **W2**（R1/R2 锥内消费边） | **NO-GO** | P1（CertG 锚）与 P2（Assembly/CertG 链其他点）均不成立——hull/L 层栈对锥内任何陈述无数学锚；按任务书禁造边，只交 W1 + 候选根归档 |

---

## 1. W1 交付（零证明记账）

### 1.1 island 复测（对齐 618）

- 仪器：侦察交付的 `certtm_island.lean` **原样**（本目录同件复本），现 HEAD
  `0c445f94` 共享 .lake oleans 上复跑，RC=0 / stderr 0 B（`logs/island_rerun.out`）。
- **与侦察交付的 `logs/island.out` 逐字节一致**（`diff -q` 空）：
  `ROOTS_TOTAL 157` / `CALIB K_REACH 2,079,707` / `CALIB K_SORRIED 135`
  （基线 E 未漂移）/ `CENSUS 732 (thm 426 / def 278 / axiom 0 …)` /
  `INTREE 114` / `ORPHAN 618` / `SINKS_TOTAL 365` /
  `CONSUMER Kepler.Interval.CertG 117` / `EXTERNAL_USED_DECLS 1` /
  `ISLAND_TOTAL freshKepler=646 sorryFresh=0 axiomsKepler=0`。

### 1.2 根候选登记表（官方仪器复验 + 精确 union）

| 根 | 锚（CertTM.lean） | REACH_ROOT K_REACH | SORRIED/AXIOM | fresh（WIRE 口径） | 公理面（HEAD 复验） |
|---|---|---:|---|---:|---|
| **R1** `Kepler.Interval.checkPosTMHullL_sound` | :4949（L 层 let-table checker soundness） | **483**（8 模块） | 0 / 0 | **+76**（CertTM 68 + Expr 8） | 标准三 |
| **R2** `Kepler.Interval.exA_straddle_end_to_end` | :5628（atn2 层 D2A 栈 Real 端到端 demo） | **462**（8 模块） | 0 / 0 | **+55**（CertTM 53 + Expr 2） | 标准三 |
| **R3** `Kepler.Interval.checkPosTMHull_sound` | :4105（549 驱动入口 checker soundness） | 430（侦察实测；本波未重跑单根图） | 0 / 0 | +≤24（簇大半 ⊆ R1） | 标准三 |

- **R1+R2 精确 union = +110**（本波双种子 BFS 实测：R1 独占 76 + R2 独占 55
  − 两簇重叠 21；`UNION_SORRY 0` / `UNION_AXIOMS 0`，
  `logs/union_r1r2.out`）。**修正侦察的 +121（±4）**：那是两增量求和的未扣
  重叠估算；接线预期以 +110 为准（SORRIED/AXIOM 零扰动不变）。
- 全岛闭包上限 fresh 646（618 孤儿 + 28 邻接件）；418 机械伴生件无消费者，
  designate 不会带入（侦察口径照抄）。
- 归档：`docs/lane-archives/certtm-root/ARCHIVE.md`（随 kit.diff 入库）——
  根表 + 勘边记录 + 重锚条件（修复工单）。

## 2. W2 勘边（NO-GO 依据，边锚表）

按任务书优先序逐项勘定；**每条候选边都查了锚，锚都不在**：

| # | 候选消费点（任务书优先序） | 勘定 | 证据（逐条实测） |
|---|---|---|---|
| P1 | CertG docstring/HOL 锚声明依赖 TM hull 检查器健全性（`checkPosTMHull_sound`/`checkPosTMHullL_sound`） | **不成立** | `lean/Kepler/Interval/CertG.lean` 全文 685 行逐段读过：零 `checkPosTMHull*` / `evalTMHull*` / `checkPosTMH*` 引用。CertG 的 TM 义务唯一形态 = `BBTreeG.taylorLeaf` 分支在 `covers_point` 里调 **`checkPosTM_sound`**（CertG.lean:81；定理本体 CertTM.lean:4019，**经典核已在锥内**——岛 INTREE=114 的构成）。taylorLeaf 叶证明 `exGTM_cert := by decide` 不引 soundness → CertG proof-term 只拉入经典核，**不拉 hull 栈**。R1（L 层）/ R2（D2A atn2 层）在 CertG 语义里没有任何被依赖的陈述 |
| P2a | 锥内其他 hull 消费面（grep `checkPosTMHull`/`TMHull`/`replay`） | **不成立（当前宇宙）** | ① `Kepler.lean` 根模块只 import `Cert`/`CertDisj`（零 CertTM）；② 锥内在库证书叶形全为裸区间 `checkPos`：C3397113841、CFWGKMBZ、CQITNPEAx3725403817（A2 shards 全 2,775 文件 `grep -l taylorLeaf` = 0，叶形 `(.leaf … (by decide +kernel))`）、C6096597438b（BBTreeGD）；③ `replay` 全仓命中仅 LP 侧 trust-audit 文档，无 TM 侧钩子 |
| P2b | hull 栈的正当数学消费者进锥 | **全在 universe 外** | `MonoCorner.checkMonoCorner`（:776）/ `MonoTree.monoTree_sound`（:256）premises 即 `checkPosTMHull` 成功——数学上完全正当的消费者，但 MonoCorner ← MonoTree ← **无任何 importer**；C549* hull 证书族（C549HullPilot / C549StraddleBatch* / C549ProdK* 等）零 Assembly/锥内消费者；`C5490182221_pos` 主证不在库（STATUS.md：构建至 784/6321 后暂停）；§2a/4'/6' 注册表槽位（`nliLpIneqsIds` 等）全 `sorry` 等证书、无 hull 形陈述 |

**结论**：不存在可合法引用 R1/R2/R3 出口的锥内声明。造边（如在 CertG 或
Assembly 里塞一个仅为本波转正孤儿而写的合取/`have`）正是任务书明令禁止的
「造边」——**不造**。侦察「根必须被锥内声明引用才进 e2e 树」的核心设计点
由此得到否定回答：当前锥内没有引用者。

## 3. 修复工单（何时转 GO，零勘边成本）

归档册 ARCHIVE.md §3 已写明两条重锚路线（任一落地即按 §1 根表 designate）：

1. **TM3 量产波**（设计正本 `pipeline/interval/taylor-model-design.md` §4）：
   emit_lean schema v3 的 taylorLeaf/hull 叶量产进锥内证书模块（CertG/GD
   taylorLeaf 量产，或 549 主证 `C5490182221` 落库进 Assembly 消费面）→ 叶
   proof-term 真实引用 `checkPosTMHull*` 族，hull 栈随波入锥（R3 优先；
   大部分孤儿那时走「机械层解冻」路径，designate 只是补充）。
2. **Mono* 进 universe**：`MonoCorner`/`MonoTree` 被任一锥内模块 import 且
   proof-term 消费 → R1 簇经 MonoCorner→CertTM 边自然入锥。

## 4. 自验记录（全绿）

| 项 | 结果 |
|---|---|
| island 复测 | RC=0，stderr 0 B，与侦察输出逐字节一致 |
| `#print axioms` 五探针（probe_axioms.lean） | RC=0，stderr 0 B；R1/R2/R3/`exGTM_end_to_end`/`checkPosTM_sound` 全 `[propext, Classical.choice, Quot.sound]` |
| REACH_ROOT R1 | RC=0：483 / 0 / 0 / 8 模块（stderr 0 B） |
| REACH_ROOT R2 | RC=0：462 / 0 / 0 / 8 模块（stderr 0 B） |
| R1+R2 union 探针（mini_union.lean） | RC=0：`UNION_R1_R2 110`（overlap 21）/ `UNION_SORRY 0` / `UNION_AXIOMS 0` |
| kit.diff `git apply --check` @`aafb4d83` | **PASS**（docs-only 两文件：queue **续 265** 条目 +1 行纯增量插入；`docs/lane-archives/certtm-root/ARCHIVE.md` 新建 79 行；patch 对 HEAD queue 零删除行） |
| 主仓 tracked 改动 | 0（前后 `git status --porcelain` 均空） |
| 纪律 | 无 lake；地图一次一个、`nice -n 19`、跑前 ps 查 lean 进程（本波峰值 4 < 6）；未触碰 CertTM/CertG/Cases 源文件；零 sorry/admit/native_decide/open Classical（本波零证明） |

## 5. 文件清单

```
certtm-root-w1/
├── DELIVERY.md            （本文件）
├── Evidence.md            （命令实测记录）
├── kit.diff               （docs-only：queue 续265 条目 + lane-archives/certtm-root/ARCHIVE.md，@aafb4d83 apply-check PASS）
├── certtm_island.lean     （W1 复测仪器，侦察交付原样复本）
├── probe_axioms.lean      （五探针）
├── mini_union.lean        （R1+R2 精确 union 探针）
├── work-queue.md          （queue 工作副本，= HEAD + 续264 条目）
├── ARCHIVE.md             （归档册正本内容 = kit.diff 新文件）
└── logs/
    ├── island_rerun.out / .err        （W1 复测；err 0 B）
    ├── probe_axioms.out / .err        （五探针；err 0 B）
    ├── reachmap_r1.out / .err         （REACH_ROOT R1；err 0 B）
    ├── reachmap_r2.out / .err         （REACH_ROOT R2；err 0 B）
    └── union_r1r2.out / .err          （union 探针；err 0 B）
```

## 6. 预算

~33 调用 / ~45 min（限额 ≤120 / ≤3h）。重型测量三次（island 10.7 min、
REACH_ROOT ×2 各 ~1 min、union ~2 min），全程 `nice -n 19`，与两条姊妹侦察
（hypermap / la35）共存无资源冲突。
