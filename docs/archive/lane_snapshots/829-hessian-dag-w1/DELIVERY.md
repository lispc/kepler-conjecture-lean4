# DELIVERY — lane `829-hessian-dag-w1` (2026-12-03)

## 任务与结论（TL;DR）

固定 2⁻²⁵⁶ 网格 / QR/QI 算术 / 盒 / f2F 语义 / 树，对 829 M4b 单叶内核成本做
**共享求值 A/B**：B1 = 循环不变量提升（rhoQ/drhoQ/drho2Q、gExpr、跨阶段原子），
B2 = 单叶共享原子环境（每不同原子每盒恰评估一次，v/g/H 全从环境读，
镜像 `Atoms` 类结构）。两臂均**逐值等于**基线检查器（B1 为 zeta/beta 定义级
相等；B2 为定理级相等 + 可判定 Correct/Covers 边条件），soundness 经
`checkLeaf_sound` 原样传输，陈述零改动。

**核心发现（隔离结论；交错两轮计时，轮内方差 <2%）**：
- **B2（共享原子环境 DAG）≈ 1.61× 墙钟加速（95.5→59.5 s）、峰值 RSS
  15→11 GB（−27%）**：env 查表短路了每次 AST 叶子对 pevT1 大子树的
  "缓存命中遍历"（命中也要对数千节点 hash/比较）并降低缓存压力。
- **B1（纯 let/参数提升）≈ 1.06×**：Lean 4.32.2 内核 `decide +kernel` 的
  **whnf 缓存已按 hash-cons 共享全部相同闭子项**（微基准：相同闭子项第二次
  求值免费），教科书式 CSE 只省少量 whnf 调度，**没有数量级空间**
  （op census：算法朴素 1.97M 区间 op vs 内核实跑 ≈ 全共享 DAG 的 45k）。
- 剩余成本 ≈ distinct 256-bit 原子算术（42+10 表 × fuel-3 Taylor-1 树）——
  进一步降本方向 = 求值专用化（Phase 2：按次数字燃料、端点快捷路径等）、
  精度档、并行/预编译。
- ERRATA（车道内自我纠正）：B1 首测 165 s 曾指示"负优化"，交错复测证明为
  兄弟车道负载污染；单跑墙钟不可作臂间结论。

## 交付物

`patch.diff`（相对主仓 HEAD `11c82aed9`（生成时；纯新增对任意 HEAD 适用），含基线 21 件 + 本车道 9 件，全部位于
`lean/Kepler/Text/TaylorSecond/Hess829/`，纯新增、零既有文件改动）：

| 文件 | 内容 |
|---|---|
| `Hoist.lean` | B1：guardLayerH/dihBoxAllH/dihPointAllH/h2TermH/h2EnclH/h2AllH/g2TermH/g2EnclH/g2AllH/vEnclH/checkLeafH + 各层 `*_eq`（rfl 级）+ `checkLeafH_eq` + `checkLeafH_sound` |
| `Leaf0H.lean` | `leaf_checkH`（内核 decide）+ `leaf0H_sound`（陈述与 `leaf0_sound` 逐字相同） |
| `NegCtlH.lean` | B1 负控：negctlH_sqrt / negctlH_guard / negctlH_coeff |
| `DagA.lean` | B2：HExpr.tabs、polyBeq（+soundness）、AtomEnv（lookup/Correct/atomEnvOf/coversB 转移）、hEvalA + `hEvalA_eq`（逐值相等归纳）、h2TermA/h2EnclA/h2AllA/g2AllA/checkLeafA + 各层 eq + `checkLeafA_eq` + `checkLeafA_sound`；盒/点原子 census（boxTabs 42 / ptTabs 10） |
| `Leaf0A.lean` | `leafCoversOk`（decide）+ `leaf_checkA`（内核 decide）+ `leaf0A_sound` |
| `NegCtlA.lean` | B2 负控：negctlA_sqrt / negctlA_guard / **negctlA_wrongnode**（错节点：环境查无 q2T 0 ⇒ 拒绝）/ **negctlA_correct**（错值环境违反 Correct ⇒ soundness 不适用） |
| `PevS.lean` | Phase 2：qmulS（⑤）+ pevT1S（①）+ 全部相等定理 + checkLeafS |
| `Leaf0S.lean` | `leaf_checkS` + `leaf0S_sound`（Phase 2 端到端） |
| `NegCtlS.lean` | Phase 2 负控 ×4 |

`incremental.diff` = 仅本车道 9 件（相对 Hess829 基线 21 件）。

## Phase 2（用户 2026-12-03「并吧」批准；叠加于 Phase 1 之上）

`PevS.lean` + `Leaf0S.lean` + `NegCtlS.lean`（714 行）：**⑤ 符号快捷乘法**
（`qmulS_eq` 无条件字面等）+ **① 按次数字燃料**（`pevT1S_eq` 无条件字面等；
C0/C1/C2 常数表 Taylor 步坍缩，经 `roundQI_congr`/`roundQI_self` 表示归一）。
`checkLeafS_eq` 链回 Phase 1 ⇒ 基线；`leaf0S_sound` 陈述与 `leaf0_sound`
逐字相同；4 负控全过；全标准三零 sorryAx。
**交错两轮：基线 83–84 s / 15 GB → Phase 1 54–55 s / 11 GB（1.53×）→
Phase 2 38 s / 9 GB（对基线 2.20×、对 Phase 1 1.44×、RSS −40%）。**
候选 ②（静态 pdiff 表）判不必要（内核缓存已去重）、③（Horner）破坏逐值
相等不做、④（跳零次幂）部分被 ⑤ 覆盖、余项记录未做——详见 Evidence §6.5。
`probes/` = 20 个定标探针源（阶段 decide、cache 微基准、op census、覆盖诊断）。
`scripts/` = 编译/guard/探针/A-B 计时脚本。`logs/` = 全部编译与探针日志。

## 等价性口径（任务书验收 2/3 对应）

- B1：`checkLeafH_eq : checkLeafH bx brs = checkLeaf bx brs`——逐值相等
  （h2AllH_eq 为 `rfl`；整层为 unfold + 分层 eq 重写 + rfl）。
- B2：`checkLeafA_eq : checkLeafA bx tabsB tabsP brs = checkLeafH bx brs`
  在 `CoversOk`（decide 可判，叶上由 `leafCoversOk := by decide` 供给）下成立；
  经 `checkLeafH_eq` 传递到基线。**逐值相等**，非仅 isSome 等价。
- soundness：`checkLeafH_sound` / `checkLeafA_sound` 均由 `checkLeaf_sound`
  重写得到，结论陈述 `∀ x ∈ bx.set, f2F x < 0` 与基线一致、零改动。
- guard 语义：Δ/ups 拒绝语义原样保留（H/A 两臂的 guard 负控均拒绝）；
  未实现 N-form 回落（与基线一致）。

## 复现

**规范 shell 脚本** = 本快照 `scripts/*.sh`，与车道根 `/tmp/829-hessian-dag-w1/*.sh`
逐字相同，`LANE` 均指向 `/tmp/829-hessian-dag-w1`。**注意**：车道内
`scripts/` 子目录是镜像 Python 脚本所在处，其中曾混入一份基线车道的旧
`compile.sh`（`LANE=/tmp/829-hessian-lean-w1`，会把 olean 编进旧基线池、
新模块报 source not found）——交付机械审计已将其替换为本车道版本；
执行时请用下列显式路径，勿依赖 CWD 相对解析。

```
cd /tmp/829-hessian-dag-w1
bash compile.sh Kepler.Text.TaylorSecond.Hess829.<Mod>   # 岛协议单文件（快照 scripts/compile.sh 同）
bash run_ab_timing.sh                                    # Phase-1 交错 A/B 计时
bash run_ab2_timing.sh                                   # Phase-2 交错计时
python3 scripts/export_leaf.py scan|negctl               # 镜像复核（Python 件在 scripts/ 子目录）
```

池：基线车道池的 `cp -Rc` CoW 克隆（14,024 oleans，0 symlink；Kepler 树 =
主仓 `.lake` @ `51c9ca08`，依赖闭包在 `51c9ca08..4af2de158` 内零改动）。
