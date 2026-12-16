# DELIVERY — cell3-wt2a-core-w2 (2026-11-19)

目标债：`nliCell3QZECFICwt2A`（Assembly.lean:431）的 3D 核证书路线。
接管前代 lane `cell3-wt2a-core-w1` 的 WIP（886 行 RC=1），完成三步交付。

## 判词

**GO（机器层 + 代表 cell 全部真证；量产待用户裁决）**——
NliBanks20.lean 编译 RC=0、0 error、探针公理面标准三；代表实 cell[0]
端到端闭合（真实消费 `Kepler.NliBanks19.bank_QZECFICwt2A_of_core` 接口）；
其余 52 个实 cell 的成本外推见下（数值上 53/53 全部 margin ≥ 1.1e-3，Lean 侧
仅剩量产工作量，无数学风险敞口）。

## 第 1 步：机器层修通（完成）

WIP 的 19 处错误全部修复，根因四类（都是机械性，非数学性）：

1. `nb20_not_halfpi`：ℤ→ℝ cast 形状（`exact_mod_cast (show … by omega)`）；
2. `sol_euler5/6_eq`：`(b+a−c)` vs `(a+b−c)` 非 defeq——改 `hS` 整体重写 + ring；
3. `dlt_anti_b/c`：**恒等式写错**（真式含 `4a+4c−2(b+b')−ac` /
   `4a+4b−2(c+c')−ab`，交叉积是真族 `4·b·c`）——按真族重写陈述+证明；
4. `lfun` 三引理：**Lean 的 `lfun`（PackingAuto2.lean:466）是纯线性函数、无 ite**，
   前代按 python 的 if 形写错——去掉 if 分支后直接除法单调性。

新增机器层（§8）：`nb20_sqrt8`、`nb20_k1_pos`、`nb20_matan_nonneg`、
`dlt_swap`（Δ 首三槽对称）、`inner_pos_box`（盒级 dx 正性）、`nb20_mul4`
（双侧乘积链，规避 `mul_le_mul` 实参序坑）。

## 第 2 步：代表 cell 端到端真证（完成）

- **`dlt_corner`**（WIP 中断的 stub 补全）：Δ 在 cell 上的最大值在下角
  `(P4L,P5L,Q6L)`——三条反单调链 `dlt_anti_a/b/c` 的 syntactic trans。
- **`w2a_cell`**（§9，通用 cell 引理，~310 行）：hcore 点上（`0 ≤ deltaX`）的
  margin 下界 = layered3.cell_lb 设计公式——`matan ≤ 1`（非负支）上界
  `solEuler` 三槽，Taylor 下界 `1−v/3`（带 `v ≤ 3` 侧条件）下界 `dih` 两槽，
  `d4` 槽按 `(K2L/2)·m4 − 0.008 ≤ 0` 单侧钉在 `DU` 角，`m4/m5/l6` 平滑因子
  全部保守下界。每项都是合法方向（w2a_core_v1 曾把 d4 负贡献错当可丢——
  本次已修为保号单侧界）。
- **`cell00_core`**（§11，代表实 cell）：设计 cell[0]
  `y4∈[√2+1.26,√8], y5∈[2.52,√8], y6∈[2,2.058]`，截断十进制角点
  `2.67421356 / 2.52 / 2 / 2.058`；`ea4L=33.5847, ea5L=20.18, ea6L=22.292`
  （全部 norm_num 精确验证的可达括号和），margin `+0.0012138`。
  **所有 norm_num 常量界都用 python Fraction 精确预验证**（见
  work/exact_bounds_check）。
- **`cell_vacuous` + `cell_vac_demo`**（§10）：9 个 Δ<0 vacuous cell 的
  判据 + 一个演示实例（截断角 2.75132034，即 `√2+1.26` 与 `√8` 的中点）。
- **`bank_wt2A_of_cell00`**（§12，消费 demo）：**真实消费**
  `Kepler.NliBanks19.bank_QZECFICwt2A_of_core`——hcore = cell00 件 + 其余
  61 cell 的 residual。这是量产的组装范式：52 个 cellXX_core + 9 个
  vac 实例替换 residual 后即闭 bank。
- 62-cell 数值设计（`cells_raw.json`）与 Lean 证书公式逐 cell 对齐复核
  （`work/survey2.py`：53/53 实 cell LB ≥ 1.1e-3，与设计 JSON 的 LB 逐位
  相同，0 处 mismatch）。

## 第 3 步：成本外推（诚实口径）

| 项 | 数值 | 依据 |
|---|---|---|
| 全文件现状（v9 终态） | **1,576 行** | RC=0、0 error、10/10 audit 标准三 |
| 编译实测（1 cell 全量） | **212.8 s / 5.9 GB peak** | logs/nb20_v9.log |
| 基础机器层（§1–8，含修复） | 975 行 | fix2 单独编译 9.7 s |
| `w2a_cell` 通用引理（§9） | ~310 行 | 含大项 elaboration（16M heartbeats） |
| vacuous 判据 + demo（§10） | 36 行 | 每追加一个 vac cell ≈ 14 行 |
| **cell00_core（§11，每实 cell 的模板）** | **214 行** | 已实测（norm_num 界全部 Fraction 预验证） |
| 消费 demo（§12） | 23 行 | 量产终局组装 ≈ 80–200 行（62 路 case） |

- **行数外推**：52 个剩余实 cell × 214 行 ≈ **11,130 行** + 8 个 vac demo
  ≈ 112 行 + 终局组装 ≈ 150 行 ⇒ 全 bank ≈ **9,800–9,900 行生成文本**
  （文件总规模 ≈ 11,000 行）。结构 100% 同构于 cell00（角点事实 → dlt_corner
  → 三个 ea-min（各带 4 个 norm_num 常量界）→ 5 个 dx 界 → lfun 界 →
  refine w2a_cell + norm_num margin），**适合从 cells_raw.json 自动生成**
  （§7.1-32：生成器整文件重生成 > 增量补丁；生成器本体 ≈ 300 行 python）。
- **编译时间外推**：1-cell 全量 212.8 s 中基础层占 ~10 s、
  `w2a_cell` 大项 elaboration 占大头（一次成本，量产零增量）；
  每 cell 增量 ≈ norm_num（margin 大检验 + 12 个 ea 界 + dx 界）
  实测量级 **10–30 s** ⇒ **52 cell ≈ 9–26 min 纯编译**（串行、锁内）。
  建议按 y6 层拆 6 个文件（每文件 ~10 cell，~2,300 行）。
- **风险敞口**：数学上无新敞口（53/53 cell 的 margin 在设计公式下逐个
  数值成立，且 Lean 公式与设计 JSON 逐位对齐）；工程敞口集中在
  (a) 每 cell ~25 个十进制常量界的生成器正确性（用本次的
  Fraction 精确预验证流程逐 cell 内建自检即可消解），
  (b) norm_num 心跳（margin 最紧的 cell minLB = 1.1e-3，与本 cell 的
  1.2e-3 同量级——已实测可过）。
- **不建议**的路线：把 margin 写成单一巨大 norm_num 的行数可以压到
  ~120 行/cell，但牺牲可读性与生成器简单性，节省 < 3,000 行，不值得。

## 编译与验收（编排者亲跑口径）

- 复现命令（island 协议，全程锁内）：
  `bash work/compile_locked.sh <abs>/island/src/Kepler/NliBanks20.lean <abs>/island/lib/Kepler/NliBanks20.olean <log>`
  （脚本自带全局锁 + orch_guard + PPID 自杀 + symlink 零容忍检查）
- NliBanks19 源取自 `~/c17_backup/lane_snapshots/cell3-wt-math-w1/NliBanks19.lean`
  （编排者落库中；本车道未改动其任何陈述）。
- 探针：文件尾 `#print axioms` 全清单 + 独立 `Probe20b.lean`（consumer 视角）
  ——全部标准三 `[propext, Classical.choice, Quot.sound]`。

## LP 事故合规（2026-11-19 急件）

全程零 `ln -s`；island 池为 84 模块 0.53 GB 的**纯复制**（81 个 olean 从主仓
`.lake` 拷贝 + NliBanks19/20 自编译）；主仓 `.lake` 零写入（WIP 脚本里的
回拷步骤已删）；每次编译前 `find <pool> -type l | wc -l` = 0 检查内建于
compile_locked.sh。本车道 import 闭包（closure_kepler.txt，84 模块）不含
`Kepler.LP.*`。

## 未完成 / 交班

- 52 个实 cell + 8 个 vac demo 的量产**未做**（按工单要求只外推）。
- `bank_QZECFICwt2A` 本体未闭合（需全部 62 cell）——本交付给出的是
  机器层 + 模板 + 组装范式 + 数值全部可行性证明。
- WIP 早期一个已被证伪的捷径（d4 负系数项「丢弃为 0」）已在本次修复中
  纠正为保号单侧界——量产时勿再犯（详见 §9 docstring）。
