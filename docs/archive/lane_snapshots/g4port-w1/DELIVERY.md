# DELIVERY — g4port-w1

> 车道 `g4port-w1`，2026-11-16。**纯 Python，零 Lean 编译**；未改主仓 tracked
> 文件、未 commit/push、未触碰 `/tmp/lean_global_lock`。
> 工作区 `/tmp/g4port-w1`；快照 `~/c17_backup/lane_snapshots/g4port-w1/`。

## 0. 判词

**GO（条件式）**。四个杠杆全部复现，三件 pilot 全部闭合：

| pilot | 叶数（s=3 / s=10 / s=30） | 估计内核 CPU·h（s=10） | 估计行数（s=10） | HOL 对照 |
|---|---|---|---|---|
| `bank_ZTGIJCF4_0_0_0_0` | 30 / **81** / 380 | 1.35 | 4.15k | 139 叶 / 17.8 h |
| `bank_ZTGIJCF4_0_1_0_0` | 22 / **60** / 288 | 1.00 | 3.10k | 75 叶 / 22.1 h |
| `nliOx3q1h` #147 | 10 / **47** / 134 | 0.78 | 2.45k | ~32 叶/record 均值 |

条件：Lean 侧的可证三阶导界（`Jet3`）要做到**等效 safety ≲10**。
若只能到 30，叶数 380/288/134（2.7–4.2× HOL），CPU 6.3/4.8/2.2 h/件，
仍在工单 10× NO-GO 线以内但超出 2× GO 线。若 ≥100，p1 不闭合 ⇒ 该路线不可行。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `ENGINE.md` | 四个杠杆的算法、数值口径、伪代码、已知缺陷 |
| `PILOT.tsv` | 9 行（3 pilot × 3 safety）实测叶数/叶型/nodes/fixes/成本估计 |
| `PILOT_RESULTS.md` | 判停线对照、与 bb_arb/g4feas/HOL 的对比、敏感性分析、局限 |
| `CERTTM2_DESIGN.md` | `TaylorM2`/`checkPosTM2` 字段、传播规则、soundness 骨架、生成器接口 |
| `LEAN_PLAN.md` | 模块拆分、行数/编译预算、落地顺序、Gate-0（Jet3 紧度 pilot） |
| `EVIDENCE.md` | 三点校准、复现命令、8 条修过的坑、校验结果 |
| `STATUS.md` | 进度/资源/未决 |
| `scripts/` | 引擎与工具（见下） |
| `out/leaves_*.tsv` | 逐叶数据（box 端点、证书类型、bound） |
| `logs/` | 运行日志、进度、敏感性、校验 |

### scripts/ 清单

| 文件 | 作用 |
|---|---|
| `jet2.py` | g4feas 二阶 AD（+区间平方修） |
| `g4core.py` | γ4/dihY 标量公式（拷贝） |
| `tmtool.py` | 一阶 Taylor model 标量后端（TM 模式） |
| `tmcore.py` | γ4/main/margin 的 Jet 构造 + `deltaX` 角点收紧 + kink 侧 |
| `engine.py` | TM 模式 B&B（四个杠杆的严格版；tightness 不足，仅校准） |
| `engine_lipsch.py` | **主引擎**：采样 L3 + 四个杠杆（ESTIMATE） |
| `pilot_run.py` | 三件 pilot 定义与入口 |
| `validate.py` | 独立采样校验（>0、Hessian 包络越界率、kink） |
| `leaf_valid.py` | 逐叶 “claimed bound ≤ 采样最小值” 检查 |
| `dump_leaves.py` | 逐叶 TSV 导出 |
| `make_pilot_tsv.py` | 生成 `PILOT.tsv`（全部数字实测） |
| `sens.py` | L3 safety 敏感性 |
| `probe1.py` / `probe2.py` | 早期可行性探针（区间 AD 诊断） |

## 2. 复现

```sh
cd /tmp/g4port-w1
nice -n 19 python3 scripts/make_pilot_tsv.py            # ≈6 min，写 PILOT.tsv
VAL_SAFETY=10 nice -n 19 python3 scripts/validate.py p1 60 40
VAL_SAFETY=10 nice -n 19 python3 scripts/leaf_valid.py p1 300
```

依赖：Python 3.14 + mpmath 1.3.0（interval 40 dps、mpf 60 dps），无其他。

## 3. ESTIMATE / VERIFIED 分栏

* **VERIFIED（可复算的机器事实）**：三个参考点的函数值（§`EVIDENCE.md` §0）；
  逐叶 box、证书类型、叶数（对给定 safety）；每叶 300 点采样全部 > 0；
  kink 零跨界；等。
* **ESTIMATE**：所有 Lean 内核 CPU·h（按 60 s/叶外推）；所有 Lean 行数
  （50 行/叶）；L3 采样界本身；s=30/s=100 的树。
* **没有**：`#print axioms`（禁 Lean）、任何 kernel 重放、任何 digest/公理。

## 4. 明确没做

digest/公理导入、再移植 ztg4/WLOG/CRIT、逐分量包络、全局单调/折面、
uniform centered-form 直上宽盒、主仓改动、commit/push、Lean 编译、
`/tmp/lean_global_lock`。
