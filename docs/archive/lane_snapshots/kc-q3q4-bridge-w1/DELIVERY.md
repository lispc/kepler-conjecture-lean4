# DELIVERY — kc-q3q4-bridge-w1 (Kc 16 条 open 原子: Q3/Q4 逐 dart 桥 + 行接线)

日期：2026-12-10　车道：`/tmp/kc-q3q4-bridge-w1/`（copy/CoW 池，0 symlink）
判词：**KC-Q3Q4-BRIDGE-GREEN**（K1/K2/K3 三件全部 rc=0，`#print axioms` 全标准三，零 sorryAx）

## 0. 交付物（纯新增，主仓 tracked 零改动）

| 文件 | 行数 | sha256 |
|---|---|---|
| `lean/Kepler/Nli/Kc/Q3Q4PerDart.lean` | 128 | `dbff180a69c8b692a8df62a223e80e141fac1b238885e8db47ce5cea047a1a95` |
| `lean/Kepler/Nli/Kc/Q3Q4RowWiring.lean` | 310 | `ad19e42a4ab7ceac2ce1646eccb212dad5b7bbc6d6dbea7012bca44318ca5344` |
| `lean/Kepler/Nli/Kc/Q3Q4RowWiring2.lean` | 312 | `be6a6a851dde877394b35da630b32103d1b62850d742ce88f2bd07775e172724` |

`patch.diff`（三文件纯新增，`a/lean/... b/lean/...` 双侧头）：`git apply --check` PASS
（车道开工 HEAD `073c7ac78`；收线时主仓已前进到 `a2b1129c1`（编排者 S3 文档 commit），
对 `a2b1129c1` 复跑 `git apply --check` 仍 PASS；check-only，未落库）。
`NliKcblrqcSplit.lean` 未改一字。

## 1. K1 — `Q3Q4PerDart.lean`

逐 4-dart 原子 `KcQ3PerDart`/`KcQ4PerDart`（定义在既有的
`Kepler/Nli/Kc/QuadIneqBridge.lean:54/61`）的**条件式真证**，消费
`LpGeoQuadSupply` 的 D1/D3 端口：

| 定理 | 结论 | 条件前提（LP 侧） | 条件前提（D1 几何债） |
|---|---|---|---|
| `kcQ3PerDart_of_htauq` | `KcQ3PerDart V hfan d` | `hlpfan : LpFan`, `hlpineq : LpIneqs`, `hmain`, `hc : Contravening`, `hd : d ∈ dartOfFan` | `htauq : ∀ y ∈ quadDarts d, Dart4TauEqTauqAt V (ESTD V) hfan y y`（逐 dart `dart4_tauVEF_eq_tauq`，HOL `lp_ineqs_proofs:1905`） |
| `kcQ4PerDart_of_htauq` | `KcQ4PerDart V hfan d` | 同上 | `htauq`（`z=y`）、`htauq_f : ∀ y, Dart4TauEqTauqAt ... y (f y)`、`hsplit : ∀ y, Dart4AzimSplit V (ESTD V) y`（`dart4_azim_cross_split`，`:2158`） |

辅助：`dart4Box252`（四边形 dart 的 `y5/y6/y8/y9 ≤ 2.52` 盒，喂 D3 端口）。

实现：逐 `y ∈ quadDarts` 实例化 `ineq120TauVEF`（q3）/`ineq119TauVEF`（q4）；
数值核（quad C1/C2/C3 + `3287695934` y4' 门 + `ineq_tau4_tauVEF_std` +
`DELTA_Y_POS_4POINTS`（HOL `delta_y_not_neg` 的 Lean 等价物））在
`LpGeoQuadSupply` 端口内，本模块只做逐 dart 装配。**不伪造 D1**：字典保持显式前提，
S4 落地后可无条件化（届时删 `htauq` 前提即可，陈述不变）。

## 2. K2 — `Q3Q4RowWiring.lean`（13 条 r=0 行，通用供给形）

冻结陈述形（`NliKcblrqcSplit.lean` 的 `∀ hmain V hfan, Contravening → ∀ d ∈
dartOfFan, typeOf = (p,q,r) → bTame p q ≤ Σ`）的 `_of_*` 接线。行模板 =
`KcArithKit.kcRowR0_*`（HOL `KCBLRQC.vhl:741-878` 精确线性组合）。
p1/p2 用已落库的 `BatchAPBridge.kcAtomP1/P2`（LP #88/#87）；azimp_lo 用本模块
`kcAtomAzPlo`（LP #90 `lp573_proved` + 均值）。

| 行 | 定理 | 条件前提（超出 hmain/V/hfan/hc/d/hd/htype） |
|---|---|---|
| (0,4,0) | `nliKcblrqcR0_0_4_of_q3` | `hQ3 : KcQ3PerDart` |
| (0,5,0) | `nliKcblrqcR0_0_5_of_q3` | `hQ3` |
| (1,4,0) | `nliKcblrqcR0_1_4_of_q3` | `hQ3`（p1、azimp_lo 内部） |
| (2,3,0) | `nliKcblrqcR0_2_3_of_q3` | `hQ3`（p1、azimp_lo 内部） |
| (3,2,0) | `nliKcblrqcR0_3_2_of_q3` | `hQ3`（p1 内部） |
| (3,3,0) | `nliKcblrqcR0_3_3_of_q3` | `hQ3`（p1、azimp_lo 内部） |
| (4,1,0) | `nliKcblrqcR0_4_1_of_q3` | `hQ3`（p1 内部） |
| (4,2,0) | `nliKcblrqcR0_4_2_of_q3` | `hQ3`（p1、azimp_lo 内部） |
| (5,1,0) | `nliKcblrqcR0_5_1_of_q3` | `hQ3`（p1 内部） |
| (6,1,0) | `nliKcblrqcR0_6_1_of_q3` | `hQ3`（p1、azimp_lo 内部） |
| (3,1,0) | `nliKcblrqcR0_3_1_of_q4` | `hQ4 : KcQ4PerDart`（p2 内部） |
| (1,2,0) | `nliKcblrqcR0_1_2_of_q4` | `hP3 : −0.724 ≤ kcTau3 − 0.507·kcAzim3`、`hQ4`（p2 内部） |
| (2,1,0) | `nliKcblrqcR0_2_1_of_q4` | `hP3`、`hQ4`（p2、azimp_lo 内部） |

## 3. K3 — `Q3Q4RowWiring2.lean`（3 条 Q4 行 + 3 条 False 行）

| 行 | 定理 | 条件前提（超出冻结参数） |
|---|---|---|
| (3,1,0) | `nliKcblrqcR0_3_1_of_q4` | `hQ4`（p2 内部） |
| (3,1,0) Q4 桥 | `nliKcblrqcR0_3_1_of_htauq` | `hlpfan : LpFan`, `hlpineq : LpIneqs`, `htauq`, `htauq_f`, `hsplit`（经 K1 `kcQ4PerDart_of_htauq`） |
| (1,2,0) p3 版 | `nliKcblrqcR0_1_2_of_certs` | `hp3 : CertifiedIneqHolds "4667071578"`、`hQ4`（p2 + p3 node 原子内部） |
| (2,1,0) p3 版 | `nliKcblrqcR0_2_1_of_certs` | `hp3`、`hQ4`（p2、p3、azimp_lo 内部） |
| (1,2,0) 全桥 | `nliKcblrqcR0_1_2_of_htauq_certs` | `hlpfan`, `hlpineq`, `hp3`, `htauq`, `htauq_f`, `hsplit` |
| (2,1,0) 全桥 | `nliKcblrqcR0_2_1_of_htauq_certs` | 同上 |
| False (3,1,2) | `nliKcblrqcFalse_3_1_2_of_q3` | `hQ3`（p1、azimp_lo、`Tame9a` 内部：`kcTau5_lo`/`kcTausumHi_std`） |
| False (3,2,1) | `nliKcblrqcFalse_3_2_1_of_q3` | `hQ3`（同上） |
| False (4,1,1) | `nliKcblrqcFalse_4_1_1_of_q3` | `hQ3`（p1、`Tame9a` 内部） |

p3 消费链：`hp3 : CertifiedIneqHolds "4667071578"` →（defeq，探针
`Probe/CheckDefEq.lean` 已验证）`lpIneqStatement_086` →
`kcAtomP3_of_certified` → `−0.724 ≤ kcTau3 − 0.507·kcAzim3`（逐三角 dart
`hp3` 实例 + `dart_tau_eq_taum`/`dart_azim_eq_dihY` + 均值）。`hp3` 仍可由
`nliLp_4667071578`（未来真证）或编排者其它供给直接实例化；本模块**不导入**
`nliLp_4667071578`，`sorryAx` 不进入任何定理（见 Evidence `#print axioms`）。

## 4. 验证（全部在 lane 池，`lean -j 1 --threads=1`，单进程 + 3 槽信号量）

- `Kepler/Nli/Kc/Q3Q4PerDart`：RC=0（09:04:14–09:04:22）
- `Kepler/Nli/Kc/Q3Q4RowWiring`：RC=0（09:06:21–09:06:28）
- `Kepler/Nli/Kc/Q3Q4RowWiring2`：RC=0（09:12:34–09:13:18，含 Q4 全桥两枚）
- 三个日志：`error` 计数 0；`sorryAx` 计数 0；每条 `#print axioms` =
  `[propext, Classical.choice, Quot.sound]`（共 3 + 14 + 11 = 28 条声明）。
- 冻结形状探针 `Probe/FrozenShape.lean`：16 条冻结陈述逐字转录，用 split 文件
  的（仍 sorry 的）定理作项，RC=0 ⇒ 转录与冻结类型 defeq 一致（16/16）。
- 组合 import 探针 `Probe/AllThree.lean`：三模块同时 import，RC=0，代表定理
  axioms 仍标准三。
- 主仓 `git status --porcelain`（排除 `??`）= 空；`git apply --check patch.diff` PASS。

## 5. 边界与未闭项

- **不改** `NliKcblrqcSplit.lean`（16 条 `:= sorry` 原位保留）；接线到 split 由编排者另闸。
- **D1 债仍在**：`htauq`/`htauq_f`/`hsplit` 是显式前提（w3 的 S3/S4 在飞；收线时
  主仓 `a2b1129c1` 的 S3 注记显示 `tau_eq_taum` 仍 BLOCKED，S4 待办）；S4 落地后
  K1 可去掉这些前提，`_of_htauq*` 可改为无条件，本模块陈述无需改。
- p3 `4667071578` 的 Lean 侧仍 sorry（`Nli.lean:5439`），本车道按要求只作前提传，
  未 import `nliLp_4667071578`，`#print axioms` 已证明无 sorryAx 传播。
- 根面 `#print axioms Kepler.the_kepler_conjecture_e2e` 不受影响（三模块未被
  `Kepler.Final` 闭包 import；纯新增）。
- 车道池事故记录（已修复）：`cp -cR .lake/packages <dest>` 首次落成
  `packages/packages` 嵌套（导致 lake 触发一次 fresh clone）；已把子树移正并
  重建 mathlib olean 路径。主仓池只读，未被写。池内 5 条 pre-existing symlink
  （4 条 shadow + batteries README）已按「池开池 0 symlink」规则替换为 CoW 实拷贝。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器（按 §3/§4 由编排者跑）。

## 6. 复现

```
/tmp/kc-q3q4-bridge-w1/scripts/compile_lane.sh Kepler/Nli/Kc/Q3Q4PerDart
/tmp/kc-q3q4-bridge-w1/scripts/compile_lane.sh Kepler/Nli/Kc/Q3Q4RowWiring
/tmp/kc-q3q4-bridge-w1/scripts/compile_lane.sh Kepler/Nli/Kc/Q3Q4RowWiring2
```
（脚本 = 3 槽信号量 + PPID=1 自检 + 单进程 `nice -n 19 lake env lean -j 1 --threads=1`，
池 = lane 内 `.lake` CoW 拷贝。）快照另附 `scripts/compile_lane.sh` 与
`probes/{CheckDefEq,FrozenShape,AllThree}.lean`（探针源码，供复跑）。
