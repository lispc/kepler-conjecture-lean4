# DELIVERY — 车道 `wt1-phaseb-data-w1`（wt1 Route B 全量数据 + 接线规格）

> 零 Lean / 零编译 / 不占槽 / 主仓 tracked 零改动。工作目录 `/tmp/wt1-phaseb-data-w1/`，
> 交付快照 `~/c17_backup/lane_snapshots/wt1-phaseb-data-w1/`。
> 纪律：`PYTHONHASHSEED=0`、全精确 `Fraction`、无 float 数学断言（float 只出现在
> `*_dec` 人读列）；反常数字独立复核（PR-55）；每完成一区即 sync（PR-57）。
> 预算：**≈1.7 CPU·h**（A 树复现 93 s + A 认证 ≈11 min 墙钟×6 进程 ≈ 1.0 CPU·h +
> B ≈2 min + C ≈5 min + D/E 文档与复算 ≈20 min；Python 6 并发，无 Lean）。

## 1. 覆盖表

| 区 | 任务 | 状态 | 产出 |
|---|---|---|---|
| **A** | 9 外层叶（15866–15874）完整终端树复现 | **完成**（597 pass / 588 glue / 0 cell_false / 1779 evals；与 2026-11-24 前车道 `terminals_15873/15874.json` **逐字节相同**） | `data/tree_nodes.json`（1,185 节点全树）、`out/terminals_*.json` |
| **A** | 597 终端全量 D11 精确有理证书 | **完成 597/597**（无一失败；6,989 认证叶；最薄 `D11.hi = −1.53e-6`） | `data/terminals_all.tsv`、`data/leaves_exact.json`、`data/failures.tsv`（仅表头）、`data/margin_stats.json`、`data/slot_signs.json` |
| **A** | m4=0 区（15866–15872，7 叶，480 终端）**全量首次** | **完成**（5,890 叶；含 40 个 Δ 跨零 + 11 个 Δ<0 全域终端） | 同上 |
| **A** | 失败清单 | **无失败**（`failures.tsv` 只有表头，机器可查） | 同上 |
| **A** | margin 分布（NliKit 叶检查 K 对照） | **完成**（D11_hi / width / 叶数 分位数 + 分区分组） | `data/margin_stats.json` |
| **B** | 136 权威掉落盒 D11 证书 | **完成 136/136**（全部一击直闭，`n_leaves = 1`） | `data/drop_boxes_cert.tsv`、`data/drop_leaves_exact.json` |
| **C** | 冻结 selectedBox 六载荷比对 | **完成**（**4/10 冻结常量不 sound**；D11 槽 OK） | `data/frozen_payload_check.tsv/.json` |
| **D** | wt1 债陈述侦察 + 接线 spec | **完成** | `WIRING_SPEC.md`（含缺口清单 G1–G8） |
| **D'** | （spec 缺口补料）3 条 1D 边义务数据 | **额外完成**（`hE00/hE01/hE11` 全可闭；E00 真余量 5.11e-5） | `data/edges_cert.tsv/.json` |
| **E** | 数据接口规格 | **完成** | `INTERFACE.md` |

## 2. 主数字

### 2.1 A 区（597 终端）

| 指标 | 值 |
|---|---|
| 终端数 | **597**（= 110+113+45+73+37+34+68+60+57，与归因表逐叶一致） |
| m4=0 / m4=1 | 480 终端 / 5,890 叶；117 终端 / 1,099 叶 |
| D11 认证叶总数 | **6,989**（每终端 p50 = 10，max = 80） |
| 闭合率 | **597/597 = 100%**（`D11.hi < 0`） |
| `D11_hi` 分位 | p0 −3.91e-2 / p50 −1.26e-3 / p95 −6.32e-5 / p99 −1.22e-5 / max **−1.53e-6** |
| 真实 `D11`（盒中心） | [−6.12e-2, −3.67e-2]，p50 −4.92e-2 |
| 括线宽 | p50 9.42e-2，max 1.37e-1（主成分 = `DIHCDD` 的 `g_C` 灵敏度） |
| Δ 分类 | pos 546 / straddle 40 / neg 11（其中 6 个是 f2 命中，5 个是 f1 命中但 Δ<0） |
| matan 分支需求 | 6,734 叶全正（正支够用）；255 叶跨零，204 叶含整段负（需负支 `atanh` 套件） |
| kink 分盒终端 | 80（认证叶已按 y4 = 63/25 强制分盒） |

### 2.2 B 区（136 掉落盒）

136/136 闭合、单叶直闭；`D11_hi ∈ [−4.45e-2, −2.88e-2]`；全部 `Δ>0`。
即掉落根因是**一阶 `marginFold` 括线**（Route E 的 mem_sharp matan 形态），
D11 路线对它们毫无压力。

### 2.3 C 区（冻结六载荷）

| slot | 结论 |
|---|---|
| `second[1][1]`（D11） | **OK**：紧括线 [−6.8389e-2, −1.9418e-2] ⊆ 冻结 [−7.458813e-2, −1.271863e-2] |
| 其余 5 个 Hessian 槽 | 冻结区间含采样真值（本车道 jet 更松；`LOOSE_BOX`） |
| `value`, `first[0]`, `first[1]`, `first[2]` | **不 sound**：分别漏 1.54e-5 / 5.15e-4 / 1.65e-4 / 2.15e-4（盒内真值出界） |

`value` 的判据有双独立证据：解析 mpmath 与 audited base-200 x-DAG 引擎在
(hi,lo,lo) 角一致到 1e-13（+5.4772927e-3 ∉ 冻结下界 5.48625e-3）。
⇒ `SelectedLeafEvidence` 的 `value_eq/first_eq` + `value_mem/first_mem`
不可同时满足（与已修的 `wt1c2-opendomain` 缺陷**独立**）。**Route B 不应使用该合同**，
见 WIRING_SPEC §6。

### 2.4 D 区（接线）

* 债 = `Assembly.lean:431 nliCell3QZECFICwt1 : bank_QZECFICwt1 := sorry`；
  消费链 `nliCell3Bank → nliPackNonlinearNonOx3q1h → TheNonlinearInequalities
  → 主定理`。
* 落点 = `Wt1TowerTower.bank_QZECFICwt1_from_tower` 的 `hP1`（`w1F2 ≤ 0` 全盒）
  + 3 条边。**P1 数据已全量**（§2.1）+ **3 条边数据已全量**（E00/E01/E11 全可闭）。
* 缺口（WIRING_SPEC §5）：G1 6,989 条叶定理；G2–G4 matan 正支/负支/D1-D2 括线
  套件（负支库里没有，必须新写）；G5 588 glue + 9 根阶梯覆盖 + bank 盒包含；
  G6 3 条边证书（E00 需锐括）；G7 kink 分盒；G8 冻结合同不建议用。

### 2.5 D' 区（边义务，额外）

| 边 | 子盒 | 最紧下界 | 备注 |
|---|---:|---|---|
| E00 (y5=y6=2) | 69 | **+4.08e-6** | 真值 min +5.11e-5 @ y4≈2.51969（贴 kink）→ 全塔最紧一条 |
| E01 (y5=2, y6=2hminus) | 64 | +7.87e-3 | 舒适 |
| E11 (y5=y6=2hminus) | 64 | +1.56e-2 | 舒适 |

## 3. 方法论与独立复核（PR-55）

1. **前置发现（转录 bug）**：本车道引擎独立重转 `Wt1TowerDeriv` 公式时，用
   mpmath 点值交叉验证抓出**两个真实 bug**（此前车道未暴露，因它只在 m4=1 区抽样）：
   - `lfun` 系数：`lfun h = 63/13 − 50/13·h`，故 `lfun(y/2) = 63/13 − 25/13·y`；
     点值实现里错成 `63/13 − 25/13·(y/2)`（因子 2，`value/first` 偏 ~0.07）。
   - `sol0 = 3·arccos(1/3) − π`（`PackingAuto2.sol0`），点值实现里漏了 `−π`
     （`K1` 从 0.644 变 −0.108，`w1F2` 点值全错）。
   两处修正后，`selftest.py all` = **0 violations**。
2. **d4 槽的括线纪律**：`d4_A/B/C = s(C−s)` 在 y5/y6/y4 上**不是单调**（对 s 是凹
   二次），此前车道的「角点」形态在该轴不 sound。本车道改为**精确 min/max**
   （min 在端点 C=C_lo；max 在端点或顶点 s=C_hi/2），并加断言
   「紧化槽 ⊆ 朴素 autodiff 槽」（86 终端 × 16 槽，0 违例）。
3. **h0cut 分支**：m4=0 叶（y4 ≥ 2.52）的 `lfun(y4/2)·h0cut y4·DIHCDD` 项**恰为 0**
   （`nb21_h0cut_lfun_vanish` + `lfun(h0)=0`），m4=1 叶保留；**跨 kink 的盒
   （80 终端，y4 微跨 2.52）强制先分盒**——此前车道只做 m4=1 抽样，没遇到。
4. **matan 负支**：`t<0` 时 `matan t = Σ u^{2i}/(2i+1)`（`u=√(−t)`，全正项 + 尾界）；
   `matanD/matanDD` 用矩形积 + 小参数 Taylor 尾界（`|t|≤3/4`）+ 正支 antitone 交。
5. **四路独立验证**（`scripts/selftest.py`，0 violations）：
   ① 点值：matan/matanD/matanDD 在 7×7 个（正/负/跨零）区间扫掠 × 21 点；
   ② `quad_sC_minmax` vs 400×100 网格；
   ③ 紧化 slot ⊆ 朴素 autodiff（86 终端 ×16 槽）；
   ④ 终端叶 D11 括线 ⊇ 采样点（12 终端 × ~30 点，含最薄 12 叶复检 0 违例）；
   另有 `value` 的 base-200 DAG 第二独立路复核。
6. **最薄叶专项复检**：对 `D11_hi` 最薄的 12 个叶各取 7 个内点，mpmath 40 dps 直算
   `w1F2` 全部落在括线内（真值 −4.5e-2 … −5.5e-2，与 hi ≈ −2e-6 的差距全部来自
   括线宽度而非真值贴零）。

## 4. 未覆盖 / 边界

1. **没有 Lean 侧任何东西**（本车道零 Lean）：6,989 条叶定理、588 glue、9 根覆盖、
   3 条边证书、matan 三支括线套件全部未生成（缺口清单见 WIRING_SPEC §5）。
2. **边义务只给数据**，未做 Lean 形态；`E00` 的 kernel 余量（真值 5.11e-5）比本
   车道的 Python 括线能给出的（4.08e-6）更需要锐化。
3. **136 掉落盒的坐标逐字取自源 JSON**（base-200 显示串）；若重发 Lean shard，
   须按原生成的向外舍入口径重建源盒（本车道未改源数据，已在 INTERFACE §4 标注）。
4. **不做**（§7.2 口径）：本交付不是「bank 已证」、不是「wt1 已解决」；它证明的是
   「P1 + 3 边的**数据面**全量可闭」，以及「缺的是 Lean 生成层 + matan 负支套件」。
   没有做任何预算型/阈值型 NO-GO 判词。
5. 5 个「f1 命中但 Δ<0」终端（15866 RRRRLR 等）在 P1 层同样闭合；但它们让
   P1 不能假设 `Δ ≥ 0`，因此 **Lean 侧必须带负支 matan**（§3.3/§2.1）。

## 5. 交付物清单

```
DELIVERY.md                 本文件
WIRING_SPEC.md              债陈述/归约/glue/缺口（Route B 关闸清单）
INTERFACE.md                数据格式 + 生成器消费约定 + 括线算法规格
data/terminals_all.tsv      597 终端总表（精确有理盒 + D11 + 分支 + 叶数）
data/leaves_exact.json      6,989 认证叶（生成器主输入）
data/margin_stats.json      D11/宽度/叶数分位 + 分区分组
data/slot_signs.json        每叶 matan 分支需求
data/tree_nodes.json        1,185 节点 glue 树（588 内部节点）
data/failures.tsv           失败清单（空，仅表头）
data/drop_boxes_cert.tsv    136 掉落盒 D11 证书
data/drop_leaves_exact.json 136 盒原始记录
data/frozen_payload_check.tsv/.json   冻结六载荷比对
data/edges_cert.tsv/.json   3 条 1D 边义务
out/cert/term_*.json        597 份原始认证记录（含全精度原始有理）
scripts/                    引擎 + 认证 + 报表 + 自测（可全量复跑）
logs/                       树复现与全量认证日志
SHA256SUMS                  全量校验
```

## 6. 复跑

```bash
cd ~/c17_backup/lane_snapshots/wt1-phaseb-data-w1
shasum -a 256 -c SHA256SUMS
PYTHONHASHSEED=0 python3 scripts/selftest.py all    # 4 路健全性（0 violations）
PYTHONHASHSEED=0 python3 scripts/report.py          # 三张表从 out/cert/ 重建
PYTHONHASHSEED=0 python3 scripts/certify_drops.py   # 136 盒
PYTHONHASHSEED=0 python3 scripts/edges_cert.py      # 3 条边
PYTHONHASHSEED=0 python3 scripts/frozen_payload.py  # 六载荷
PYTHONHASHSEED=0 python3 scripts/dump_tree.py       # 全树（≈95 s）
```
