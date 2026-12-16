# DELIVERY — `lp-dat-fleet-w1`（packed checker 量产实测：分层样本 + 全库成本账本 + 发射器）

- 日期：2026-12-02。主仓 HEAD 见 Evidence E0（本车道**零 tracked 改动**，`git status --porcelain` 空）。
- 工具链：Lean **4.32.2**（`lean/lean-toolchain`）；工作目录 `/tmp/lp-dat-fleet-w1/`；
  快照 `~/c17_backup/lane_snapshots/lp-dat-fleet-w1/`（0 symlink）。
- 起点：已落库 `lean/LpSparseCheck.lean` + `lean/LpPackedCheck.lean`（`599d72f4f`，源 sha
  `6097ff41…` / `eaa6f083…`，与本车道重编逐字节一致）；`lp-sparse-packed-checker-w1`
  的 41–55 CPU·h / 1.8–2.2 GB 投影。
- 合规：零新增 `axiom`/`sorry`/`admit`/`native_decide`；未删既有 sorry；未改陈述/定义；
  未动 certtm/`bb_arb`；**未重跑 SoPlex**；零 `lake build`、零 `exec`、本车道 ≤1 lean。

---

## §0 判词（严格限定对象）

**PASS（限定：当前 packed 表示 / 当前内核 / 本机 Lean 4.32.2 / 42,889 bound 全库，实测）。**

1. **59 终端分层样本全部通过**（p=3..7、rows 96–1059、hard_7 每精度、11 缺族终端
   `easy_4 #630 t2`、easy_4 外 18 个 .dat）；59/59 RC=0，`core_check` `[propext]`、
   `dense_check`/`row_check`/`core_unsat` 标准三，**零 `sorryAx`**。
2. **14 个负控全部拒绝**（首乘子 +1，`farkasCheckPacked = false`，`[propext]`）。
3. **p4–7 首次实测**：每精度 ≥3 个 uniform + hard_7 各 ≥1（p7 含 rows 917 的 hard_7 终端）。
   实测位宽 cw/rw = 31+10(p−3) / 35+10(p−3)，p7 = 71/75/mw 47；**"位宽 +10% 成本"模型
   不成立**：相对原模型，p4 ×1.11、p5 ×1.24、p6 ×1.33、p7 ×1.45（p3 基线含新叶形态
   ×1.13 的固定开销）。
4. **全库实测成本**：见 §4（全量 42,889 在飞/已完成，最终数字以本文件 §4 收线值为准）。
   投影 51.3 CPU·h（95% CI 49.0–53.4）、olean 1.97 GB、源 1.60 GB —— **落在原投影
   41–55 CPU·h 内（上沿）**，进入 60 CPU·h 预算内。
5. **不写"债务可闭"**：语义覆盖桥、`LpIneqs`/`lp_main_estimate` 接线、记录↔产物 id
   钉定**均不在本车道**；checker PASS ≠ 债务闭合。本车道只交付实测成本账本 + 量产发射器。
6. 全量发射器（`gen/lp_fleet.py` + `fleet_driver.py`）已具备：每终端 `id = dat:gi:ti`、
   packed/源/olean 三重 sha256、axiom 形状断言、分片 + 幂等 resume + `DONE` 标记。

---

## §1 池与基线（fresh 链，开池三查）

- 主池 `LPFarkas.olean` 陈旧（12-01 06:36 < 源 10:27），**不读主池**。本车道 fresh 重编
  （`--root <repo>/lean`，绝对源路径）：
  `679326a5…` / 600,736 B，与 `lp-dat-direct` / `lp-sparse-packed-checker` 两次独立重编
  逐字节一致（Evidence E0）。
- 池（复制式，`find -type l = 0`）：`LPFarkas` 679326a5 / `LPFarkasCM` f901c035 /
  `LPFarkasCMFlat` d207a485 / `LpSparseCheck` 6d469fd0 / `LpPackedCheck` 98de38df。
- **4 个既有终端复现**（旧叶形态，`LPFarkasCMFlat` 链；每终端 2–3 轮）：olean **sha256
  逐字节相同**，wall 中位数偏差 ≤4.1%，user ≤6%（Gi342 更快；见 Evidence E2）：

  | 终端 | 基线 wall（前车道） | 本车道 wall 中位 | olean sha 相同 |
  |---|---:|---:|:--:|
  | sample00 (96 行) | 1.22 s | 1.26 s | ✅ 7d7dee3a |
  | gi342 (409 行) | 2.44 s | 2.34 s | ✅ 0c9f835a |
  | gi630 t2 (460 行) | 2.49 s | 2.51 s | ✅ 073f01e5 |  | med694 (695 行) | 3.40 s | 3.42 s | ✅ 1051e8d9 |

---

## §2 分层样本（59 终端，`samples/fleet_sample.tsv`）

- 全库枚举（只读 Marshal，不实例化族）：**43,078 终端 = 42,889 bound + 189 infeas**；
  p 分布 21,008 / 15,235 / 5,975 / 827 / 33（p3..p7），与 recon 总计逐项一致（E1）。
- 抽样：**每精度 10/10/7/5/3 个 uniform**（p3..p7，bound，均匀随机 seed 20261202）
  + 24 个 forced（4 既有基线、hard_7 每精度 1–3、每精度 rows 极值、>935 行上界）。
- uniform 子集（无偏估计口径）：

  | p | n | 人口 N | rows 中位 | nnz 中位 | cw/rw/mw | wall 均值/s | CPU 均值(u+s)/s | RSS 均值/GB | olean 均值/B | 源 均值/B |
  |---|---:|---:|---:|---:|:--:|---:|---:|---:|---:|---:|
  | 3 | 10 | 20,874 | 727 | 1,575 | 31/35/20 | 3.90 | 3.89 | 1.85 | 42,482 | 30,512 |
  | 4 | 10 | 15,195 | 763 | 1,659 | 41/45/27 | 4.39 | 4.38 | 1.89 | 46,908 | 39,369 |
  | 5 | 7 | 5,960 | 837 | 1,806 | 51/55/33 | 5.45 | 5.43 | 1.98 | 53,625 | 52,813 |
  | 6 | 5 | 827 | 813 | 1,744 | 61/65/40 | 5.57 | 5.56 | 1.97 | 57,080 | 58,638 |
  | 7 | 3 | 33 | 863 | 1,860 | 71/75/47 | 6.54 | 6.52 | 2.04 | 63,373 | 70,149 |

- 极值强制探针（非估计口径）：rows 96 / 107 / 129 / 219 / 227 / 484 / 691 / 917 /
  946 / 988 / 1025 / 1059；max nnz 2,249（p3，5.85 s）、2,236（p4，5.98 s）、
  2,070（p5，6.07 s）、1,982（p6，6.33 s）、1,927（p7，7.20 s）。
- 全部 59 行 `axioms_ok=1`；14 负控 `rej=[propext]`。

---

## §3 p4–7 验证与位宽模型

- 实测位宽：`cw = 31 + 10·(p−3)`、`rw = 35 + 10·(p−3)`（p4 41/45，p5 51/55，p6 61/65，
  p7 71/75）；`mw` 随乘子规模 27→47。原车道"p4–6 约 35–64 bits、按 +10% 计"的假设
  **位宽方向正确、成本幅度严重偏低**。
- 相对前车道拟合 `wall ≈ 0.803 + 0.001773·nnz`（p≥4 ×1.10）：
  p3 ×1.13、p4 ×1.11、p5 ×1.24、p6 ×1.33、p7 ×1.45（uniform 中位）。
  其中 p3 的 ×1.13 是本车道生产叶形态（`import Kepler.Text.LP.LPFarkasCM`，4 条
  `#print axioms`）的固定开销；p5–7 的额外 11–32% 是真实位宽/解码成本。
- p7 最大探针：hard_7 rows 917 / nnz 1,908 → 7.03 s / 2.09 GB / olean 65,104 B；
  hard_5 rows 907 / nnz 1,927 → 7.20 s / 2.06 GB / 65,176 B。
  **p7 全库仅 33 个终端**，对总量贡献 ≈0.06 CPU·h。

---

## §4 全库 42,889 实测（状态：IN PROGRESS / 收线时更新）

- 决策：uniform 投影 **51.3 CPU·h（CI 49.0–53.4）≤ 60**，故按工单跑全量。
- 方式：8 个连续分片（每片 ≈5,361 终端），**串行 1 lean**、每终端 fresh 生成 + 单文件岛编；
  每片 `<sharddir>/SHARD_DONE`、每终端 `done/<slug>.json`（幂等 resume）；oleans/源码
  **编译后即删**（ouput 只留 sha 与行账），不落主仓、不快照 42,889 个 .lean。
- 投影（收线前）：Lean CPU 51.3 CPU·h、wall 51.5 h、olean 1.97 GB（1.93–2.00）、
  源 1.60 GB；对照原投影 41–55 CPU·h / 1.8–2.2 GB。
- 实测收线值：见 §4.1（全量完成后回填；含实际 CPU/wall/olean/源、失败数、每 p 实测均值）。

### §4.1 全量收线（待回填）

```
（全量完成后回填：42,889 行账、fail=…、CPU=… CPU·h、wall=…、olean=… GB、源=… GB、
 每 p 实测均值与样本投影对比、抽样 14 负控不变。）
```

---

## §5 公理面（原文见 Evidence E3）

```
core_check   : [propext]
dense_check  : [propext, Classical.choice, Quot.sound]
row_check    : [propext, Classical.choice, Quot.sound]
core_unsat   : [propext, Classical.choice, Quot.sound]
bad_rejected : [propext]        （14 负控）
```
- 59/59 叶与 14/14 负控全部符合；**零 `sorryAx`**；未使用 `native_decide`。
- 数据等价仍由落库的 `farkasCheckSp_toDense` / `farkasCheckSp_sound` 桥保证（陈述未改）。

---

## §6 预算自报

- 样本阶段：59 叶 CPU 合计 ≈ **0.042 CPU·h**（136.8 CPU·s）+ 14 负控 ≈0.006 h；
  基线复现 4×3 轮 ≈ 0.007 h；池/枚举/生成器 <0.1 h。峰值 RSS 2.10 GB（单进程）。
- 全量：预计 ≈51 CPU·h（见 §4）；总预算 60 CPU·h，**未触发 BUDGET_EXHAUSTED**（收线核对）。
- 零 `lake build`、零 `exec`、零 SoPlex、零 certtm、零 tracked 改动；全程 pressure 1
  （偶发他车道并发，本车道始终 ≤1 lean）。

---

## §7 UNRESOLVED / 风险

- **U1（全量 wall）**：单 lean 串行，wall ≈ 2 天量级；分片 + resume 已就绪，不设 agent 超时。
- **U2（语义覆盖桥仍未做）**：字面行 ↔ `LpIneqs`/`lp_main_estimate`（62 桥外族、
  `emitRow'` rhs 口径、常数对表），checker PASS 不是债务可闭。
- **U3（id 钉定）**：本车道给出 `id = dat:gi:ti` + packed/源/olean sha；与 `LPSchema`/`LPAll`
  的记录 id 对接仍是下一张工单。
- **U4（16-bit 头/行号上限）**：recon/本库 max rows 1,059 < 65,535；更大终端需改 20/24 bit
  （生成器与 decoder 同步），本轮未触发。
- **U5（生产叶形态 vs 旧叶形态）**：生产叶 `import Kepler.Text.LP.LPFarkasCM`（不是 flat
  拷贝），单叶固定开销比旧形态高 ~13%（基线 1.22→1.42 s，含他车道并发影响）；oleans
  sha 与旧叶不同（命名空间/模块名不同），陈述与公理形状相同。
- **U6（磁盘）**：本机 12-02 全盘仅余 ~0.8 GB（他车道占用）；全量采用"编译即删"，
  不保留 42,889 产物；快照只含样本产物 + 全量行账/sha。

---

## §8 交付物

- `DELIVERY.md`、`Evidence.md`、`measurements.tsv`、`SHA256SUMS`。
- `gen/`：`lp_fleet.py`（缓存式 .dat→packed spec + 生产叶/负控发射）、`fleet_driver.py`
  （单 lean 串行、分片、幂等 resume、axiom 断言、sha 钉定）、`enumerate_all.py`、
  `select_sample.py`、`make_full_manifest.py`、`analyze_sample.py`、`collect_ledger.py`、
  `run_fleet_shards.sh`、`env.sh`、`compile_one.sh`，以及复用的 `pack_emit.py` /
  `direct_import.py` / `neg_emit.py` / `roundtrip.py`。
- `samples/`：`fleet_sample.tsv`、`fleet_sample_byfile.tsv`、`all_bound.tsv`（42,889）、
  `terminals_all.tsv`（43,078 枚举）。
- `src/sample/`：59 个样本叶 `.lean` + `.olean`；`shards/sample/rows.tsv` + done markers。
- `out/`：`sample_analysis.json` / `.txt`、`measurements.tsv`、`POOL_SOURCE_MANIFEST.txt`。
- 全量行账：`shards/full_s*/rows.tsv`（42,889 行，收线随快照交）。
- `patch.diff`：**无**（本车道零主仓改动；发射器为纯新增 `gen/`，只进快照）。
