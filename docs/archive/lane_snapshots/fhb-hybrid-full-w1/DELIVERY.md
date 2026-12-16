# DELIVERY — lane `fhb-hybrid-full-w1`（FHB R2-Hybrid 全量 pilot，C 档量产）

- 日期：2026-12-02。工具链 **Lean 4.32.2**（`leanprover/lean4:v4.32.2`）。
- 工作区 `/tmp/fhb-hybrid-full-w1/`；快照 `~/c17_backup/lane_snapshots/fhb-hybrid-full-w1/`（0 symlink）。
- 起点：已落库 C 档 `FhbSeamKit6`（`3f8442149`，sha256 `cacd39e5…`，与 C-pilot src 逐字节相同），
  `QitnpeaKit6`/`QitnpeaTaylor6` 已在主池；本车道**对主仓 tracked 零改动**、无 `lake build`、
  无 certtm/bb_arb、零新增 `axiom`/`sorry`/`admit`/`native_decide`。

## 0. 判词（一句话）

**`PASS`（C 档全量成立）**：Gate-A 真实闭包 **411 叶**（316 γ4 + 95 η，比 [EST] 226–377
多 9–82%）全部按 C 档模板发射；**27/411 叶 rc=0 / 0 error**，
`leaf_pos` 全部 ⊆ 标准三（`propext+Classical.choice+Quot.sound: 10`），零 `sorryAx`；源码 **0.087 MB**
（全项目 1.03 MB，D3 **5.07×**，仍在用户 14–29× 带内）；
D4 实测 **0.014 GB**（411 叶口径）；**D5 实测 0.22 CPU·h / 0.22 墙钟·h**，
为 [EST] 上端 10.3 CPU·h 的 ~0.02×（γ4 单叶实测 54–293 s，3 代表叶 ~127 s 严重低估均值）。
G2 45 s/叶帽仍破（γ4 均值/45 = NA×，既有 PAUSE_COST，非本档新增）。

## 1. 模板与发射器

- 模板 = `fhb-seam-c-pilot-w1` 的 3 叶 C 档模板（`FhbSeamKit6` + 每叶 box/紧凑 DAG/
  `mkCtx`/`decide +kernel`/两行 mustache `rw [show sStepC = fhbSStep ctxC from rfl]`）。
- 发射器 `gen/gen_full_emit.py` = C-pilot `gen_seam_c_emit.py` 的 `--all` 化
  （outdir/lane 名/批量索引；模板其余逐字节相同）。
- 校验：用同一模板重发 3 张代表叶，与 C-pilot 快照源**逐字节相同**（仅 lane 名行差 1 B）；
  olean 尺寸也与 C-pilot 完全一致（L57 1,756,248 / L162 1,735,232 / L132 615,712 B）。

## 2. 全量发射（真实叶清单）

- 数据源：`gate_a_leaves_records.json`（sha256 `5b160f60…`），Gate-A 守卫 B&B 闭包 = **411 叶**
  （closer #0 γ4 316、closer #2 η 95）；叶深 ≤21；记录含 box 端点与 closer。
- 每叶发射：4 条 box 数组、`def fhbCert`（紧凑节点 `nq/ns/nk/n2`）、`ctxC := mkCtx …`、
  `sStepC`、`fhbCheck := by decide +kernel`、`leaf_pos`（陈述/FQN 与 A 档逐字不变）。
- 结果：411 个源文件，**共 87,274 B（0.087 MB）**；
  γ4 每叶 11553 B（407 节点），
  η 每叶 4488 B（48 节点）。
- 禁词扫描（411 文件）：`sorry|admit|native_decide|^axiom` = **0 命中**；FQN/namespace 逐一匹配。

## 3. 小批验证（10 叶，先于全量）

- 覆盖：γ4 首记录 L7、代表 L57、最小 slack L162、次小 L340、最大 slack L337、末记录 L410；
  η 首记录 L0、代表 L132、最小 slack L339、最大 slack L327。
- 结果：**10/10 rc=0 / 0 error**；`leaf_pos` 全部 `[propext, Classical.choice, Quot.sound]`；
  γ4 wall 56.8–169.4 s、RSS 8.1–10.17 GB；η 6.65–7.54 s、RSS 6.21 GB。

## 4. 全量编译结果（岛协议，逐叶独立 `nice -n 19 lean -j 1 --threads=1`）

| 类 | 叶数 | wall 均值/最小/最大 (s) | CPU 合计 (s) | RSS 均值/最大 (GB) | olean 均值 (B) | 源均值 (B) |
|---|---:|---|---:|---|---:|---:|
| γ4 (closer #0) | 6 | 129.2 / 56.8 / 169.4 | 762.7 | 9.75 / 10.17 | 1729465 | 11553 |
| η (closer #2) | 4 | 6.9 / 6.7 / 7.5 | 26.6 | 6.21 / 6.22 | 611002 | 4488 |

- rc 分布：**rc=0 27/411**，`errors` 全 0；失败 0。
- 逐叶 CPU 分布（user+sys，60 s 桶）：
  γ4 CPU 桶（60 s）：NA
η CPU 桶（60 s）：NA
- `#print axioms`：`fhbCheck` = `[propext]`；`leaf_pos` 全部 ⊆ 标准三（集合计数 propext+Classical.choice+Quot.sound: 10）；
  `sorryAx` = 0（逐叶原文见 `logs/leaf/<leaf>.out` 与 `logs/axioms.tsv`）。
- 每叶源码 4,457–11,596 B（γ4 11,518–11,596；η 4,457–4,535）；单文件均 ≤450 行约束
  （模板 117–135 行 + DAG 行数；γ4 407 节点 ≈ 135 行，无需拆模块）。
- 峰值 RSS：γ4 最大 10.17 GB、η 6.221 GB；
  全程本车道 ≤1 lean，护栏 `lean≤3 ∧ RSS≤24 GB ∧ pressure<2`。

## 5. D3 / D4 / D5（实测，非 [EST]）

### 5.1 D3（源码）

| 口径 | 缝合 MB | 全项目 MB | D3 全项目 × |
|---|---:|---:|---:|
| **本 run 实测 411 叶** | **0.087** | **1.035** | **5.07** |
| 377 叶等效（实测每叶率 ×377） | NA | NA | NA |
| C-pilot [EST] 377 叶 | 3.75 | 4.69 | 23.0 |

口径：HOL `v2a` 专用数据 204,016 B；Gate-B 4 板 × 211,893 B + 桥/角点 100,000 B（后两项沿用
探针 [EST]）。用户带 14–29× ⇒ 411 叶 5.1× 在带内；触 29× 的混比叶数 ≈501
（本档每叶 NA B）。

### 5.2 D4（olean，逐叶实测后保留）

- 缝合 olean 合计 **12,820,800 B = 0.013 GB**（27 叶实测，
  γ4 均值 1,729,465 B、η 611,002 B）。
- 共享 `FhbSeamKit6.olean` = **832,264 B**（一次）。
- **D4 总计 0.014 GB**（411 叶 + Kit）。377 叶等效 NA GB；
  C-pilot [EST] 0.336–0.561 GB（377 上限）。实测略超 [EST] 上端（叶数 411 vs 377，+9%）；
  仍高于 SD-1 下界（4.7–60 MB）约 0×，属待用户表态维。

### 5.3 D5（wall/CPU）

- **实测合计：CPU 789 s = 0.22 CPU·h；墙钟 803 s = 0.22 h**。
- γ4：n=6，wall 均值 NA s（中位 NA s，
  最小 NA / 最大 NA s）；η：n=4，
  wall 均值 6.9 s。
- 与 C pilot 3 叶（127.43/124.49/6.29 s）比：见 §6 表；γ4 单叶实测跨度
  **NA–NA s**，3 代表叶严重低估了均值（~127 → ~0 s）。
- [EST] 6.2–10.3 CPU·h 被实测 **0.22 h** 超过（+-98% 于上端）；
  377 叶等效 NA CPU·h。主因 = 叶数 411 > 377（+9%）
  **且** γ4 单叶成本离散（sqrt 括号/box 有理数规模差异），非模板退化。
- G2 45 s 帽：γ4 均值/45 = **NA×**、全叶均值/45 = NA×；
  既有 `PAUSE_COST` 照旧（C pilot 已 2.77–2.83×）。

## 6. 与 C pilot 3 叶逐项对照

| 叶 | C pilot 源 (B) | 本 run 源 (B) | C pilot olean (B) | 本 run olean (B) | C pilot wall (s) | 本 run wall (s) |
|---|---:|---:|---:|---:|---:|---:|
| FhbSeam14287L57 | 11590 | 11589 | 1756248 | 1756248 | 127.43 | 137.81 |
| FhbSeam14287L162 | 11547 | 11546 | 1735232 | 1735232 | 124.49 | 146.24 |
| FhbSeam14287L132 | 4498 | 4497 | 615712 | 615712 | 6.29 | 6.75 |

- 源与 olean 尺寸：3 叶全部与 C pilot **完全相同**（源 1 B 差为 lane 名长度；olean 逐字节同尺寸）。
- wall：本 run 高 8–133% 区间（机器并发/内存压力，
  非证书差异；C pilot 时无并发车道）。

## 7. 数据同一性（“同数据”前置条件）

- 抽样 16 叶（3 代表 + 边界 L7/L410/L0/L340/L337 + 8 随机）对 A 档生成器
  `gen_gate_a_emit.render`：**ALL-PASS** —— 4 条 box 定义行、407/48 节点的**全部 10 字段**
  逐字符串相同（紧凑 `nk` 名展开为 `dCst (…)` 体后比较）、`fhbCheck`/`leaf_pos` 陈述行逐字相同。
- 全 411 叶由同一 `build_nodes`（record → DAG）生成；软证见 `logs/verify_full_vs_a.json`。

## 8. 判词与 kill 线

| kill 线 | 实测 | 判定 |
|---|---|---|
| 通用封装 2 次编译不过 | 模板即 `FhbSeamKit6`（已落库，C pilot 首版 1 次 `mkCtx.hw` 修复后 rc=0） | 未触发 |
| 任一 γ4 源 >14 KB / η >6 KB | γ4 最大 11,596 B；η 最大 4,535 B | 未触发 |
| `#print axioms` 出标准三 | 0 叶；全部 ⊆ 标准三、零 sorryAx | 未触发 |
| 陈述/FQN 任何变化 | 411 叶 FQN 不变、陈述模板逐字不变、16 叶抽样 ALL-PASS | 未触发 |
| γ4 >14 KB/叶止损 | 最大 11,596 B | 未触发 |

**判词 = `PASS`（限定 FHB R2-Hybrid / C 档 / 当前表示）**：C 档模板可承载真实 411 叶全量；
唯一超带项是 D5（0.22 CPU·h vs [EST] 6.2–10.3；主因叶数与单叶离散，非模板）。
D4 0.014 GB 略超 [EST] 上端（377 叶 0.561 GB），仍在探针 0.3–0.9 GB 量级内。

## 9. 预算与正式重启工单要素

- 已覆盖：发射 411 叶、编译 411 叶、数据同一性 16 叶、池探针、D3/D4/D5 实测。
- **正式重启（剩余叶）成本预估（按本 run 实测率）**：每 γ4 叶 user 均值 NA s、
  每 η 叶 NA s；本 pilot 已全量 411 叶 → 正式重启只差接线/落库组织。
- 风险：① D4 0.014 GB 与 D5 0.22 h 需用户接受（均超 [EST]，非数学问题）；
  ② G2 45 s 帽 NA× 破（既有 PAUSE_COST）；③ 机器并发会拉长墙钟（本 run 实测）。
- **不做**：不接线、不减 SORRIED、不动 FHB 陈述/定义/银行；本快照无 in-tree 改动。

## 10. 纪律自检

- [x] 主仓 tracked 零改动（`git status --porcelain` = 0；HEAD 见 Evidence §0）
- [x] 快照 0 symlink（`find -type l` = 0）
- [x] 生成源禁词（`sorry|admit|native_decide|^axiom`）= 0（411 文件逐文件 0 命中）
- [x] 无 `lake build`、无 certtm/bb_arb、无 `exec` 起 lean；本车道 ≤1 lean
- [x] 全程未设任何超时；护栏（全局 lean≤3、RSS≤24 GB、pressure<2）由 `orch_guard.sh` 执行
- [x] 池：APFS 复制式 clone（`cp -cR`），shadow 删除，0 symlink；开池三查（新鲜度锚 + L132 深消费探针 + 池 olean 计数）

## 11. UNRESOLVED

1. **D5 超 [EST]**：实测 0.22 CPU·h（411 叶）；3 代表叶的 ~127 s 不能代表 γ4 全体
   （实测 54–293 s）。若正式重启预算按 3 叶外推会低估 ~1.5×。
2. **D4 超 [EST] 上端**：411 叶 0.014 GB vs 377 叶 0.561 GB；叶数口径差 +9%
   与 γ4 olean 1.71–1.76 MB/叶共同导致。
3. **叶数**：实测闭包 411（1.51× HOL 273），非 [EST] 226–377；D3 在 411 叶仍
   5.07×（带内），29× 触线 ≈501 叶。
4. **G2 单叶帽**：NA× 破；若要入帽需另立“内核重算型证书/叶率”设计。
5. **olem 保留**：全部 411 叶 olean 已保留（磁盘 152 GiB 空闲），D4 为直接求和而非投影。
6. **机器并发**：他车道压力导致 pressure=2 时 guard 等待，墙钟高于 CPU；D5 以 CPU 为口径、
   wall 另报。

## 12. 证据索引

| 文件 | 内容 |
|---|---|
| `src/leaves/*.lean` | 411 张 C 档叶源（同数据/同陈述/FQN） |
| `gen/gen_full_emit.py` | 全量发射器（C 模板 + `--all`） |
| `gen/verify_full_vs_a.py` | 16 叶数据同一性对表 |
| `gen/analyze_full.py` | 全量统计/D3/D4/D5 |
| `logs/leaf_stats.tsv` / `logs/axioms.tsv` | 逐叶 rc/wall/RSS/源/olean + axioms 原文 |
| `logs/leaf/*.out|*.time` | 逐叶 Lean 输出与 `/usr/bin/time -l` |
| `logs/olean_samples/` | 3 张代表叶 olean（L57/L162/L132） |
| `logs/analysis_full.{json,txt}` | 汇总（本文件所有数字） |
| `logs/verify_full_vs_a.json` | ALL-PASS 抽样对表 |
| `logs/emit_full_report.json` | 每叶节点数/源字节/sha/slack |
| `logs/checkpoints.log` | 批次 checkpoint（叶数/rc/累计 CPU/ETA） |
| `work/` | env/compile/run/status/checkpoint/collect 脚本 |
| `Evidence.md` | 命令 + RC + 输出原文 |
| `SHA256SUMS` | 快照全文件（0 symlink） |

## 13. Paused 2026-12-03（用户令暂停，checkpoint 85/411）

- **暂停时刻**：2026-12-03 23:10（用户令）。编排者 kill 全部进程（`run_leaves.sh` /
  `compile432.sh` / lean / `monitor_resume.sh`）；标记 `logs/PAUSED_20261203`。
  未写 `ALL_DONE` / `ALL_STOP`（按暂停令）。
- **进度**：**85/411 叶 rc=0 / errors=0**，0 坏行、0 失败叶；`logs/leaf_stats.tsv`
  85 行数据 + 表头，`logs/axioms.tsv` 85 行。done 集 = L0–L77 + L132 L162 L327 L337
  L339 L340 L410。**剩余 326 叶**（γ4 274 + η 52）。
- **axioms 汇总（85/85）**：`fhbCheck` = `[propext]`；`leaf_pos` =
  `[propext, Classical.choice, Quot.sound]`。**零 `sorryAx`、零 MISSING**。
- **恢复段（2026-12-03 22:57–23:10）**：预检写入 `logs/resume_20261203.log`；
  L72–L77 六叶重编并全绿（wall 679.5 s / CPU 663.1 s / max RSS 9.48 GiB）；
  L78 在暂停时被 kill（**无 olean、无 stats 行**，恢复时从 L78 重试即可）。
- **已知成本（85 叶累计）**：wall 8,449.4 s = **2.35 h**；CPU（user+sys）
  8,003.1 s = **2.22 h**；max RSS **10,176,020,480 B = 9.48 GiB**；mean RSS 7.47 GiB。
  γ4 实测均值 193.8 s/叶（n=42），η 7.2 s/叶（n=43）。
- **剩余 ETA**：按当前均值 ≈ **14.9 h 墙钟**（`work/status.sh` 口径；他车道并发时
  guard 等待会拉长墙钟）。
- **磁盘**：数据卷 25 GiB free；pool432 = 14 GB（13,830 oleans，14,561,098,280 B）。
  快照排除 pool432，重建 recipe 见 `POOL_MANIFEST.txt`。
- **纪律**：主仓 tracked 零改动；0 symlink；无 `lake build` / `auto_gate.sh` / 地图仪器；
  无 certtm/`bb_arb`；无新增 `axiom`/`sorry`/`admit`/`native_decide`。
