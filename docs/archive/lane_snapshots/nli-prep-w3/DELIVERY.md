# DELIVERY — 车道 nli-prep-w3（c5 级联收 leaf5/leaf0-2 + 条件单调性通道接线）

2026-10-27。基线 `6a8519e8f3f21c741e88f27a25d422ae9f127846`（BASE_COMMIT.txt）。
工作区 `/tmp/nli-prep-w3/repo`（clone；`.lake` 33G APFS 暖克隆自 w2）。
主仓 tracked 零改动。**开工时点 w2 的 GiFactorization.lean 尚未入主仓**
（git ls-files 零命中；HEAD 已推进至 6a8519e8，w2 基线 cbefd380 之后
A2 落 SF-58/la5-bank-w1）；本车道以快照正本构建该模块（见 §5）。

## 结论一览

| 项 | 结论 |
|---|---|
| 勘误（工具） | **w2 `gi_work/gi_interval.py` s2 转录 bug**（末项 −x6 应 +x6；Q1X/Q2X/dX 失真，区间**不含真值**——实证 leaf0c0s0s18 中心 Δ=315.9 ∉ [1.78,35.62]）。w2 的 77.1% 全谱定号率、pointwise minG 等一切走该区间器的数字作废；因式分解本身（sympy + Lean ring）不波及。w3 修复 + `gi_groundtest.py` 1800 项精确点对拍零 FAIL |
| 修正版前沿普查 | 1531 盒（1463 c4 + 68 c5）：Δ>0 一步 **81.6%**；all-6 G_i>0 **73.4%**；通道一步合格 **73.4%**（瓶颈从 Δ 移到 G）。逐叶：leaf6 94.6 / leaf7 98.8 / leaf8 100 / leaf5 75.9 / leaf4 83.0 / leaf1 84.1 / leaf0 62.7 / leaf2 52.7 (%) |
| 条件通道端到端 | **已通**：leaf0 12 盒 + leaf1 8 盒（Δ>0 ∧ G1..G6 因式形全正证书）⇒ rad2X 逐坐标严格递增 ⇒ **range 恰 = [rad2X(lo⁶), rad2X(hi⁶)]**（精确有理角点）。480 精确采样零违例；角点区间较 sound 朴素区间**紧 33–63 倍**；`chan_verify.py` 独立五重复核 **20/20 PASS** |
| 二分收敛（通道剩余盒） | naive 最宽坐标二分：8 盒中 5 盒 depth 4–6 全碎片合格、3 盒 depth 8 不收敛 ⇒ G/Δ 条件需 solver 自适应细分或敏感度引导分维，naive 分维低效已量化 |
| 勘误（交接账） | leaf5 开放 c5 子盒 **25 个**（cert 存在性），非 w2 交接的 12；c4 账 1182/349 复核一致。新增递归覆盖账 `ledger_cover.py`（leaf5 = 6 part 父盒，子盒 43 闭/25 开） |
| leaf5 收官 | 25 子盒 600k 重扫已启动；21:59–23:1x memguard 持续压制（A2 Bulk 长构建占 16–37% 空闲，全程 <50%），按规则等待，**0 cert 增量** |
| leaf0/1/2 | 231 开放盒 chunk 就绪（`_chunk_l012_open.txt`）；`extract_open.py` 级联器就位；同被内存闸压制 |
| GiFactorization 构建 | 锁内构建循环已挂（A2 自 17:06 持锁心跳活跃）；本波未获窗口（w2 同状，构建账续延） |
| leaf10/11 评估 | 见 §4：leaf11 StageA 解释跑本波实测启动（A2 压制下）；leaf10 建议 2 万叶采样发射 |
| 禁项 | 零 sorry/admit/native_decide 新增；主仓 tracked 零改动；无 git 操作（clone 除外）；每张账目前过独立复核（样例账 20/20） |

## 1. 勘误二详情（w2 gi_interval s2 bug）——本波最重要发现

- **发现路径**：通道样例的独立复核 V5（角点区间⊆朴素区间）在 12/12 盒上 FAIL
  → 追因 → Δ 朴素区间 [1.78,35.62] 不含盒中心真值 315.95 → dX 逐算子排查
  → s2 区间 [0.71,0.89] vs 真值 11.42 → 符号核对 → `sub(neg(x5),x6)` 应为
  `add(neg(x5),x6)`。
- **根因**：w2 从 sympy 形转录 s2 = x1−x2+x3+x4−x5**+x6** 时末项写错。
  gi_symbolic.py/gi_true.py（符号正本）与 Lean 模块（ring 全证）均正确，
  唯区间器错。
- **波及面**：Q1X、Q2X、dX（s2 的全部消费者）→ G1/G2/G4/G5/G6 因式形区间
  与 Δ 区间。w2 DELIVERY §1.4「78%」、gi_tightness 77.1%、gi_pointwise
  minG 数值均受染。**修复后**：leaf0 已闭盒 Δ>0 率从 6.1%→90.8%——
  bug 曾把 Δ 条件误判为近乎全域不可一步定号。
- **防线**：`gi_groundtest.py`（300 点 × 5 分量 + 50 点 × G 六式，1800 项
  sympy 正本逐位对拍，零 FAIL）已入快照；建议装配波把该测试列为
  区间器改动闸。

## 2. 条件单调性通道（任务件 3）——端到端样例通

链条（每环机械落地，样例账 `out_artifacts/chan_sample_leaf{0,1}.json`）：

```
盒 B（y-空间, 有理端点）
 → 因式形区间证书 Δ.lo>0 ∧ G_i.lo>0 (i=1..6)      [chan_gi.py, 精确有理]
 → ∂rad2X/∂y_i = 2y_i·G_i/(4Δ²) > 0 逐坐标严格递增
   （y1 维即 strictMonoOn_rad2X_y1；全 6 维即 MonoCorner restrict 望远镜）
 ⇒ range(rad2X, B) = [rad2X(lo,…,lo), rad2X(hi,…,hi)]  角点精确有理
```

- 样例：20 盒 × 24 盒内精确有理采样 = 480 点零违例；紧缩 33–63 倍。
- 独立复核 `chan_verify.py` 五重（盒一致/G 重算/Δ 重算/角点重算/ hull 包含）
  20/20 PASS。
- **Lean 接线（无需新定理）**：单维收口 = `strictMonoOn_rad2X_y1`；
  多维收口 = 仓库既有 `Kepler.Interval.MonoCorner.checkMonoCorner` /
  `MonoTree.monoTree_sound`（W7/W8）。G_i>0 证书 = rad2X 的 derivExpr
  定号证书闭式；Δ≠0 = DomOK 分母条件。装配波把 chan 证书行映射为
  checkPosTMHull/restrict 节点即可（处方见 APPLY §2）。
- 适用面：前沿 73.4% 一步可用；其余沿敏感维细分（点态 G/Δ 全正 + 连续性
  ⇒ 收敛，w2 已证；naive 分维低效已量化 §3.3）。

## 3. c5' 级联（任务件 1/2）

- **承接账加固**：leaf5 c5 三盒 verify_exact 独立抽检 189,320 叶全 PASS 零 FAIL
  （leaf5c0s0s0o4/leaf5c0s1s0o9/leaf5c0s1s3o1）。
- **leaf5**：25 开放 c5 子盒清单 `_chunk_leaf5_c5b.txt`；600k 重扫 worker
  已挂（run_c4.sh，nice -n 19 单进程）。内存窗口 21:59–01:50 未开
  （A2 W6Align Bulk 单文件 7.5h+ 构建，系统空闲全程 16–37% <50%），
  memguard 按规则等待，本波零 cert 增量（账面 1182/349 不变）。
  **`chain_leaf5.sh` 自动级联在岗**：worker 结束 → 未闭盒开放叶展开 c6 →
  300k → 循环 ≤3 tier → 逐 tier ledger_cover 记账。
- **leaf0/1/2**：231 开放盒 `_chunk_l012_open.txt`（86/78/67），级联器就绪，
  排 leaf5 之后。当前覆盖（w2 终态承接）：leaf0 228/314、leaf1 350/428、
  leaf2 189/256。
- 账目工具：`ledger_cover.py`（递归覆盖语义）+ `c4_ledger.py`（flat）。

## 4. leaf10/11 StageB 发射评估（stretch，任务件 4）——**实测完成**

| 件 | 叶数 | StageA 解释跑（本波实测） | StageB emit | decide 构建 |
|---|---|---|---|---|
| leaf11 | 9,856 | **9,856/9,856 PASS 零 FAIL**，≈21 min 墙钟（A2 压制，单进程 nice 19，峰值 RSS 4.9GB） | Base+Shard1..104（<60s） | 模块入树 Cleaf11/，锁内构建排队中 |
| leaf10 采样 s2000 | 2,432 | **2,432/2,432 PASS 零 FAIL**，≈21 min（同压制） | `--leaves=2000` 确定性采样复现同一子集，Base+Shard1..34（<60s） | 模块入树 Cleaf10/，锁内构建排队中 |
| leaf10 全量 | 74,976 | 未跑；外推 ≈31× s2000 ≈ 10.8h（当前压制）/ 2–3h（无压制） | — | — |

- **实测修正 w2 结论**：解释跑速率受 A2 压制时 ≈ 78 叶/min（leaf11 实测），
  与 w2 的 ~6 min CPU/3,392 叶（leaf12）一致量级；**emit 与 StageB 均非瓶颈**
  （两者皆 <60s）。**decide 构建叶/分钟**是最后一个未测数（等锁；
  build_w3.sh/build_w3b.sh 逐 shard 计时，获锁即补）。
- 落地配方（已在本波走通全链）：StageA `lake env lean --run <driver>.lean >
  raw`（stdout 头部有 `RUNG N out` 行）→ params 抽取（RUNG 头 + i PASS 行）
  → StageB `emit_lean.py <case> <cert> <out> --bbg --disj-gd --params=...
  --manifest=<StageA manifest> [--leaves=N 采样复现]` → Base/Shard 入
  `Kepler/Interval/Cases/CleafNN/` → 锁内构建。
- 输入源注记：leaf10/11 的 case/cert 在 w1 工作区
  （`/tmp/nli-prep-w1/cases/leafNN.json`、`out/leafNN_bare.json`）；
  w2 交接「params 已有」实为仅 leaf12 有，leaf11/leaf10-s2000 params 本波补齐
  （`out_artifacts/emit/`）。

## 5. GiFactorization 构建（w2 遗留首项）

- 模块源 = w2 快照正本（与 w2 工作区终版 byte-identical），已置
  本车道工作区 `lean/Kepler/Interval/Cases/GiFactorization.lean`（新增文件）。
- 锁内构建循环 6 次尝试挂后台（`out_artifacts/build_gi.log`）；
  A2 自 17:06 持锁（心跳活跃）。`lake env lean` 直检证据（w2 §1.3，
  rc=0 + 四探针标准三）继续有效；正式构建账开放。

## 6. 交付物清单（本目录）

- `DELIVERY.md`（本件）、`APPLY.md`、`PROGRESS.md`、`BASE_COMMIT.txt`、`MD5SUMS`
- `gi_work/`：gi_interval.py（**修**）+ gi_groundtest.py（**新，正本对拍**）+
  chan_gi.py / chan_verify.py（**新，通道**）+ frontier_stats_w3.py（**新**）+
  w2 遗产（gi_true/gi_symbolic/gi_pointwise/gi_frontier_all/gi_tightness +
  GiFactorization.lean 副本）
- `tools/`：extract_open.py（**新，通用开放叶展开**）+ ledger_cover.py（**新，
  递归覆盖账**）+ w2 遗产（run_c4/extract_c4/extract_c5/c4_ledger/
  verify_exact/gamma_guards/verify_c4*）
- `out_artifacts/`：chan_sample_leaf0.json / chan_sample_leaf1.json（样例证书账）+
  frontier_stats_w3.log（修正版普查）+ chan_conv_leaf0.log（二分收敛）+
  leaf11 发射件 + build_gi.log（构建账）
- `cases_res/c5/`：leaf5 25 子盒 600k 重扫 log/cert（随扫随存，本波内存受压量少）
- 工作区大件（不入快照，MD5 记账）：`/tmp/nli-prep-w3/cases/c4`（1532 盒）、
  `/tmp/nli-prep-w3/out/c4`（2710 件）、`/tmp/nli-prep-w3/repo`（含 .lake 33G）

## 7. 对下一波 / 装配波的接口

1. **区间器闸**：任何走 gi_interval 的数字先过 `gi_groundtest.py`（零 FAIL 才可用）。
2. 通道装配按 APPLY §2 映射；证书行生成器 = `chan_gi.py sample`（输出
   json 含 G/Δ 证书与角点值五字段，chan_verify.py 可独立复核）。
3. leaf5 收官与 leaf0/1/2 级联的执行序已排（chunk 文件就绪）；内存窗口
   <50% 时按规则等待，窗口开先 leaf5 后 leaf0/1/2。
4. w2 交接数字勘误两点（c5 开放 25 非旧账 12；区间型 77.1%→修正 73.4%/81.6%），
   引用时以本件为准。
