# DELIVERY — `c549-accchain-batch-w1`（P1 批处理：C549 Acc 链 pilot，2026-11-30）

车道：`c549-accchain-batch-w1`；用户 2026-11-30 批「P1 批处理 = 复用已落库的 Acc 链 都做」。
工作区 `/tmp/c549-accchain-batch-w1/`；本交付 `~/c17_backup/lane_snapshots/c549-accchain-batch-w1/`。
**主仓 tracked 零改动**；**冻结 kit 未改**（SHA `aed63e5f…`）；**不落库、不 push**。

## 0. 结论（一句话）

**A/B 两件 NO-GO（钉死对象）、C 一件 GO（实测替代）、D 一件 PAUSE_COST**：
直接复用已落库 NLI6 `foldTopIsB`/`checkNLI6AccRoot` 于 QitnpeaKit6 形式的 C549 叶是
**结构性不匹配**（证书类型/DAG 算子/语义层/终端四重，§GATE-2）；把独立叶批成
「一串叶一个 decide」**不降低实测成本**（叶间无共享计算 ⇒ kernel 可加：chain2 = 1.03× of
2 standalone；单 decide 串行化 standalone 的并行 elaboration；RSS 线性 +4.56 GB/叶）；
**实测 GO 的替代 = compact 单叶 / 单文件多叶**：3 叶 standalone **129.6–145.5 CPU·s**、
8 叶单文件 **1104.60 CPU·s = 138.1/叶** vs 老形 **485.75–557 CPU·s/叶**（**3.3–4.3× CPU**，
同陈述；rc=0；全部标准三）。**CPU·h 口径赢；3 槽 wall 口径与老形持平、老形略快 1.1–1.3×；
chain 在两种口径下都输**。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `GATE.md` | 判词 + 结构性不匹配逐条（file:line）+ 实测表 + 全案外推 + 复现 |
| `DELIVERY.md` | 本件 |
| `lean/AccProbe1.lean` | 角叶 `0 < slackQ6 leafJet` 单 kernel decide 探针（标准三） |
| `lean/C549CompactCorner.lean` | 角叶 compact standalone（= 1125 standalone；namespace `C549N1`，theorem `corner_compact_pass`；rc=0/标准三） |
| `lean/C549CompactStandalone1747/1526.lean` | 两片浅叶 compact standalone（rc=0/标准三） |
| `lean/C549Chain2.lean` | 2 叶单 decide chain（rc=0/标准三） |
| `lean/C549Multi8.lean` | 8 叶单文件、每叶 1 decide（rc=0/16 探针标准三） |
| `lean/C549Chain4/8.lean` | 4/8 叶单 decide 源（**未编译**：内存外推超 24 GB 护栏，见 GATE §5） |
| `work/emit_c549_leaf.py` | 叶发射驱动（复用 `lean/scripts/qitnpeaemit/emit_leaf_v2.py`，未改库） |
| `work/compactify.py` | emitted 36,891 行 → compact 1,36x 行（删 per-channel 引理；v 链保留；4 VBr 改 kernel decide） |
| `work/assemble_chain.py` | k 个 compact 叶体 + 1 个合取 slack decide + k 个 pass 定理 |
| `work/compile.sh` | 4.36 岛协议编译（`guard_wait` + `/usr/bin/time -l`） |
| `work/run_all.sh` | 复跑：岛 → 发射 → compactify → 组装 |
| `work/measurements.json` | 全部实测数字（机器可读） |
| `logs/` | 每件 `.log`（rc/time/RSS）+ `.log.out`（0 error + `#print axioms`）+ `.log.time` |
| `emitted/` | 8 叶 emitted/compact/standalone/chain 源（复跑产物，见 SHA256SUMS） |
| `SHA256SUMS` | 全交付文件哈希；`find -type l` = 0 |

## 2. 实测（本机 12 hw.ncpu / 36 GB；wall 受在飞车道争用，CPU=user+sys 为主）

- **compact standalone 三叶**（同批自测）：1125 角叶 **145.48 CPU·s** / 277.09 s / 7.42 GB；
  1747 浅叶 **129.55** / 137.91 s / 7.68 GB；1526 浅叶 **130.67** / 144.20 s / 7.66 GB。
  三者 rc=0、0 error；`#print axioms`（pass + slack）= **`[propext, Classical.choice, Quot.sound]`**。
- **老形角叶**（mv2 参考）：485.75 CPU·s（427.93+57.82），75.88 s，7.42 GB；
  P0 同机同批 111/180/201/332 = 544–557 CPU·s / 122–153 s / 7.43–7.47 GB。
- **单 decide 真值**（预编译 def）：`0 < slackQ6 leafJet` = 35.46 CPU·s / 36.44 s / 7.53 GB
  （含 84 MB olean 导入）。
- **unary 包含 VBr**：j81 25.12 / j82 26.73 / j84 30.57 CPU·s，各 ~5.7–7.0 GB（probe 含 import）。
- **chain2**（1125+0，一个合取 decide）：**299.64 CPU·s**（289.22+10.42）/ 543.74 s wall / **11.98 GB**；rc=0、0 error；`chain2_slack` + 2 pass = 标准三（chain2b）。
- **multi8（8 叶单文件，每叶 1 decide）**：**1104.60 CPU·s = 138.1/叶** / 1281.62 s wall
  （0.83 核）/ **8.78 GB**；rc=0、0 error；8 叶 = 角叶 1125 + 浅叶 1747/1526/502 + 0/111/1049/1140；
  16 条 `#print axioms`（8 slack + 8 pass）全 = `[propext, Classical.choice, Quot.sound]`。
- **chain k 的 CPU 可加性**：chain2 = 299.64 CPU vs 2×145.48 = 290.96 ⇒ **1.030×**（无跨叶共享）；
  RSS 11.98 GB vs 7.42 ⇒ **+4.56 GB/叶**（线性）⇒ k=8 ≈ 39.6 GB、k=16 ≈ 76.1 GB，**超过 24 GB 护栏**。
  单批 decide 只省 import/头（~3–5 CPU·s/叶），却把 k×35 CPU·s 的 slack 串到一个核上；实测
  chain2 271.9 s/叶 vs multi8 160.2 s/叶（即便 CPU 归一仍慢 ~1.7×）。
- **wall vs CPU 口径**：老形 485.75–557 CPU·s/叶但 2,116 条轻声明并行到 4–6.4 核（76–153 s/叶）；
  compact 只吃 ~0.8–1.0 核（130–160 s/叶）。⇒ **CPU·h 口径 compact 省 3.3–4.3×；3 槽 wall 口径二者
  持平、老形略快 1.1–1.3×；两种口径下 chain 都输。**

## 3. 全案外推（1,753 叶）

- 老形：**237–271 CPU·h**；3 槽 wall ~19.7–22.6 h（4 核/叶假设；轻载 75.9 s 下界 ~12.3 h）。
- compact 单叶 / multi8：**63.1–70.8 CPU·h**（3.3–4.3× CPU 改善）；3 槽 wall ~21.1–25.9 h（1 核/进程）。
- chain8/16：CPU/叶不降；wall ~271.9 s/叶（单 decide 串行）；RSS 线性外推 39.6–76.1 GB，
  **超过 24 GB 护栏 ⇒ 不可执行**（PAUSE_COST，非数学）。
- **建议**：CPU·h 口径用 compact 单叶/multi8；3 槽 wall 口径老形即可；**不要用 chain**。
  若要把「每叶 1 decide」做到极致 = NLI 证书格式重发射（新增 tag 10 atan +
  `dAtan`/`stepAtanBoxN`，~150–250 Lean 行 + Python 发射器），本车道未做（止损）。

## 4. 信任审计

- 零 `axiom` / `sorry` / `admit` / `native_decide`（新模块源码 grep 计数 0；`decide +kernel`
  均为 kernel decide）。
- `#print axioms`：`corner_compact_pass` / `leaf_slackQ_dec` / `chain2_slack` / `chain2_*_pass`
  = `[propext, Classical.choice, Quot.sound]`（原文见 `logs/*.log.out`）。
- 冻结 kit `QitnpeaKit6.lean` SHA = `aed63e5f11398568d6bd17ebe8e6c5bf998ac11794fec3dce0703f5939887a5c`
  （与主仓冻结件逐字节同）。
- 主仓 tracked 零改动（开工/收工 `git status --porcelain` = 空）。

## 5. 原始 rc / axioms 摘录（`logs/*.log*`）

```
# AccProbe1 (accprobe1b.log.out)
'...C549N1.corner_slackQ_decide' depends on axioms: [propext, Classical.choice, Quot.sound]
# compact corner (compact_corner.log.out), rc=0, 0 error
'...C549N1.corner_compact_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
'...C549N1.leaf_slackQ_dec'   depends on axioms: [propext, Classical.choice, Quot.sound]
# standalone 1747/1526 (rc=0, 0 error)
'...C549L1747.c549_leaf_1747_compact_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
'...C549L1526.c549_leaf_1526_compact_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
# chain2b (rc=0, 0 error)
'...chain2_slack'      depends on axioms: [propext, Classical.choice, Quot.sound]
'...chain2_1125_pass'  depends on axioms: [propext, Classical.choice, Quot.sound]
'...chain2_0_pass'     depends on axioms: [propext, Classical.choice, Quot.sound]
# multi8 (rc=0, 0 error): all 8 slack + all 8 pass theorems
'...multi8_<idx>_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'...multi8_<idx>_pass'  depends on axioms: [propext, Classical.choice, Quot.sound]
```

rc 原文：`compact_corner.log` `[13:47:31] rc=0`；`standalone1747.log` `[14:34:38] rc=0`；
`standalone1526.log` `[14:37:15] rc=0`；`chain2b.log` `[14:10:26] rc=0`；`multi8.log` `[14:32:02] rc=0`。
主仓收工 `git status --porcelain` = 空；交付目录 `find -type l` = 0。
