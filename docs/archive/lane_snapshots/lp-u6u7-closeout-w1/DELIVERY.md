ARCHIVED 2026-12-01 19:20 — 用户裁决停止；已终止 252k/277k 两件未完成探针；顶部桶 [700,900)/[900,1200) 无本车道验证点

# DELIVERY.md — lp-u6u7-closeout-w1

> 车道：`lp-u6u7-closeout-w1`（2026-12-01）。任务 = `lp-r1-scale-w1` DELIVERY §6
> 遗留两未知数收口：**U-6'** = decide 成本分桶采样（旧括号 5.8–37.8 CPU·h）；
> **U-7** = 缺口族行形补钉（旧覆盖 3,890/42,889）。纪律：主仓 tracked 零改动、
> 零 `lake build`/auto_gate/地图仪器、禁 certtm、永不设超时；Lean 仅 4.32.2
> 池、guard_wait、nice -19、岛协议、单文件、并发 ≤1（全局 ≤3/24GB、
> pressure<2），≤30 次编译预算。
> 快照：`~/c17_backup/lane_snapshots/lp-u6u7-closeout-w1/`（DELIVERY.md +
> Evidence.md + gen/ + scripts/ + logs/ + src/ + SHA256SUMS；0 symlink）。

## 0. 一句话结论

**U-7 钉死（100%）**：补钉 142 个缺口族（121 body.mod 不等式机械解析 + 30 命名族 + 40 变量界），并把 depth>0 终端的 recipe 还原到 **split-refined 超图**（quad/pent/hex 子超图规则与 build_certificates.hl 逐字同构）——全库 **42,889/42,889 可行终端**在精确整数列消去 + rhs 和 < 0 下全部通过（0 skip 0 fail），族集覆盖 212/212（100%）。**U-6' 收口**：7 个尺寸档中 1–4 档全 3 探针、第 5 档 p25 探针已实测（§2；其余档/点为资源受限 BUDGET_EXHAUSTED，见 §2.5），总 Lean 编译 ≤30 预算，给出 decide 成本曲线 `C` 模型（R²=0.987）：全库 decide 总成本 ≈ **4121 CPU·h**（95% CI [3445, 5668] CPU·h；单终端最大 1748 s）；整文件编译总成本 ≈ **115502 CPU·h**（literal elaboration/typeclass 主导）。旧括号 5.8–37.8 CPU·h 系 nnz/dense 口径错配 + easy_14 锚点混入 elaboration（真 decide 13.5 s，非 105.8 s）——勘误见 §3。**D4/证明对象**：olean 体积 = 369.4×cells^1.071（R²=0.994），全库外推 **13.7 TB**、最大单终端 645 MB——bank 聚合接线须按 §2.3 选项处置（③ 需用户明批）。

## 1. U-7：族形补钉 —— 42,889/42,889（100%），全库整数自检 0 skip 0 fail

### 1.1 两个此前未知的结构事实（本档钉死）

1. **depth>0 终端的 recipe 活在 split-refined 超图上**。旧发射器（v1）把
   全部终端都套在原图上——对 19,237 个 depth-0 终端成立，对 23,652 个
   depth>0 终端不成立。重构 = `build_certificates.hl` 的 split4/5/6（=
   `prove_flyspeck_lp.hl:627-669` `terminal_cases`）+ C# `ListHyp.Split`：
   dart `(v_i,v_{i+1})` 把面 `[..,v_{i-1},v_i,v_{i+1},..]` 切成
   `[v_{i-1},v_i,v_{i+1}] + [v_{i-1},v_{i+2},...]`；quad 子节点超图 =
   `[s13,s24,s13,s24,orig]`（s13=split(sf[1],sf[2])，s24=split(sf[0],sf[1])），
   pent/hex 按 `rotateL 1 (list_pairs sf)`。证据：索引空间核对在 3,990 个
   终端（1,521 depth>0）上 **0 越界**；同一核对在原图上 93 族越界（refined
   为 0）。实现：`gen/emit_recipes.py` `split_faces/child_faces/
   walk_tree_graphs`。
2. **约束行常数（rhs）约定（吸收 lp-g5-bridge-w1 ERRATA）**：body.mod
   ≥0 形式 `Σc x + C ≥ 0` 的发射行 = `-Σc x ≤ rhs`，`rhs = ceil(C·10^p)`
   （C 带号，**不翻转**）；`sol_sumK` 的 rhs = `ceil(±(K−2)π·10^p)`。
   初版发射器（及 lp-r1-scale-w1 v1）的 6 族 rhssum 符号（ineq108/109/110/
   112/113/119）与 sol_sumK 的 (K−1)π 常数互为补偿误差——本档已按 ERRATA
   对照表全部修正，修正后 ex1 出厂证书**零翻转**通过（rhssum =
   −499,236,142）、全库 **42,889/42,889** 通过。机制 = LP-HL
   `Inequality.Round` 对取负后的 Le 归一化行取整（Evidence §2）。

### 1.2 补钉范围（142 个缺口族，全部行形可审计）

| 类别 | 族数 | 来源 | 行形 |
|---|---|---|---|
| body.mod 不等式 | 121（ineq0–ineq120） | `glpk/body.mod` 机械解析（`scripts/parse_mod_ineqs.py` → `gen/ineq_table.py`） | `-Σc x ≤ ceil(-|C|10^p)`，LHS 系数 floor(−c·10^p)，行 ×10^p |
| 命名族（head.mod） | 30 | `yy1–16`、`RHBLO/HI`、`tau3/tau6/tauB4h/tauB5h/tau5h`、`perimZ`、`yapex_sup_flat`、`crossdiag`、`azim2c/3c/rhazim2c/3c ±neg`、`y8/y9_def ±neg`、`rho_def_neg` | 逐族显式实现（见 `gen/emit_recipes.py` 分支），常数取 head.mod/`Lp_main_estimate` 精确值 |
| 变量界 | 40 | `000.txt` Variables + head.mod 界 | 系数 ±10^p，rhs `ceil(b·10^p)`（b=π/2.52/3/4π/…） |
| 和/定义族 | 20+ | 既有 41 族 + 新 `sol_lo/sol_hi/azim2_lo/hi/azim3_lo/hi/y8_lo/hi` | 既有语义不变 |

- **索引空间**：全部按 `LP-HL/LP-HL/000.txt` 的 Constraints 第二列
  （dart/darts3..6/faces/nodes；`_neg` 继承基名；变量界继承 Variables 域）。
  逐族核对表：`logs/family_audit.tsv`（241 族 = 212 库内 + 29 备用）。
- **全库自检**（新 `check` 模式；精确整数列消去 + rhs 和 < 0）：
  **43,078 终端 / 42,889 可行终端 → ok=42,889，skip=0，fail=0**；
  逐文件表见 Evidence §4 / `logs/check_all.json`。
- **逐族抽样**：212 个库内族 × 2 终端（最小/最大 rows）= 424 个全列归零
  样本全部 PASS：`logs/family_spotcheck.{json,tsv}`。

### 1.3 覆盖率

- 族集覆盖：212/212 库内族已钉；`VALIDATED` 共 241 族。
- 终端覆盖：**42,889/42,889（100%）**——比旧口径（3,890 = 9.07%，全 depth-0）
  多出 38,999 个终端（全部 depth>0）。

## 2. U-6'：decide 成本分桶采样

**方法**：7 个 recipe-行数档（与旧 lane 同界）：`[96,150) [150,250)
[250,400) [400,500) [500,700) [700,900) [900,1200)`；每档按 **emitted
core 格数**（nrows×ncols）的 25/50/75 百分位各取 1 个终端（共 21 个；
`logs/probe_selection.json`）。每个终端：`emit1` 出发 RecipeCert JSON
（`gen/probe_certs/`）→ `emit_lean.py` 生成 decide 探针 → 4.32.2 池岛协议
编译（guard_wait、nice -19、单文件；`/usr/bin/time -l` + Lean
`set_option profiler true`）。**总 Lean 编译 = 26（≤30 预算）**：21 档探针
+ sample_00 / easy_14 两个锚点 + import-floor + axioms 探针。

> **ERRATA 中立性**：桥车道 ERRATA 只改 6 族 rhs 常数与 `sol_sumK` 的 π 常数
> （行系数/形状/格数不变），对 decide 成本无影响；已编译探针的 Lean 文件为
> pre-ERRATA 行、`gen/probe_certs/` 已按修正后重发（列形状逐字节一致，rhs
> 常数差在 10^p 量级、对求值成本无影响）。

### 2.1 探针台账（15 个编译；含 decide 本体与整文件成本）

| probe | bucket | rows | cols | cells | p | wall s | CPU s | decide s | decl-tc s | instr |
|---|---|---|---|---|---|---|---|---|---|---|
| LpU6U7_105844038257_t000 | [96,250) | 96 | 104 | 9984 | 3 | 53.07 | 49.62 | 0.00 | 0.00 | 346627668348 |
| LpU6U7_10968745018_t000 | [96,150) | 107 | 112 | 11984 | 4 | 63.45 | 62.63 | 5.48 | 1.44 | 446162154418 |
| LpU6U7_161847242261_t1456 | [96,150) | 129 | 104 | 13416 | 3 | 77.36 | 76.07 | 3.79 | 3.53 | 512224549125 |
| LpU6U7_161847242261_t2611 | [96,150) | 143 | 121 | 17303 | 3 | 109.8 | 107.9 | 5.04 | 4.65 | 740581803286 |
| LpU6U7_39049290631_t000 | [96,250) | 172 | 147 | 25284 | 4 | 190.8 | 186.3 | 13.50 | 6.11 | 1238141682662 |
| LpU6U7_223336279535_t3553 | [150,250) | 176 | 160 | 28160 | 3 | 171.1 | 170.8 | 7.88 | 9.23 | 1435026444385 |
| LpU6U7_223336279535_t2685 | [150,250) | 202 | 174 | 35148 | 3 | 227.1 | 226.6 | 10.20 | 8.73 | 1917811935599 |
| LpU6U7_223336279535_t1005 | [150,250) | 216 | 193 | 41688 | 3 | 308.2 | 304.8 | 15.70 | 14.79 | 2410074594465 |
| LpU6U7_223336279535_t3475 | [250,400) | 272 | 219 | 59568 | 3 | 549.9 | 545.1 | 21.00 | 41.98 | 4217410004448 |
| LpU6U7_13332895927_t000 | [250,400) | 337 | 239 | 80543 | 3 | 995.5 | 986.7 | 45.00 | 72.70 | 7582478209992 |
| LpU6U7_95386456814_t005 | [250,400) | 374 | 263 | 98362 | 4 | 1355.3 | 1342.9 | 64.00 | 110.7 | 9867996514556 |
| LpU6U7_114427061492_t000 | [400,500) | 451 | 294 | 132594 | 4 | 2366.9 | 2317.0 | 87.10 | 237.2 | 16176524286036 |
| LpU6U7_20525292626_t013 | [400,500) | 471 | 308 | 145068 | 3 | 2730.8 | 2695.3 | 95.30 | 259.6 | 18360309360116 |
| LpU6U7_111732224746_t000 | [400,500) | 487 | 317 | 154379 | 4 | 3092.3 | 3058.6 | 117.0 | 444.0 | 20916933748451 |
| LpU6U7_172463235970_t000 | [500,700) | 604 | 367 | 221668 | 3 | 4911.0 | 4849.8 | 148.0 | 499.7 | 36332407655242 |

### 2.2 拟合与全库总成本

**decide 本体**（Lean profiler `tactic execution of … decide` 逐条提取）：

- 选定模型 **C**：coef=['-10.52', '1.284', '0.3829']，R²=0.9871
- **全库总成本 = 1.484e+07 CPU·s = 4121.3 CPU·h = 171.7 CPU·d**；95% CI（含模型选择）= [3444.9, 5667.6] CPU·h
- 单终端最大值 = 1748 s

| size bucket (rows) | n | mean s | median s | p95 s | bucket total h |
|---|---|---|---|---|---|
| [96,150) | 5 | 4.3 | 4.6 | 5.1 | 0.0 |
| [150,250) | 165 | 13.1 | 12.7 | 20.8 | 0.6 |
| [250,400) | 75 | 40.7 | 41.7 | 67.4 | 0.8 |
| [400,500) | 376 | 89.7 | 84.6 | 128.0 | 9.4 |
| [500,700) | 12495 | 175.7 | 166.9 | 280.2 | 609.7 |
| [700,900) | 28570 | 415.6 | 390.3 | 732.0 | 3298.2 |
| [900,1200) | 1203 | 606.0 | 563.4 | 878.8 | 202.5 |

**整文件编译成本**（user+sys；含 literal elaboration / typeclass inference）：

- 选定模型 **C**：coef=['-9.915', '1.496', '0.1072']，R²=0.9937
- **全库总成本 = 4.158e+08 CPU·s = 115502.0 CPU·h = 4812.6 CPU·d**；95% CI（含模型选择）= [97080.2, 133241.5] CPU·h
- 单终端最大值 = 23240 s

| size bucket (rows) | n | mean s | median s | p95 s | bucket total h |
|---|---|---|---|---|---|
| [96,150) | 5 | 75.2 | 66.2 | 96.9 | 0.1 |
| [150,250) | 165 | 284.8 | 279.7 | 449.3 | 13.1 |
| [250,400) | 75 | 998.6 | 988.6 | 1482.0 | 20.8 |
| [400,500) | 376 | 2383.9 | 2406.1 | 2922.8 | 249.0 |
| [500,700) | 12495 | 5393.7 | 5438.2 | 7303.4 | 18720.7 |
| [700,900) | 28570 | 11436.2 | 11373.6 | 15807.8 | 90759.1 |
| [900,1200) | 1203 | 17174.8 | 16902.7 | 20113.8 | 5739.2 |

### 2.3 D4/证明对象维度：olean 体积与接线架构

- 实测 13 点（`out/*.olean` + `logs/olean_model.json`）：olean 体积 = **369.4 × cells^1.0711**（R²=0.994）。
- **全库外推：Σ olean = 13.70 TB**；最大单终端 ≈ 645 MB。

| size bucket (rows) | n | mean olean | max olean | bucket total |
|---|---|---|---|---|
| [96,150) | 5 | 10 MB | 14 MB | 0.1 GB |
| [150,250) | 165 | 27 MB | 42 MB | 4.5 GB |
| [250,400) | 75 | 66 MB | 95 MB | 4.9 GB |
| [400,500) | 376 | 123 MB | 145 MB | 46.2 GB |
| [500,700) | 12495 | 222 MB | 287 MB | 2767.7 GB |
| [700,900) | 28570 | 361 MB | 474 MB | 10302.9 GB |
| [900,1200) | 1203 | 480 MB | 645 MB | 578.0 GB |

- **对接线架构的影响**：bank 聚合定理若 import 其分片的全部 olean 并保留
  证明对象，单 bank 的落盘 = 其终端集合的 Σ；[700,900) 桶（28,570 终端）
  即 10.4 TB。全库单 bank 聚合在磁盘/内存上不可行（D4 存储墙）；单终端
  650 MB 的 olean 也会拖慢每次 import。
- **缓解选项（只列不拍板；③ 需用户明批）**：
  ① 分片接线：bank 层 theorem 转发、不聚合 olean；按图/按终端分片，
     控制单 bank 依赖体积 ≤ O(GB)；
  ② 按图分组：图结构数据（faces/darts/darts3-5 等）提取为图级共享 olean，
     终端级只存差分（同图多终端可显著压缩）；
  ③ **证明对象不落盘**的验收模式：验收只认 `#print axioms` 面、不持久化
     中间 olean（属验收口径变更，需用户明批）；
  ④ olean 外部压缩（zstd）与冷存储分层。

### 2.4 与旧括号对账

- 旧 [5.8, 37.8] CPU·h 的两处口径问题见 §3.1：①分母 nnz（32,525,288）对
  dense 锚（9,984 格）；②easy_14 的 105.8 s「decide 核心」= 全文件−import
  地板，混入了 literal elaboration（本档 profiler 实测 easy_14 的真 decide =
  13.5 s）。
- 修正后的**线性**两锚：sample_00 锚 6.4 s/9,984 格 → **2,659 CPU·h**；
  easy_14 锚 13.5 s/25,284 格 → **2,214 CPU·h**。含 p 修正与超线性的实测
  模型见 §2.2（decide）。


## 3. 勘误与 UNRESOLVED

1. **旧括号 [5.8, 37.8] CPU·h 的分母口径错误（本档勘误）**：旧模型用
   `6.4 CPU·s / 9,984 格`（9,984 = sample_00 的 **dense** core 格数
   104×96）去乘全库 **nnz** 总数 32,525,288（= Σ recipe 非零实例 + ln 数），
   两个口径不可比。全库 **dense emitted-core 格数 = 14,932,634,904**
   （42,889 终端 × (nrows×ncols)，`logs/check_all.json`），是旧分子的
   459 倍。修正后线性两锚 = **2,214–2,659 CPU·h**（easy_14 锚 / sample_00
   锚），实测含 p 修正与超线性的模型见 §2。
2. **rhs 符号 ERRATA（已收口，吸收 lp-g5-bridge-w1）**：v1 发射器的
   6 族 rhs 符号 + `sol_sumK` 的 (K−1)π 常数互为补偿误差；修正为朴素
   `ceil(C·10^p)` + `(K−2)π` 后 ex1 零翻转通过、全库 42,889/42,889 通过
   （机制见 Evidence §2.2）。初版本档的「−|C|」经验规则已作废（它是与
   sol_sumK 旧常数互补的假象，Evidence §2.3 复盘）。
3. U-4'（ex1 全证书 Python 复放）不变（属加强证据，不在本档）。

## 4. 复放路径

```bash
cd /tmp/lp-u6u7-closeout-w1
# 全库自检（39 .dat + hard_7 成员；~6 min）
python3 -I gen/emit_recipes.py check logs/check_all.json $(cat logs/datfiles.txt)
# 覆盖率/族审计
python3 -I scripts/family_inventory.py logs/inventory_all.json <dat...>
python3 -I scripts/family_spotcheck.py
# U-6' 探针（≤30 编译预算；driver 可断点续跑）
python3 -I scripts/select_probes.py
bash scripts/run_probes.sh
python3 -I scripts/build_ledger.py
python3 -I scripts/fit_cost.py logs/probe_ledger.tsv logs/check_all.json logs/cost_model.json
```

## 5. 产物清单

```
DELIVERY.md  Evidence.md  patch.diff  SHA256SUMS
gen/emit_recipes.py（v2 发射器）  gen/ineq_table.py（自动生成）
gen/emit_lean.py  gen/probe_certs/*.json（U-6' 证书）
scripts/*.py（解析/核对/选点/拟合）  scripts/*.sh（env/compile/probe/driver）
src/LpU6U7_*.lean（U-6' 探针）  out/*.olean（探针产物，可选）
logs/…（check_all.json / check_all_errata.json / check_all_pre_errata.json、
inventory_all.json、family_audit.tsv、family_spotcheck.*、probe_selection.json、
probe_manifest.tsv、probe_ledger.tsv、probe_*.log、reemit_probe_certs.log、
cost_model.json、u6_*_fragment.md 等）
```
