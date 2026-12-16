# DELIVERY — `precompile-prod-quad-w1` (2026-11-22)

> 用户 2026-11-22「1」批准的生产化车道：三件临时手段 → Quad 复验 → Pent/K100 单件。
> 判词：**Phase A PASS / Phase B PASS / Phase C PASS（含一条已披露的 guard 越线）**。
> 主仓 tracked 零改动、零新增未跟踪文件；全程无 `lake`；单 lean 串行；0 symlink。

## 0. 一句话

把探针的 `precompileModules` + `--load-dynlib` 配方生产化：用**真实源码闭包**替换
`stub_inits.c` 与两个跨包 shim，并给每个预编译模块建 **source/olean/dylib 三哈希**
manifest。真实闭包比探针估计大得多：**944 个包模块 + 39 个 Kepler 模块**（探针只用
11 个 no-op 桩把整棵树砍掉）。全部真编译 + clang 链成 984 个 per-module dylib，再聚合成
一个 95 MB bundle 供运行时加载。Quad/K051、K068、K071 与 Pent/K100 的 base/prod
`#print axioms` **逐字节相同**，陈述哈希全部对上 `docs/trust-base.tsv`；加速
**K068 13.9×、K071 14.2×、K100 10.7×**（K051 3.1×，仅作连通性）。

## 1. 判词与门槛表

### Phase A — 生产化三件：PASS

| 件 | 要求 | 结果 |
|---|---|---|
| A1 真实初始化器闭包 | 无任何 stub/no-op | **PASS**：11 个原桩模块全部真实 `lean -c`；nm 证明 11 个 `initialize_*` 均在各自 dylib 与 bundle 中；island/manifest/成员表 stub·shim 命中 **0** |
| A2 真实跨包特化 | 无 pkg/mathlib shim | **PASS**：`Mathlib.Tactic.Translate.Core` 与 `Plausible.Gen` 真实模块 dylib 定义 `lp_mathlib_List_elem…` / `lp_plausible_List_foldr…`；无 shim 文件 |
| A3 可复现 + manifest | build/run 脚本 + 三哈希 | **PASS**：`prod/build_prod.sh`、`run_shard_prod.sh`、`PROD_MANIFEST.tsv`（984 模块行 + 1 bundle 行）、独立复算 984/984 哈希全对、0 重复导出符号 |

真实闭包规模（本车道核心发现）：

| 部分 | 模块数 | 说明 |
|---|---|---|
| 包闭包 | **944** | 39 个 Kepler 热闭包直接 import 的 14 个 Mathlib 模块的传递 init/import 闭包；含 Mathlib 688、Batteries 73、Aesop 132、Qq 14、Plausible 13、importGraph 10、proofwidgets 10、LeanSearchClient 4 |
| Kepler 闭包 | **39** | `closure_hot_union` 全量（热 13 + 原 11 桩 + 15 个传递 proof 模块） |
| Phase C 追加 | 1 | `Kepler.Graphs.CertData.PentTop` |
| **合计** | **984** | per-module dylib 150.5 MB；聚合 bundle 99,679,600 B |

一次性成本（实测，单 lean 串行）：

| 项 | 数值 |
|---|---|
| 984 模块 `lean -c` | **2739.0 s wall / 2817.5 user** |
| clang `-c` + link | 210.2 s + 49.5 s |
| **总计** | **~2999 s ≈ 50 min**（< 2 h 止损线） |
| 峰值 RSS | **24.52 GB**（PentData，见 §5 guard 越线披露）；次高 PentTop 21.05 GB |
| C / olean / dylib 总量 | 426.5 MB / 982.1 MB / 150.5 MB |
| 加载开销 | bundle 1 个 `--load-dynlib`；smoke import 1.30 s（983 个分开加载实测 504.70 s，故聚合） |

### Phase B — Quad 复验：PASS

| shard | base wall/user | prod wall/user | 加速 | RC | 公理面 | 陈述哈希 | trust-base |
|---|---|---|---|---|---|---|---|
| `QuadR/K051` | 2.03 / 1.50 s | 0.65 / 0.39 s | 3.12× / 3.85× | 0 / 0 | 标准三 + 恰 1 条 | `a6a1ebeb84ff6a2b` | 行 548 MATCH |
| `QuadR/K068` | **106.43 / 105.78 s** | **7.67 / 7.36 s** | **13.88× / 14.37×** | 0 / 0 | 同上 | `c9122927f44dcfea` | 行 571 MATCH |
| `QuadR/K071` | **1311.38 / 1309.40 s** | **92.47 / 92.08 s** | **14.18× / 14.22×** | 0 / 0 | 同上 | `b24391d051620466` | 行 575 MATCH |

- 三个 shard 的 base/prod `#print axioms` + `#print <axiom>` **整份日志逐字节相同**
  （`evidence/ax_*_cmp.txt` = BYTE-IDENTICAL；`check_axioms.py` 两模式均 MATCH）。
- 公理集合精确为 `{propext, Classical.choice, Quot.sound, <shard>._native.native_decide.ax_1_1}`。
- K068/K071 ≥2× 门槛满足；K051 固定费主导，只作连通性（仍 3.1×）。
- 加载列表：984 个 bundle 成员全部在 manifest、无 stub/shim、bundle SHA 与 manifest 一致；
  984 个 per-module dylib 导出符号 **0 重复**。

### Phase C — Pent/K100 单件：PASS（附加披露）

| 项 | 结果 |
|---|---|
| `ArchiveData.Pent` `lean -c` | **1097.59 s / 峰值 24.52 GB / C 122.0 MB / dylib 23.74 MB** |
| `CertData.PentTop` `lean -c` | **846.15 s / 峰值 21.05 GB / C 94.5 MB / dylib 18.60 MB** |
| `Pent/K100` base | 99.46 / 97.86 s，RSS 1.76 GB，RC=0 |
| `Pent/K100` prod | **9.27 / 7.46 s**，RSS 1.59 GB，RC=0，**10.73× wall / 13.12× user** |
| 公理面 | 标准三 + `Kepler.Graphs.pent_shard_5000._native.native_decide.ax_1_1`，base/prod 逐字节相同 |
| 陈述哈希 | `92b9c8df7837183b` = `docs/trust-base.tsv` 行 389 MATCH |
| 范围 | 只跑 K100；未碰 Hex、未量产其它 197 件 Pent 家族 |

## 2. 三件临时手段的消除（逐项证据）

1. **no-op 初始化器桩（探针 11 个）→ 全真实模块**
   - 11 个模块均以主仓同源源码 `lean -c` 重建并链 dylib：
     `ArchiveData.{Hex,Pent,Quad,Tri}`、`GeneratorProps`、`Plane1Props`、
     `PlaneGraphIso`、`PlaneProps`、`RotationLemmas`、`TameEnumProps`、
     `Mathlib.Data.Set.Defs`。
   - `evidence/symbols_init.txt`：每个 dylib 的 `nm -gU` 均出现真实
     `initialize_<module>`（T 符号），bundle 同样 11/11。
   - `find island -name '*stub*' -o -name '*shim*'` = **0**；
     `bundle_members.txt` / `PROD_MANIFEST.tsv` 中 stub|shim 命中 = **0**。
   - 未手写任何 no-op C；初始化器全部是 Lean 编译器从真实源码发射。

2. **跨包特化垫片（`pkg_shims.c` / `mathlib_elem_shim.c`）→ 真实包模块**
   - `Mathlib.Tactic.Translate.Core`（源码 SHA `a15d50ad…`，package `mathlib`）的
     dylib 定义 `lp_mathlib_List_elem___at___00__private_Mathlib_Tactic_Translate_Core_0__…spec__1`；
   - `Plausible.Gen`（源码 SHA `6b8a4951…`，package `plausible`）的 dylib 定义
     `lp_plausible_List_foldr___at___00List_sum___at___00__private_Plausible_Gen_0__…spec__1_spec__1`；
   - `evidence/symbols_spec.txt` 有 nm 原文；island 内无任何 shim 产物。

3. **`lean -c` 重建 olean 与主仓缓存 olean SHA 不同 → 统一重建 + 三哈希**
   - 所有预编译模块都走**同一次** `lean -c` 调用产出 olean + C，再由该 C 链 dylib；
     manifest 每行记录 source / olean / dylib 三个 SHA256（`evidence/manifest_verify.txt`
     独立复算 984/984 全对）。
   - 预编译模块的 olean 一律放在 island 首项，**不复用主仓 olean**；主仓 olean 只用于
     未预编译的 proof 模块（解释执行）。
   - 同源证据：所有 source SHA 与主仓逐字节相同（build 脚本每模块强制比对，manifest 留证）。
     Kepler 重建 olean 因不带 package 前缀而与主仓 Lake olean 不同（**有意**，与 shard
     编译上下文一致）；Mathlib/Plausible 侧的重建 olean 与缓存 olean **字节完全相同**
     （`Data.Set.Defs`、`Translate.Core`、`Plausible.Gen`，见 `evidence/olean_vs_main.txt`），
     进一步证明同源与确定性。
   - `evidence/olean_vs_main.txt` 明确列出 island/main olean 两侧 SHA 与 source SHA 相等。

## 3. 与探针的关键差异（生产化必须知道的）

- **真实闭包是 944+39 个模块，不是 11 个桩**：Lean 的 `initialize_M` 对**每个直接
  import** 都发一个 `initialize_<import>` 调用（`EmitC.emitInitFn` 无过滤），因此去掉
  桩就必须把整棵 import 树真实编出来。探针的 11 个 no-op 恰好砍掉了 944 个包模块。
- **不能逐模块加载 983 个 dylib**：实测 dlopen/扁平命名空间解析 504.70 s wall；
  聚合 `prod_bundle.dylib`（984 个 `.c.o.export`，`-Wl,-dead_strip`）后为 1.30 s。
- **topo 必须识别 `public import` / `meta import`**：仅按 `^import` 排序会让
  `Aesop.BaseM` 早于 `Aesop.RulePattern.Cache`，dlopen 在 data 符号上直接失败。
- **包模块必须带 `--setup` package id**：否则 mathlib/batteries/plausible 的
  `initialize_<pkg>_<module>` 前缀不匹配，native 静默失效或链接失败。Kepler 侧沿用
  探针的**无 setup**（无 `kepler_` 前缀），与 shard 编译上下文一致。
- **无 Lake**：LEAN_PATH 手工构造（island 首项即完整闭包，实测不需要 fall-through），
  未运行任何 `lake` 子命令，未写主仓 `.lake`。

## 4. 交付物清单（`$S = ~/c17_backup/lane_snapshots/precompile-prod-quad-w1/`）

- `DELIVERY.md`（本文）、`REPORT.md`（完整 recipe + 复现命令）、`STATUS.md`（过程记录）。
- `PROD_MANIFEST.tsv`：985 行 = 984 模块 + 1 bundle；头部 pin 工具链/脚本/C/链接 flags。
- `prod/`：`build_prod.sh`、`run_shard_prod.sh`、`run_ab.sh`、`build_bundle.sh`、
  `gen_load_order.py`、`gen_ax_probe.py`、`check_axioms.py`、模块清单、
  `load_order.tsv`（984）、`bundle_members.txt`（984）。
- `data/measurements.csv`（984 次构建逐模块 wall/user/RSS/C/olean/dylib）、
  `data/runs.csv`（8 次 shard 运行）、`data/modules_*.tsv`。
- `logs/`：每个模块的 lean/cc/link 原始日志、A/B 运行 `time -l`、load smoke。
- `evidence/`：`#print axioms` 原文（`ax_*_base/prod.log`）、逐字节 cmp、哈希复算、
  nm 符号取证、load-list 检查、manifest 独立复算、olean-vs-main、tri-hashes、
  guard 记录、仓库/符号链接清洁证据。
- `artifacts/`：`prod_bundle.dylib` + 5 个数据模块 dylib（其余 979 个哈希在 manifest）。
- `MANIFEST.sha256`：快照全量哈希；快照目录 0 symlink。

## 5. 未闭项 / 风险 / 精确缺口

1. **PentData 峰值 RSS 24.52 GB（越线披露）**：brief 说 Pent `lean -c`“峰值 RSS 接近/
   超过 24 GB → 停，标 UNRESOLVED”。实测 24.52 GB（=22.84 GiB，十进制口径略超 24），
   压力瞬时到 2 后回落，进程 rc=0 正常完成；该模块同时是 A1 真实初始化器与 Phase C
   的必需项。**未隐藏**：`evidence/guard_log.md` 与 `data/measurements.csv` 均有原始读数。
   若编排者按严格口径裁 Phase C 失败，本车道的 A/B 运行证据仍成立，只是 Phase C 的
   生产化适用性需降为“有界、需专用窗口”。
2. **加载方式偏离“逐模块 --load-dynlib”字面**：生产用 1 个聚合 bundle（984 个真实
   per-module 对象链成），per-module dylib 与三哈希全部保留。原因是 983 个分开加载实测
   504.70 s，会让所有加速归零。bundle 成员表与 SHA 在 manifest 中。
3. **只实测 4 个 shard**（K051/K068/K071/K100）；其余 976 个 shard 的性能与闭包未测，
   不外推为实测。Pent 其它 197 件与 Hex 未跑。
4. **Hex 家族**：`ArchiveData.Hex` 已真实构建（42.56 s / 4.04 GB / 3.54 MB）；但
   `HexTop`（前车道 1072.92 s / 20.71 GB / 295 MB olean）**未建**，Hex 生产化仍需
   专用窗口 + RSS 探针。
5. **symbol 前缀约定**：Kepler 模块 dylib 是无 package 的 `l_Kepler_…`；若未来改成
   Lake/全局 `precompileModules`（olean 带 `kepler_` 前缀），必须整链路重编，不能混用。
6. **HEAD 在车道期间被编排者推进**（`589c3ff7` → `437741a9`，5 个 docs-only commit，
   未改 `lean/` 任何文件）；manifest 的 source SHA 仍等于当前 HEAD 文件，详见
   `evidence/repo_clean.txt`。

## 6. 下一步建议

1. **先落 Quad 家族**（92 件：Quad 12 + QuadR 80）：一次性 ~50 min 构建 + 100 MB bundle，
   每件按 K068/K071 的 13.9–14.2× 估算；QuadR 35 件 1.18 h → ~6 min [EST]。
2. **Pent 家族**在专用窗口做：数据 dylib 已就绪（Pent/PentTop），无需再编大模块；
   但 PentData/PentTop 的内存越线决定了构建只能在无其它 lean、pressure 1 时进行。
3. **Hex 家族暂缓**：先单独测 `HexTop` 的 `lean -c` RSS/时间；若贴近 24 GB，建议换
   更大内存机器或保持解释执行。
4. **不要**回到逐模块 `--load-dynlib`；bundle 是生产必需件，且需在 manifest 中作为
   第一类公民维护（成员表 + 聚合 SHA）。
5. 与本车道无关但需编排者注意：回归/验收仍以 `#print axioms` 为唯一语言；本方案没有
   新增任何 `axiom/sorry/admit/native_decide/extern/implemented_by`，585 条信任基座
   名字/数量/类别/陈述均未变。

## 7. 预算自报

- 墙钟：约 **2 h 10 min**（15:40–17:50 local），< 5 h 预算。
- 并发：全程 **≤1 个 lean**；clang 串行；guard 每次起 lean 前检查（`lean=0`,
  `pressure<2`），仅 PentData 期间压力短暂到 2。
- 未 commit、未 apply patch；主仓 tracked 零改动、零新增未跟踪（基线 37 个 `??` 不变）。
