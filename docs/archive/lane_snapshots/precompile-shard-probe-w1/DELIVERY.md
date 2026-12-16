# DELIVERY — `precompile-shard-probe-w1` (2026-11-22)

> 用户 2026-11-22「发」的有界探针。只做探针：不量产、不改主仓、不加公理。
> 判词：**GO（有界、条件式）** —— 机制在真实 QuadR shard 上成立且幅度远超 2×
> 门槛；但 production 化还差三件“把探针手段换成真实物”的工程（见 §4）。

## 0. 一句话

`precompileModules` + `--load-dynlib` 把 CertShards 的 IR 解释执行换成本机执行，
在真实 shard 上实测 **12.9–13.8×（K068 / K071）**，
一次性成本 **~100 s / 峰值 5.45 GB / dylib 合计 ~8 MB**，远低于止损线
（2–4 h、数 GB、24 GB 闸）。信任面未变：`#print axioms` 仍是标准三 + 每 shard
恰一条 `native_decide` 公理，公理名与**完整陈述逐字节相同**。

## 1. 每门实测

### 门 0（机制复现）

| 运行 | wall | user | RSS |
|---|---|---|---|
| fib35 无 dylib | 4.81 s | 4.71 s | 402 MB |
| fib35 `--load-dynlib` | **0.27 s** | **0.17 s** | 404 MB |
| fib35 只 `-Dinterpreter.prefer_native=true` | 4.80 s | 4.72 s | 402 MB |

复现编排者结论：**开关是 `--load-dynlib`**，`prefer_native` 单独无效。

### 门 1（热模块 native 化收益）

island 内把 `Generator` 闭包 9 模块 + `TameEnum`/`CertCheck`/`Worklist` 共 12 个
热模块编成 dylib（`RelativeCompleteness` 在门 2 才加入）。探针 = QuadR frontier
roots 550–559 × 每根最多 20,000 次 worklist pop，`loop (next_tame 1)`（不跑整 shard）：

| 模式 | wall | user | 输出 |
|---|---|---|---|
| 无 dylib | 14.03 s | 13.47 s | `(1583, 8)` |
| 12 个热 dylibs + 桩/垫片（3 次） | **3.14–3.17 s** | **2.59–2.61 s** | `(1583, 8)` 相同 |

- 整体：**wall 4.45×，user 5.18×**；扣掉 import+`QuadFrontier` 构造固定费（1.27 user-s）后
  热枚举本身 **≈9.2×**。
- 加载 dylib 的固定开销：`import CertCheck + #eval 1+1` 0.62 → 0.66 user-s（+0.04 s）。
- 结论：**门 1 PASS**，`fib` 的收益迁移到了真实代码。

### 门 2（热闭包 + 真实 QuadR，不 precompile 数据）

| shard | 基线 | 热 dylibs | 加速 | RC | 公理 |
|---|---|---|---|---|---|
| `QuadR/K051`（5 roots，固定费主导） | 2.38 s / 1.79 user | 2.67 s / 2.07 user | **0.9×（更慢）** | 0 | 标准三+1 条，名字/类型与基线逐字节相同 |
| `QuadR/K068`（~110 s） | **110.43 s / 109.71 user** | **9.76 s / 9.18 user** | **11.3× wall / 11.95× user** | 0 | 同上（`quadr_shard_540...ax_1_1` 逐字节相同） |

- K051 如预期**不能判加速**（数据与 import 固定费占 70%+）；它只证明连通性 RC=0。
- K068 证明：**只 native 化热代码（不 precompile 数据）已经有 ~12×**。
  这回答了门 2 的核心问题。
- 两次运行 `#print axioms` 的输出**逐字节相同**（含公理完整陈述，见
  `logs/ax_type_base.log` vs `logs/ax_type_native.log`；K068 见
  `logs/ax68_base.log` vs `logs/ax68_native.log`）。

### 门 3（Quad 数据模块 C 编译/dylib 成本 + K071）

island 内对 `ArchiveData/Quad`（`QuadData`，32.9 MB olean）与
`CertData/QuadTop`（`QuadFrontier` 等，67.1 MB olean）开 `-c` 并链接 dylib：

| 模块 | lean `-c` | 峰值 RSS | C 体积 | clang | dylib | 链接 |
|---|---|---|---|---|---|---|
| `QuadData` | 21.15 s | 2.42 GB | 11.5 MB | 0.60 s / 199 MB | **2.28 MB** | 0.06 s |
| `QuadTop` | 64.88 s | 5.45 GB | 24.1 MB | 1.25 s / 360 MB | **4.78 MB** | 0.07 s |
| 合计 | **86.0 s** | **5.45 GB** | 35.6 MB | 1.85 s | **7.06 MB** | 0.13 s |

- **成本远低于止损线**（要求停：>2–4 h / 数 GB dylib / 接近 24 GB）。无需 clang
  特殊参数，Lake 同款 flags 即可；C 文件虽 24 MB，但几乎全是静态数据初始化，
  clang 1.25 s 就编完。
- 数据 dylib 生效后，`QuadData + QuadFrontier` 构造从 1.75 user-s → **0.64 user-s**；
  K051 从 2.38 s → **1.01 s（2.36× wall / 2.65× user）**；K068 从 9.76 s →
  **8.56 s（总 12.9× wall / 13.4× user）**。

`K071`（5 roots，prior-lane 基线 1,366.77 user-s；本岛基线 1,338.90 user-s）：

| 模式 | wall | user | RSS | 加速 |
|---|---|---|---|---|
| 基线（本岛实测） | **1341.63 s** | **1338.90 s** | 1.59 GB | — |
| 全部 dylibs（热+数据） | **97.36 s** | **96.88 s** | 1.57 GB | **13.78× wall / 13.82× user** |

- RC=0；`#print axioms` = 标准三 + `quadr_shard_555...ax_1_1`；公理完整陈述
  按 trust_manifest 公式复算 = `b24391d051620466`，与 `docs/trust-base.tsv`
  **完全一致**；基线/native 两个 olean 的 `#print` 输出逐字节相同。

## 2. 一次性成本 vs 每 shard 节省

**一次性（本机实测）**

| 项 | 成本 |
|---|---|
| 13 个热模块 dylib（lean+cc+link） | ~9.3 s，峰值 1.51 GB，dylib 合计 **0.81 MB** |
| `QuadData` + `QuadTop` dylib | **88 s**，峰值 **5.45 GB**，dylib **7.06 MB** |
| 桩/垫片（`stub_inits` + `pkg_shims`） | <0.1 s，~100 KB |
| **一次总** | **~100 s，峰值 5.45 GB，~8 MB 产物** |

**每 shard**

| 类型 | 基线 | native | 节省 |
|---|---|---|---|
| QuadR ~110 s（K068） | 110.43 s | 8.56 s | **~102 s（13.4× user）** |
| QuadR ~23 min（K071） | 1341.63 s / 1338.90 user | 97.36 s / 96.88 user | **~1,244 s（13.8×）** |
| QuadR 2.4 s（K051） | 2.38 s | 1.01 s | 1.37 s（2.65×） |

**全 580 shard 摊销 [EST]**：`recovery_timings` 的 192 件有计时合计 32.49 h；
按同分布外推 580 件 ≈ 98 h，12–14× 后 ≈ **7–8 h**，一次性 ~100 s 可忽略；
即 **节省 ~90 h 量级 [EST]**（K068/K071 两件为实测，其余为外推）。QuadR 35 件（1.18 h）单独算：
4248 s → ~330 s + 35×1 s ≈ **6 min [EST]**。Pent/Hex 未测，不外推为实测。

## 3. 信任分析

- **零新增公理/sorry/admit**：本车道只编译/链接，不写任何 Lean 声明。585 条
  `native_decide` 的名字/数量/类别不变；每条 shard 仍恰有 1 条
  `<shard>._native.native_decide.ax_1_1`。
- **公理内容相同**：K051/K068/K071 的基线/native 两次 `#print axioms` 输出逐字节
  相同；`#print <axiom>` 的完整陈述也逐字节相同（是同一条封闭可判定的地面事实）。
- **与主仓 trust manifest 对表**：按 `scripts/trust_manifest.py` 的公式
  （陈述空白归一后 sha256[:16]）复算，K051 = `a6a1ebeb84ff6a2b`、
  K068 = `c9122927f44dcfea`、K071 = `b24391d051620466`，与 `docs/trust-base.tsv`
  第 548/571/575 行**完全一致**
  （基线 / 热 dylibs / 热+数据 dylibs 共六种组合全 MATCH；见
  `data/axiom_manifest_match.txt`）。
- **同源**：每条 dylib 都由“同一 `lean -c` 调用写出的 olean + C”链接而成；
  源码 SHA256 与主仓逐字节相同（`data/island_sources_gate1.sha256`）；
  olean/dylib SHA256 记在 `data/hashes.txt`。oleans 的体积与主仓逐字节数相同
  （32,910,112 / 67,094,984 B），但 SHA256 不同（重建元数据差异，非语义差异）。
- **`--load-dynlib` 不改逻辑**：执行模式改变的是“谁算这个 Bool”，算出的 Bool
  与基线相同；公理仍按原机制断言同一个 `= true`。
- **探针手段的信任 caveat（必须在 production 消除）**：
  1. **11 个**非预编译模块的初始化器用了 **no-op 桩**（先 3 个，加入
     `RelativeCompleteness` 后又发现 8 个；均已验证没有 `[init]`/`initialize`
     声明，且热代码不访问其全局量）；production 应改为真实 dylib。
  2. 2 个跨包特化符号（Mathlib `List.elem` (Nat)、Plausible `List.foldr`/`sum`
     (Nat)）用**编译器逐字生成的 C 体**补齐（不是手写语义），但不是“该包自己的
     dylib”；production 应由真实 Mathlib/Plausible native 闭包提供。
  3. `-c` 重建的 olean 与主仓现有 `.lake` olean 不是同一文件；若 production 要
     复用现有 olean，需要另证 olean↔dylib 同源（本探针选择“同一次调用重建”以
     彻底排除 stale）。

## 4. 下一步（建议，等编排者/用户裁）

1. **Production 化三件**：真实初始化器（或完整闭包）、真实 Mathlib/Plausible
   native 闭包、manifest 记录“源码+olean+dylib”三哈希与生成器版本。
2. **Pent 家族（198 件：Pent 142 + PentR 16 + PentR2 30 + PentR3 10；未开）**：
   `PentData` 344.8 MB、`CertData/PentTop` 262.4 MB。按 Quad 的 olean 体量线性
   外推 [EST]：`PentData` ~220 s、`PentTop` ~250 s；峰值 RSS 很可能 10–20 GB
   ——必须单槽、独占、先过 guard。收益：Pent 142 件 24.41 h + PentR 12/16 件
   5.88 h（已计时），按 13× 估 [EST] 省 ~27 h；PentR2/PentR3 无计时，不外推。
   建议先只做 **Pent/K100** 单件（101 s 基线）验证，不做量产。
3. **Hex 家族（290 件：Hex 66 + HexR 219 + HexR2 5；只报告，不做）**：主仓缺
   `HexTop.olean`；前车道岛内单编 `HexTop` = 1,072.92 s / **20.71 GB** / 295 MB
   olean。再加 `-c` 的 codegen 内存，很可能贴近 24 GB 硬闸——必须在专用维护
   窗口、无其它 lean 时做，且先做 RSS 探针再决定。HexR 基线 ~730 h [EST]，
   收益最大（[EST] 省 ~670 h）但风险也最大。
4. **与 C1+C2+C3 的关系**：C1/C3 省的是“解释执行的工作量”，native 后这部分
   比例会缩小；C2（`buildBuckets` 9.36→1.09 s）是固定费，与 native 叠加仍有效
   （native 下 `buildBuckets QuadData` 已 <0.1 s，C2 的绝对收益随之变小）。
   建议先做 native 执行模式，再重估 C1+C2+C3 的边际收益。
5. **不要**把 585 条枚举拉进内核重放；本方案不改变这一点。

## 5. 纪律核对

- 主仓 tracked 零改动（`git status --porcelain` 非 `??` 计数 = 0）。
- 主仓无 `lake build`。island 内第一版路线试过 `lake build <Mod>:dynlib`（只成功
  了 ListAux/Rotation 两个纯 core 模块；遇 Mathlib 即触发 `Mathlib:shared` 写入主仓，
  随即放弃并清理）；最终全部改走单模块串行 `lean -c` + clang，本车道 lean 并发 ≤1，
  全程 `nice -n 19`。
- 0 symlink（lane 与 island 均为 0）；oleans/源码全部复制式。
- 未改主仓 `.lake`：第一次 Lake 路线误写出的 `Mathlib:shared`/包内 C 产物已
  逐文件删除并留清单 `logs/mainrepo_package_pollution_removed.txt`（26,283 件），
  恢复只读态。
- 无新增 `axiom`/`sorry`/`admit`/`native_decide`/`extern`/`implemented_by`。
- `docs/` 未改（本车道不落库）。
