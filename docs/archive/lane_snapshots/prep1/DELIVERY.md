# Phase 4 prep 重求解 pilot — 交付报告

日期：2026-10-22
工作树：`/tmp/p4prep`（从主仓 HEAD `c7b67c9bf26ff4b92bf03fc77be12c6fbc56929d` 克隆）
纪律：全程 `nice -n 19`；求解进程最多 1 个并发；Lean 一次只 build 一个目标；
未跑 `auto_gate.sh`；未 git add/commit/push；未改 `lean/Kepler/Text/*`。

---

## 0. 结论（先行）

1. **工具链从 vendored 源完整重建成功**：GMP 6.3.0 / MPFR 4.2.2 / FLINT 3.3.1
   用户态安装到 `pipeline/tools/`，`test_arb` 冒烟 OK，`bb_arb` 编译 OK。
2. **prep 源 → case JSON 链路可复现**：`prep.hl` 812 条全部解析；旧 lane 缺失的
   `ineq_prep_ast/defs_prep` 已从 `reference/flyspeck` 重建，精确命令见 §2。
3. **6/6 条 R1 候选求解 PASS**（0.02–2.68 s，26–134,539 叶）。
4. **5/6 条 R1 完成 Lean 内核闭合**（`lake build` 绿，`#print axioms` 均为
   `propext, Classical.choice, Quot.sound`；0 `native_decide`/`sorry`/新 axiom）。
5. **prep-2125338128 是唯一未做完整 Lean 闭合的 R1**：求解 PASS，但 plain 证书
   134,539 叶，实测内核成本 ~0.4 CPU-s/叶（336 叶样本 137 CPU-s）⇒ 约 15 CPU-h；
   TM 证书 46,099 叶但现有 emitter 没有“混合 BBTree（main+tm 叶）”路径。
   这是**证书规模/内核成本 blocker，不是数学或求解失败**。
6. **R2 stretch 失败并留证**：`prep-2445657182`（27,245 ops / 72 ite）在
   `--tm --ite-hull2` 下 600 s / 4M 节点未闭合；100k 节点限制跑 300 s 也未到限，
   说明该记录比 BIX 重得多，R2 灌装前需要先按 ops/ite 复杂度排序。

---

## 1. 工具链构建（Phase 0）

源码：`reference/_distfiles/{gmp-6.3.0.tar.xz,mpfr-4.2.2.tar.xz,flint-3.3.1.tar.gz}`。
解包目录：`/tmp/p4build`。前缀：`/tmp/p4prep/pipeline/tools/`。

```sh
mkdir -p /tmp/p4prep/pipeline/tools /tmp/p4build
# GMP
cd /tmp/p4build
xz -dc /tmp/p4prep/reference/_distfiles/gmp-6.3.0.tar.xz | tar -xf -
cd gmp-6.3.0
./configure --prefix=/tmp/p4prep/pipeline/tools/gmp-6.3.0 --enable-cxx
make -j12 && make install
# MPFR
cd /tmp/p4build
xz -dc /tmp/p4prep/reference/_distfiles/mpfr-4.2.2.tar.xz | tar -xf -
cd mpfr-4.2.2
./configure --prefix=/tmp/p4prep/pipeline/tools/mpfr-4.2.2 \
  --with-gmp=/tmp/p4prep/pipeline/tools/gmp-6.3.0
make -j12 && make install
# FLINT (system m4 at /usr/bin/m4 is used; no local m4 needed)
cd /tmp/p4build
tar -xzf /tmp/p4prep/reference/_distfiles/flint-3.3.1.tar.gz
cd flint-3.3.1
./configure --prefix=/tmp/p4prep/pipeline/tools/flint-3.3.1 \
  --with-gmp=/tmp/p4prep/pipeline/tools/gmp-6.3.0 \
  --with-mpfr=/tmp/p4prep/pipeline/tools/mpfr-4.2.2
make -j12 && make install
```

`make check` **未跑**（为避开 AJRIPQN 关键路径的 CPU 争用）；可用性由
`test_arb` 冒烟 + 全部 6 条真实记录求解替代验证。若需要完整自检，直接在上述
源码目录补 `make check`，不影响前缀产物。

冒烟与求解器编译：

```sh
cd /tmp/p4prep
TOOLS=$PWD/pipeline/tools
gcc -O2 pipeline/interval/test_arb.c -o pipeline/tools/test_arb \
  -I$TOOLS/flint-3.3.1/include -I$TOOLS/mpfr-4.2.2/include -I$TOOLS/gmp-6.3.0/include \
  -L$TOOLS/flint-3.3.1/lib -lflint \
  -L$TOOLS/mpfr-4.2.2/lib -lmpfr \
  -L$TOOLS/gmp-6.3.0/lib -lgmp -lm \
  -Wl,-rpath,$TOOLS/flint-3.3.1/lib \
  -Wl,-rpath,$TOOLS/mpfr-4.2.2/lib \
  -Wl,-rpath,$TOOLS/gmp-6.3.0/lib
./pipeline/tools/test_arb
# -> pi/sqrt2 53-bit 球 + "OK: arb ball arithmetic verified at 53-bit precision"

gcc -O2 -std=c99 -Wall -Wextra pipeline/interval/bb_arb.c -o pipeline/tools/bb_arb \
  <与上面相同的 -I/-L/-l/-rpath>
# 仅 2 条 clang 警告：unknown warning group '-Wstringop-overflow/overread'
```

产物 md5：`bb_arb 7c8b6df15ed630724eae8e8637ac2919`，
`test_arb b6349da09fd465e4cd99cc2abc3ae4e5`。

构建日志：`logs/build_gmp.log`, `logs/build_mpfr.log`, `logs/build_flint.log`,
`logs/build_test_arb.log`, `logs/build_bb_arb.log`（快照内）。

---

## 2. prep 源 → case JSON（Phase 1，精确命令）

旧 clone 中 `pipeline/interval/out/` 只有 `ineq.hl` 的 181 条 AST，没有 prep 的
`ineq_prep_ast/defs_prep`。以下是本次重建的逐字命令（幂等，可重跑）：

```sh
cd /tmp/p4prep

# 2.1 抽取 prep.hl 记录（812 条）
python3 pipeline/interval/parse_ineq.py \
  --files reference/flyspeck/text_formalization/nonlinear/prep.hl \
  --out pipeline/interval/out/ineqs_prep.json
# 输出: 812 records

# 2.2 解析 body → AST（812/812，0 round-trip mismatch）
python3 pipeline/interval/parse_body.py \
  --in pipeline/interval/out/ineqs_prep.json \
  --out pipeline/interval/out/ineqs_prep_ast.json

# 2.3 定义闭包（186 symbols；目标路径 0 unsupported）
python3 pipeline/interval/parse_defs.py \
  --in pipeline/interval/out/ineqs_prep_ast.json \
  --out pipeline/interval/out/defs_prep.json
# NOTE: 全量报告 4 个 no-definition 符号：g, mud_126_x_v1,
# mud_135_x_v1, mud_234_x_v1（见 §7.1；不影响本次 6 条 R1）

# 2.4 发射 case JSON（R1 六条）
python3 pipeline/interval/emit_rpn.py \
  --ids 'prep-2125338128,prep-8495326405,prep-2171548893,prep-5550839403 delta,prep-9368433105,prep-5557288534 delta' \
  --ineqs pipeline/interval/out/ineqs_prep_ast.json \
  --defs pipeline/interval/out/defs_prep.json \
  --outdir pipeline/interval/out/cases_prep

# R2 stretch
python3 pipeline/interval/emit_rpn.py --ids 'prep-2445657182' \
  --ineqs pipeline/interval/out/ineqs_prep_ast.json \
  --defs pipeline/interval/out/defs_prep.json \
  --outdir pipeline/interval/out/cases_prep
```

**行号约定**：profile 的 `line` 是 parse_ineq 的 0-based 行号。例如
`prep-2125338128` profile line=18，`grep -n` 显示 19；其余候选同样差 1。
profile 的 `idv/family/nvars/disjuncts/route` 与解析结果全部一致。

**semantic check**：`prep-2125338128` 源为
`delta_x x1..x6 * -- &1 < &0`（即 `delta_x > 0`），bounds
x1..x5 `[4, 6.3504]`、x6 `[4, 3.01*3.01=9.0601]`；case 为 6 vars、77 RPN ops、
0 ite、0 disj、中点冒烟 OK。

---

## 3. 求解结果（Phase 2，nice 19，max-nodes 4M，timeout 600 s）

命令模板：

```sh
./pipeline/tools/bb_arb <case.json> --max-nodes 4000000 --cert <cert.json>
# TM: 追加 --tm
```

| idv | profile line | route | plain 叶/节点/墙钟 | TM 叶/节点/墙钟 | TM 闭合叶 |
|---|---|---|---|---|---|
| prep-2125338128 | 18 | R1 | 134539 / 269077 / 2.68 s | 46099 / 92197 / 1.18 s | 6567 |
| prep-8495326405 | 76 | R1 | 48 / 95 / 0.03 s | 41 / 81 / 0.02 s | 4 |
| prep-2171548893 | 289 | R1 | 46 / 91 / 0.02 s | 41 / 81 / 0.02 s | 4 |
| prep-5550839403 delta | 439 | R1 | 1729 / 3457 / 0.04 s | 1728 / 3455 / 0.03 s | 26 |
| prep-9368433105 | 492 | R1 | 26 / 51 / 0.02 s | 26 / 51 / 0.04 s | 0 |
| prep-5557288534 delta | 510 | R1 | 487 / 973 / 0.03 s | 487 / 973 / 0.02 s | 0 |
| prep-2445657182 | 32 | R2 | — | **TIMEOUT 600 s**（4M 节点未达） | — |

全部 R1：`rc=0`、`CLOSED`、`union=0`、TM invalid=0。没有 FAIL/COUNTEREXAMPLE。

R2 额外诊断：`--max-nodes 100000 --tm --ite-hull2 --hull-stats` 跑 300 s
仍未达到 100k 节点上限（<333 nodes/s，且没有逐节点进度输出），说明
27,245 ops / 72 ite 的混合记录在 `ite-hull2` 下单节点成本远高于 BIX 档；
不是“再等一会儿”能解决的 4M 节点预算问题。

---

## 4. Lean 内核结果（Phase 3）

产物模块均在 `lean/Kepler/Interval/Cases/`（生成物，未手改）。
所有 build 均为**单目标** `lake build Kepler.Interval.Cases.<Mod>`。

| 模块 | 案例 | 证书 | 叶数 | shard | build 墙钟 | 模块本身 | 公理 |
|---|---|---|---|---|---|---|---|
| C9368433105 | prep-9368433105 | `_tm`（全 main） | 26 | 1 文件 | 49.14 s | 8.8 s | propext, Classical.choice, Quot.sound |
| C8495326405 | prep-8495326405 | `_plain` | 48 | 1 文件 | 37.58 s | 29 s | 同上 |
| C2171548893 | prep-2171548893 | `_plain` | 46 | 1 文件 | 28.31 s | 23 s | 同上 |
| C5557288534delta | prep-5557288534 delta | `_plain` | 487 | Base+Shard1..6 | 86.62 s | 6.8 s root；shard 30–48 s | 同上 |
| C5550839403delta | prep-5550839403 delta | `_plain` | 1729 | Base+Shard1..22 | 190.36 s | 20 s root；shard 51–97 s | 同上 |

`#print axioms` 原始行（快照 build log 内可查）：

```
C9368433105.lean:92:  '...C9368433105_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
C8495326405.lean:136: '...C8495326405_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
C2171548893.lean:132: '...C2171548893_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
C5557288534delta.lean:38: '...C5557288534delta_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
C5550839403delta.lean:54: '...C5550839403delta_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.1 prep-2125338128 的 Lean blocker（精确量级）

- plain 证书 134,539 叶。
- 用 `--leaves=200` 生成 336 叶的 benchmark 模块 `CBench2125`：
  4 个 shard 各 34–52 s，总 wall 98.7 s，CPU 114 s + sys 23 s
  ⇒ 约 **0.4 CPU-s/叶**。外推 134,539 叶 ≈ **15 CPU-h**。
- TM 证书 46,099 叶（39,532 main + 6,567 tm），但 `emit_lean.py` 现有
  `BBTree` 只接受 `checkPos` 的 main 叶；没有把 `checkPosTM` 叶和 main 叶
  混在同一棵树里的现成路径。`--hull` 只生成逐叶 pilot 定理，不生成整树覆盖。
- 用 Python 精确有理区间模拟“把 tm 叶降级为 main 再 repair”：
  tm 子树需 57,871 个 plain 叶，总计约 97,403 叶 ⇒ 仍约 11 CPU-h。
- 结论：**不在本 pilot 时间段内硬跑**。下一步建议见 §7.2。

benchmark 的失败是 `CBench2125_sub`：`--leaves=N` 采样把根盒收缩后，
生成的 `_sub` 目标与实际 tree.box 不一致（`boxSub` 被 `decide` 证伪）。
它是采样路径的已知缺口，不影响本报告里 5 个完整模块；`--leaves` 路径修复前
不要再用于正式证书。

---

## 5. 产物与 md5

### case JSON（`cases/`，同时复制回主仓 `pipeline/interval/out/cases_prep/`）

| 文件 | md5 |
|---|---|
| prep-2125338128.json | 8ea50a8a7dca504b922665d906ee1beb |
| prep-8495326405.json | e88d16f4fb9742a59e13f3a0eb16908d |
| prep-2171548893.json | 16f00e4b4fae2bb8ef17199c23215aec |
| prep-5550839403_delta.json | 186e092b155afbab9d2bb9f5afb57353 |
| prep-9368433105.json | 7670cad589a7fe8d79e29a51484599ca |
| prep-5557288534_delta.json | f7d92cd4ef4bb63ef899571e454b3ec4 |
| prep-2445657182.json | 0fb235846ef0dc81a8e4f5922eb0b699 |

### 证书（`scerts/`）

| 文件 | md5 |
|---|---|
| prep-2125338128_plain.cert.json | bffbbd158aac1c74c5105d59ba9854ac |
| prep-2125338128_tm.cert.json | 4b870d5adff8aa930efce26193147b14 |
| prep-8495326405_plain.cert.json | f7b48308091aec40b3ced3934f8d962c |
| prep-8495326405_tm.cert.json | ad69b8de9b139cc3f01741a3a69f284c |
| prep-2171548893_plain.cert.json | 5d256126524b17e05ad420462552c5ec |
| prep-2171548893_tm.cert.json | a758cbd0a61fe7367c2f2868b31d21de |
| prep-5550839403_delta_plain.cert.json | beb79eb9b025534f007e7424eb1c4eb5 |
| prep-5550839403_delta_tm.cert.json | 37f5aa5208d07afce265bdba5e5248e3 |
| prep-5557288534_delta_plain.cert.json | f223f92d50bf69a45fcbdd51a568c34d |
| prep-5557288534_delta_tm.cert.json | f223f92d50bf69a45fcbdd51a568c34d |
| prep-9368433105_plain.cert.json | bf1e612c6ad4da5f84e2446ea3432b11 |
| prep-9368433105_tm.cert.json | bf1e612c6ad4da5f84e2446ea3432b11 |

### Lean 根模块（`lean/`，同时复制回主仓）

| 文件 | md5 |
|---|---|
| C9368433105.lean | 91ee7317df12a5a81230b647b0e190d6 |
| C8495326405.lean | 750151c6cab3bc100ab1c6c3efa95ee0 |
| C2171548893.lean | 74d21dc187e72497f166147e3f0ae5d7 |
| C5557288534delta.lean | 19d211b63aba9e7a6e3fd75d5021eeb1 |
| C5550839403delta.lean | 131bef5ad496559a27816d7d68947182 |

日志：`logs/` 内含 solver 每记录 plain/tm 日志、emit 日志、5 个 build 日志、
工具 build 日志、R2 timeout/100k 诊断日志。`pipeline_out/` 内含
`ineqs_prep.json`, `ineqs_prep_ast.json`, `defs_prep.json` 及解析日志。

---

## 6. 幂等复现 runbook（从零到本次结果）

```sh
# (0) 工具：见 §1；确认 ./pipeline/tools/bb_arb 和 test_arb 存在
# (1) 重建 AST/defs：见 §2.1–2.3
# (2) 发射六条 R1 case：见 §2.4
# (3) 求解（逐条，nice 19）
for id in prep-9368433105 prep-8495326405 prep-2171548893 \
          prep-5550839403_delta prep-5557288534_delta; do
  for mode in plain tm; do
    extra=""; [ $mode = tm ] && extra="--tm"
    nice -n 19 ./pipeline/tools/bb_arb \
      pipeline/interval/out/cases_prep/$id.json \
      --max-nodes 4000000 $extra \
      --cert pipeline/interval/out/prep_run/certs/${id}_${mode}.cert.json
  done
done
# (4) Lean 发射（用 md5 表中的证书；main-only 的用 plain，全 main 的 tm 也可）
python3 pipeline/interval/emit_lean.py \
  pipeline/interval/out/cases_prep/prep-9368433105.json \
  pipeline/interval/out/prep_run/certs/prep-9368433105_tm.cert.json \
  lean/Kepler/Interval/Cases/C9368433105.lean
# 其余四条同形；487/1729 叶的用 --shard-leaves=128（默认）自动分 shard
# (5) 单目标 build
cd lean
nice -n 19 lake build Kepler.Interval.Cases.C9368433105
# 期望最后一行: Build completed successfully
# 并出现 '..._pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```

注意：`emit_lean.py` 只对 **hit 全为 `main`** 的证书走 plain BBTree 路径；
TM 证书若含 `hit="tm"` 叶，直接发射会报
`cert hits {'main','tm'}: case is not disj but cert uses disjuncts`。
本报告 5 个 Lean 绿案全部使用 plain 证书（9368433105/5557288534/5550839403 的
TM 证书碰巧全 main，因此也等价可用）。

---

## 7. 失败模式与下一步

### 7.1 全量 prep 的两个已知缺口

1. `defs_prep` 缺 4 个符号：`g`, `mud_126_x_v1`, `mud_135_x_v1`,
   `mud_234_x_v1`。前三个是 `nonlin_def.hl:492-501` 的 6-向量定义
   （`mul6/compose6/uni`），`parse_defs.py` 的 grammar 不支持；`g` 是
   `ineqdata3q1h.hl` 里的 OCaml helper，被误当数学符号。**使用这些符号的
   prep 记录在补 emitter 前无法生成 case JSON。**
2. `--leaves=N` 采样路径产出的 `_sub` 与收缩后的根盒不一致（本报告
   `CBench2125` 实测），修复前只用于 benchmark，不用于正式证书。

### 7.2 prep-2125338128 Lean 闭合的下一步建议（按优先级）

1. **混合树内核件**：在生成模块里定义一个 leaf 证书为
   `checkPos e box = true ∨ checkPosTM e box p = true` 的 BBTree 变体，
   用 `checkPos_sound` / `checkPosTM_sound` 做 2 行 case 证明。规模 46,099 叶；
   TM 叶的 `p` 对本记录是 `TMParams.empty`（无 sqrt/div/trans），可直接
   `by decide`。预期内核成本 ~4–6 CPU-h，需独占/限并发窗口。
2. 或者继续用 plain 134,539 叶，配 16–24 路 shard 并行 + 目标机独占窗口
   （~15 CPU-h；M3 单核口径）。不建议在 AJRIPQN 关键路径期间跑。
3. 不建议用 repair 路线：模拟 97,403 叶，收益不足以抵消 Lean 重检成本。

### 7.3 R2 下一步

`prep-2445657182` 不是“小 R2”：27,245 ops / 72 ite，`ite-hull2` 下单节点
成本过高。建议先按 `emit_rpn` 的 `stats.ops` 和 `ite` 对 665 条 R2 排序，
选 ops < 5k 的记录做 R2 pilot；并对 `ite-hull2` 的根盒/早期节点做
per-node 计时（当前 bb_arb 无进度输出，只能靠 timeout 判断）。
