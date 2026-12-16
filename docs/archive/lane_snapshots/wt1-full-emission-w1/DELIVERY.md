# DELIVERY — wt1-full-emission-w1（Phase 1 checkpoint，2026-11-24）

## 0. 状态一句话

**Phase 1 未收线**：模板终端 `15874/LLLLRLRLR` 的叶定理**尚未编译通过**——本轮把
「发射设计」的全部结构性问题用机器证据定死（三项决定性实测，见 §2），并交出一个
可编译的核心组件 `LeafChain.lean`（Dlt 角点配对，8 件恰标准三）。**没有任何
「完成」声明**；按 AGENTS §1，未附 `#print axioms` 的叶定理一律不算交付。

| 件 | 状态 |
|---|---|
| `LeafChain.lean`（Dlt 角点配对套件，162 行） | **RC=0，8 件全部 `[propext, Classical.choice, Quot.sound]`**（`logs/LeafChain.PASS.log`） |
| Lean 可发射链求值器 `scripts/leaf_eval_pure.py` | **RC=0**，复现参考求值器数字（8 箱 b0=`[-0.097490,-0.011986]`，与 leaf-chain DELIVERY §2 的 `[-0.09749,-0.01199]` 一致） |
| 模板终端 8 子盒 D11 全链（Lean） | **未发射**（设计已定，见 §3 的逐槽清单与成本模型） |
| 6,989 叶 / 588 glue / 装配 | 未开始 |
| 新增 axiom/sorry/native_decide | 0（`LeafChain.lean` 尾审计原文见日志） |

## 1. 本轮读了什么（按派单 §0）

AGENTS.md；`wt1-leaf-chain-w1/DELIVERY.md` §2–§4 + `out/lean_eval.json`（94 槽/箱）；
`wt1-phaseb-data-w1/{WIRING_SPEC,INTERFACE}.md` + `data/leaves_exact.json` +
`data/tree_nodes.json`；`wt1-phaseb-glue-w1/GLUE_SPEC.md` + 已落库 `Glue.lean`；
`LeafKit.lean`（12 件）、`QInterval.lean`、`Probe1.lean`、`ProbeKit.lean`、
`Wt1TowerDeriv.lean` 的槽定义/导数定义/w1F2、`d11_engine.py`（739 行权威算法）。
**在飞依赖未到**：`wt1-edges-cert-w1/ASSEMBLY_SPEC.md`、`wt1-matan-negkit-w1` 快照
目录均不存在（本轮不需要；Phase 4/3 才消费）。

## 2. 三项决定性实测（改变发射设计，全部有日志）

### 2.1 深树一击 `norm_num` 不可行；kernel `decide` 也不可行

* `logs/probedeep.log`：8 op 链一击 `norm_num` = 快（~1 s，RC=0）。
* `logs/probedeep2*.log`：96 op 链一击 `norm_num [98 个 def]` **>120 s 未返回**（人工
  止损）；`maxRecDepth` 提高后仍不可用。⇒ 必须逐槽浅 `norm_num`（每条 2–20 op）。
* `logs/probechain4.log`：整条 135 op 链的 `(D11).hi ≤ <Python 精确值>` 用 `by decide`
  **RC=1**：kernel 归约卡在 `Rat.blt` 的 `Decidable` 实例（原文：
  "reduction got stuck at the `Decidable` instance … `.blt`"）⇒ `decide` 不能做
  有理数比较求值。**结论：量化整数/有理数的最终判据只能走 `norm_num`（elaborator
  编译求值），不能走 `decide`。**

### 2.2 发射形状：只有 `Dlt` 必须角点配对，其余纯区间 ops 足够

用 Lean 可发射的链（Dlt 角点配对；`aA/aB/aC/d4A/B/C` 与全部导数槽纯 `QInterval`
ops；matan 值/`matanD`/`matanDD` 走 LeafKit A7/A5 括线）跑参考求值器的 8 个均匀
子盒（`logs/` 复现命令 `PYTHONHASHSEED=0 python3 -I scripts/leaf_eval_pure.py`）：

| 箱 | D11 = [lo, hi] | hi<0 |
|---|---|---|
| b0 | [−0.097490, −0.011986] | ✓ |
| b1 | [−0.095312, −0.013643] | ✓ |
| b2 | [−0.095552, −0.013441] | ✓ |
| b3 | [−0.093495, −0.014972] | ✓ |
| b4 | [−0.096700, −0.012239] | ✓ |
| b5 | [−0.094526, −0.013924] | ✓ |
| b6 | [−0.094750, −0.013727] | ✓ |
| b7 | [−0.092699, −0.015281] | ✓ |

最薄 hi = **−0.011986 < 0**；与 leaf-chain §2 的 `[−0.09749, −0.01199]` **逐位一致**。
⇒ 不需要 `aA/aB/aC/d4*` 的 12+5 条单调性引理（省掉 ~350 行 kit 与每箱 20 个
`norm_num` 侧条件）；**角点配对只需 Dlt**。

链语义交叉核对（PR-55）：同一 D11 与参考 `lean_eval.json` 的差 = **1.19e-22**
（相对 6.0e-21，纯粹来自参考求值器的 1e-20 端点向外加宽；本链全精确有理、无加宽）。

### 2.3 `matanDD` 端点运输的假设与一个真实陷阱

`matanDD` 区间用「端点 point 括线 + `matanDD_strictAntiOn_pos` 反序运输」
（`lk_matanDD_transport`）。数学上：若端点括线 sound，则
`ddHi.lo ≤ matanDD(hi) ≤ matanDD(lo) ≤ ddLo.hi`，**不可能出现空区间**。
本轮一度命中 `QI` 断言失败（`ddHi.lo > ddLo.hi`），定位为**驱动脚本 bug**：
把 `lo` 端点的 `e(t)` 括线错用了 `hi` 端点的 matan 值括线。修正后 8 箱 6 槽全部
非空。**记为雷区**：`e(t) = 1/(1+t) − matan t` 的端点括线必须用**同一端点**的
matan 括线；跨端点混用会让 `matanDD` 区间为空（症状是 QInterval 断言/unsound）。

## 3. 已定死的发射设计（Phase 2 直接沿用）

每箱（一个认证子盒）一个 Lean 模块片段：

1. **字面量 def**：94 槽各一条 `def w_<slot> : QInterval := ⟨lo, hi⟩`（数字由
   `leaf_eval_pure.py` 的同一棵树算，**精确有理、无加宽**）。
2. **每槽一条浅等式引理**：`theorem w_<slot>_eq : ⟨lo,hi⟩ = <tree over child literals>`
   —— `norm_num [child defs, QInterval.mul/add/sub/neg/inv/const, min_def, max_def]`
   （2–12 op；由 §2.1 不能合并成一条大引理）。
3. **每槽一条 mem 引理**：`w_<slot>.mem (<real expr>)`
   * 纯 ops 槽：`rw [w_slot_eq]; <QInterval.mem_* 组合>`；real 侧先用一条**一次性**
     通用 shape 引理（`w1aA y4 y5 y6 = <tree 的 ℝ 渲染>`，由
     `unfold <defs>; simp only [pow_two, pow_three, div_eq_mul_inv]` 证明，只证一次）
     归一；
   * `Dlt`：`lk_Dlt_mem`（本文件，一次调用 + 3 条 `norm_num` 侧条件 + 2 条角点值
     `norm_num`）；
   * 常量槽：`lk_sqrt2_mem` / `lk_pi_mem` / `lk_mm1_mem` / `lk_mm2_mem`（LeafKit）
     + `h0`/`0.5`/`0.008`/`h0cut` 的 `norm_num` 事实；
   * matan 值：端点 point 括线（`lk_matan_direct` / `lk_matan_wplus` / `lk_matan_u`，
     按 §9 的 `r≤1 / √r≤1.3 / else` 分支）+ `lk_matan_val_transport`；
   * `matanD`：`lk_matanD_ops`（要求槽区间 `lo>0`，正支 6 槽全满足）；
   * `matanDD`：端点 `lk_matanDD_pt_mem` + `lk_matanDD_transport`。
4. **箱定理**：`D11.hi < 0` 用一条 `norm_num`（D11 是 9 op 浅子树）；
   终端定理 = 子盒前缀树上的 `by_cases` 拆分（`box_glue` 的 y-空间同型，
   `GLUE_SPEC` §2.1 `lt_zero` 形状），无需 `v` 盒 `Function.update`。

**成本模型**（实测锚）：每箱 ≈ 135 条浅 `norm_num`（每条 2–12 op）+ 135 条 mem
组合 + ~30 条侧条件 `norm_num`；单箱源 ~700–900 行。6,989 箱 ⇒ ~5–6 M 行、编译
**估 6–15 h 单 lean**（Phase 1 模板 8 箱应先量准 s/箱再定批）。太大的补丁不适合
`patch.diff` 落库 ⇒ 需要**每箱只保留 ~23 个独立字面量 + 通用 shape/mem 引理化**
的压缩版（设计已在案：把 135 槽链改成「通用组引理 + 每箱接口字面量」；预计
~100 行/箱、~0.7 M 行）。

## 4. 交付物

* `lean/Kepler/Text/TaylorSecond/LeafChain.lean`（162 行，RC=0；8 件标准三）
* `scripts/leaf_eval_pure.py`（Lean 可发射链求值器 + 8 箱可行性，RC=0）
* `scripts/compile_one.sh`（槽协议：PPID 自检、≤3 lean、memlim 12 GB、nice 19、
  olean 入主池）
* `logs/`：LeafChain.PASS.log（验收原文：8×`depends on axioms: [propext,
  Classical.choice, Quot.sound]`）；probedeep*.log / probechain4.log（§2.1 负结果）；
  probedlt.log / leafchain{1..6}.log（kit 迭代）
* `patch.diff`（`a/lean/... b/lean/...`，LeafChain.lean 新增）
* `SHA256SUMS`

`#print axioms` 原文（`logs/LeafChain.PASS.log` 尾）：
```
'…lk_Dlt_anti_y4' depends on axioms: [propext, Classical.choice, Quot.sound]
'…lk_Dlt_anti_y5' depends on axioms: [propext, Classical.choice, Quot.sound]
'…lk_Dlt_anti_y6' depends on axioms: [propext, Classical.choice, Quot.sound]
'…lk_Dlt_step_y4' depends on axioms: [propext, Classical.choice, Quot.sound]
'…lk_Dlt_step_y5' depends on axioms: [propext, Classical.choice, Quot.sound]
'…lk_Dlt_step_y6' depends on axioms: [propext, Classical.choice, Quot.sound]
'…lk_Dlt_mem'     depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 5. 三数（本轮）

| 指标 | 值 | 口径 |
|---|---|---|
| `LeafChain.lean` 墙钟 | **8.5 s** | `compile_one.sh`，热 import（`/usr/bin/time -l`） |
| 峰值 RSS | **5.79 GB** | 同上 `maximum resident set size` |
| 行数 | **162** | `wc -l` |

## 6. 下一步（Phase 1 续作顺序，无需再侦察）

1. 写 `LeafShapes.lean`：由链树自动生成 ~25 条通用 shape 引理（`unfold`,
   `simp only [pow_two, pow_three, div_eq_mul_inv]`），**先单独编译**。
2. 写 `gen_leaf.py`：按 §3 逐箱发射；先发 **b0 单箱**，RC=0 + `#print axioms`
   后量 s/箱；再发 8 箱 + 终端 `by_cases` 装配。
3. 按实测 s/箱 × 6,989 报编排者预算，再决定「135 槽/箱」直发还是「组引理压缩版」。

## 7. 止损与如实声明

本轮按 AGENTS §7 在「模板终端编译」前止损：单件（生成器 + 25 shape 引理 + 135×8
槽发射）超出本轮剩余预算，且 §2.1 的两个负结果改变了设计前提（不能用一击
`norm_num`/`decide`）。**未交出叶定理**；`D11.hi<0` 目前只有 Python 侧证据
（§2.2 表），不是 Lean 证据。Phase 2 的 6,734 正叶、Phase 3 的 459 负叶、Phase 4
的 glue/装配均未开始。
