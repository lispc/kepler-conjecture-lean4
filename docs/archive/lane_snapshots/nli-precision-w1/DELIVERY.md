# DELIVERY — nli-precision-w1（TSKAJXY 叶级精度缺口 0.024：sound 关闭，两叶 PASS）

日期：2026-11-15。车道 `nli-precision-w1`；基线 `24631329`（worktree `/tmp/nli-precision-w1`）。
主仓 tracked **零改动**；未 commit / push / `lake build` / `auto_gate` / 地图 / root。

## 0. 结论（TL;DR）

1. **两 pilot 叶都在 sound 检查器下 PASS，且是内核级**：
   * 叶 0：`checkPosTMHullC ... = true` → loBound **+0.00087508603573064651024**
   * 叶 657：`checkPosTMHullC ... = true` → loBound **+0.002822432042080472253717**
     （现状：−0.02393747527508621106 / −0.01891693053906524711）
   `#print axioms` = `[propext, Quot.sound]`（检查）/ 标准三（positivity 推论）。
2. **归因不是工单猜的那三条**。缺口 = **closed `atan 1` 节点的 Taylor 包络**：hull 路线把
   `atan 1` emit 成 `.arctanK`，`arctanI` 用**交错级数部分和** + 两侧各垫
   `1/4097 ≈ 2.4406e-4`，且**不对称**；叶 0 求值到 **71 个**这种节点，把根 `fB.lo`
   从 0.0245015 压到 0.0009744（**−0.02353**）。余项层面只压 0.00054。
   ⇒ `mul` err 收紧 / guard 切叶 / div 择优 / `LExpr` 共享在本叶**全都不需要**（逐项实测排除）。
3. **手段 = 已有 opt-in `TKind.atan1K`**（库 `pi4D`，π/4 的 **1 个 2^-64 ulp** 盒）：
   `evalReal` 同一函数（`transReal .atan1K = Real.arctan`），只换证书包络。
   改动 = emitter 一个开关（默认**字节不变**）+ 新 Base 模块 + 两个叶模块。
4. **零禁项**：无 `axiom`/`admit`/`native_decide`/`sorry`；`CertTM`/`CertTMDiv2`/
   `checkPosTMHullC`/BIEFJHU 语义与字节**未动**（纯新增 + 一处带默认值的形参）。

## 1. 误差归因（`RECON.md` 全文）

| 事 | 结论 | 证据 |
|---|---|---|
| 真值 | 叶 0 真最小 **+0.0219851766261**（角点）；中心 0.0245014905916785 | 数值扫描（6,000 采样 + 64 角点） |
| 现状 | −0.02393747527508621106（放掉 0.0459，真裕量只有 0.0220） | tmkernel + 本单复刻 |
| 分解 | `fB.lo` 0.0009744 / `lin` −0.0033875 / `err` 0.0215244 | Lean `decomp` 与复刻**逐项一致 1e−13** |
| 根因 | 71 × closed `atan 1`（±2.44e−4，不对称）⇒ `fB.lo` −0.02353 | §2.2/§2.4 |
| `iteHullTM2` guard 跳变 | **本叶不存在**（60 个 guard 全定号；`ite-hull` 走 0 次） | 树统计 |
| div2 | **本叶不触发**（91 div 全 `inv`，`salv=0`） | 复刻 + Lean |
| 单节点最大增益 | 0.0187（一个 `mul`，系数 0.644）⇒ 单点规则无解 | 精确重算归因 |

## 2. 改动（`patch.diff`，261 行，4 文件，+219/−3）

| 文件 | 类型 | 内容 |
|---|---|---|
| `pipeline/interval/emit_lean.py` | 改 +11/−3 | `hull_expr(..., atan1_box=False)`：默认 OFF ⇒ 既有调用**字节不变**；`True` 时 closed `atan` 的字面 `1` 走 `.atan1K` |
| `lean/Kepler/Interval/Cases/TskXLLIPLSAtan1Base.lean` | 新增 24 行（167,070 B） | `atan1_box` 版 AST：85 处 `.arctanK → .atan1K`，其余 19,581 节点逐 token 相同（E3） |
| `.../TskXLLIPLSAtan1Leaf0.lean` | 新增 92 行 | `checkPosTMHullC … = true := by decide +kernel` + positivity 推论 + `#print axioms` |
| `.../TskXLLIPLSAtan1Leaf657.lean` | 新增 92 行 | 同上（叶 657） |

**无新规则、无新数学**：`atan1K`/`pi4D`/`pi4D_mem`/`transOn .atan1K`/`isClosed` 分支全在库
（`Trans.lean:1214-1240`、`Expr.lean:80/90/187/395`），`valid_trans` 已有 `atan1K` 分支
（`CertTM:2354`）。

## 3. 精度表（详见 `CALIB2.md`）

| 叶 | 现状 loBound | `.atan1K` 后 | 裕量 | wall/叶 | RSS |
|---|---|---|---|---|---|
| 0 | −0.02393747527508621106 | **+0.00087508603573064651024** | 8.75e−4 | 333 s | 5.51 GB |
| 657 | −0.01891693053906524711 | **+0.002822432042080472253717** | 2.82e−3 | 333 s | 5.51 GB |

复刻 vs Lean 差 ≤3.5e−15（两叶）；内核 `decide` 每叶 25.5 s / 10.07 GB。

## 4. 验收口径（`#print axioms` 原文，`Evidence.md` E6/E7）

```
'tskaJXY_xllipls_leaf0_atan1_check'   depends on axioms: [propext, Quot.sound]
'tskaJXY_xllipls_leaf0_atan1_pos'     depends on axioms: [propext, Classical.choice, Quot.sound]
'tskaJXY_xllipls_leaf657_atan1_check' depends on axioms: [propext, Quot.sound]
'tskaJXY_xllipls_leaf657_atan1_pos'   depends on axioms: [propext, Classical.choice, Quot.sound]
'leaf0_atan1_checkD'                  depends on axioms: [propext, Quot.sound]   (div2 检查器)
```

零 `error`、零 `sorryAx`（AGENTS §7.1-14 双检）。

## 5. 交付物（全部在 `~/c17_backup/lane_snapshots/nli-precision-w1/`）

`patch.diff` / `RECON.md` / `CALIB2.md` / `DELIVERY.md` / `Evidence.md` / `STATUS.md` /
`b/`（基线 `CertTM.orig.lean`、`CertTMDiv2.orig.lean`、`emit_lean.orig.py`；复刻 `tm.py`/
`trace.py`/`parse_expr.py`/`num_eval.py`/`run_leaf.py`；probe `ProbeAtan1.lean`/
`Probe0Decomp.lean`/`KernelLeaf{C,D}0.lean`；成品 `TskXLLIPLSAtan1*.lean`、`emit_lean.final.py`）/
`scripts/`（`mk_farm.sh`/`emit_atan1_base.py`/`run_atan1.sh`/`run_decomp.sh`/`run_kernel0.sh`/
`run_leafmods.sh`/`mk_leaf_module.py`/`scan.py`/`split_check.py`/`summarize_scan.py`）/
`logs/`（编译、decomp、镜像 probe、内核 decide、全盒扫描 `scan_full.tsv`、time -l）。

## 6. 残余精确清单（交编排者）

0. **全盒外推（复刻扫描 6,512 叶，`logs/scan_full.tsv`）**：
   * 现状 AST：**0 / 6,512 PASS**（全 NEG，范围 −0.152…−0.0156）⇒ 整个 TSKAJXY 盒在 Lean
     内核面被**同一个** atan 包络堵死；
   * `.atan1K` 后：**5,012 / 6,512（77.0%）PASS**；
   * 余 **1,500** 叶分两族：
     - **族 A（100 叶，|lb| ≤ 1e−3）**：一次**最宽维二分**即 **100/100 PASS**（实测）；
     - **族 B（1,400 叶，|lb| 0.010–0.112）**：`iteHullTM2` guard 跳变族（`ite-hull` 3–6 个/叶、
       `fB` 宽 0.098–0.187）；**6 维 × 4 叶 = 24 个子盒全部仍 straddle** ⇒ 轴对齐切分无效，
       需 guard 超平面切分或分支一致性引理（≥1–2 天，工单 Phase 1/3(b) 的原命题）。
   * 因此本方向的可达上限：**5,112 / 6,512（78.5%）**；这已是"低垂果实"的全部。

1. **只有两叶做了 Lean 侧验证**（镜像 + 内核）。全盒 6,512 叶的扫描是**复刻**做的
   （0.17 s/叶，与 Lean 差 ≤3.5e−15 于两实测叶）；若要在 Lean 侧做同样外推，
   成本 = NEG 叶 × 333 s（镜像）或 ×25 s（内核 `decide`，10 GB/叶）。
2. **裕量薄**：叶 0 只 8.75e−4。若某叶仍 NEG：先看它属族 A 还是族 B（`ite-hull` 计数 =
   判据）——族 A 切一次叶即闭（100/100 实测），族 B 切叶**无用**（24/24 实测），
   需要 guard 超平面切分/一致性引理。两条路都不是 `mul` 收紧。
3. **装配层**：叶陈述在 `evalReal` 层不变（`transReal` 同函数），但若装配按**语法**比较
   表达式（`TskXLLIPLSExpr` vs `TskXLLIPLSAtan1Expr`），需重桥。本单未碰 Text/Close/Assembly。
4. **`atan1K` 的边界**：只有字面 `1` 走 `pi4D`；`.atan1K` 在非 `[1,1]` 时退回 `arctanI`
   （`Expr.lean:90`），故非字面 1 的 closed `atan` 无收益。
5. **`errScale` 观测**：本叶 `err.e = −98`（不是 gel 的 −40）——盒端点 dyadic 非规范化使
   `w.e = −37`、`errScale = 2·(−37) − 24`。`chopCeilTo` 在本叶**几乎不生效**，故 `err` 是
   真实余项而非 chopping 伪影（对后续"`err` 为何这么大"的追问有用）。
6. **decomp probe 未 flush**：`Probe0Decomp.lean` 的 stdout 在重定向下按块缓冲，跑完才落盘
   （已确认内容完整；若再跑，加 `out.flush`）。
7. **内存**：内核 `decide` 单叶 10.07 GB（比镜像 5.51 GB 高）；两叶同文件会到 ~20 GB，
   故拆成两模块（每个 ≤10.1 GB），编排者闸时请按单模块逐个跑。
