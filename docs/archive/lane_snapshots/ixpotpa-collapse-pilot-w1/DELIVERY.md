# DELIVERY — `ixpotpa-collapse-pilot-w1` (2026-12-01)

> 车道：`ixpotpa-collapse-pilot-w1`（Lean pilot）。主仓 `~/repos/kepler-conjecture-lean4`，
> **tracked 零改动**（收线时 `git status --short` 空）；工作区 `/tmp/ixpotpa-collapse-pilot-w1/`；
> 工具链 **Lean 4.32.2**（`leanprover--lean4---v4.32.2`），岛协议单文件（`nice -n 19 -j 1 --threads=1`，逐次过
> `orch_guard.sh`）；快照 `~/c17_backup/lane_snapshots/ixpotpa-collapse-pilot-w1/`。

## §0 判词

| 项 | 判词 | 证据 |
|---|---|---|
| 真实叶定位 | **PASS（真实数据，非伪造）** | `docs/assets/p4wave1/run_tmB_IXPOTPA.log` `leaf 5`（bb_arb IXPOTPA 根盒的第 6 张未闭合叶，7 变量 `hminus,y1..y6`）；多项式 = `pipeline/interval/out/cases/IXPOTPA.json` 的 `prog`（`ineq.hl:1265` `delta_y` 的精确 RPN 栈程序，146 op） |
| 缺口① 父盒 `Jet 6` literal | **打通** | `dataRoot cert`（数据折叠根；1+6+36 = 43 条 `QI` 通道 / 86 个有理端点）+ `sRoot_spec_of_length`（`JetEqN`）+ `collapseCheck`（kernel `decide`） |
| 缺口② 子面重定心 | **打通** | `childLo/childHi/childCq/childWq`（面 `y5 = lo`，`c' = lo`、`w' = 0`）+ 重定心恒等式 + `childCtx : NLCtx childCert`（`mkCtx` 证 `hc/hcdef/hW/hconv/hw`）+ `childCheck` |
| 缺口③ Python 发射器 | **打通（单叶，非量产）** | `emitter/gen_leaf5.py` + `deltaY_probe.py`：栈程序 → hash-cons DAG（146→51 节点）→ `NLICert6`；按 `dPB` 选轴/选面 |
| 1 张真实叶端到端 | **PASS（标准三）** | `leaf5_deltaY_pos : ∀ x ∈ certBox cert, 0 < (sRoot cert ctxC (stdStep cert ctxC)).f x`；`#print axioms` = `[propext, Classical.choice, Quot.sound]` |
| 父 6D 证书失败（塌缩必要性） | **PASS** | `parentCheckFalse : checkNLI6 preT cert = false`（`decide +kernel`；`v.lo ≈ 336.9458 < infl ≈ 357.8723`） |
| 塌缩检查 | **PASS** | `collapseCheck : checkCollapse cert.wq (dataRoot cert) ⟨4, lo⟩ = true`；`dPB₄ = [≈153.8707, ≈597.3070]`，`0 ≤ lo` |
| 子 5D 面证书通过 | **PASS** | `childCheck : checkNLI6 preT childCert = true`（`decide +kernel`；`v.lo ≈ 279.4686 > infl ≈ 276.4036`，余量 ≈ 3.0651） |
| 接线 / 减 SORRIED | **未做（按工单）** | 纯新增 4 个 Lean 文件；`nliRestIXPOTPA` 仍 `sorry`，SORRIED 443 不变 |

**一句话**：在真实 IXPOTPA 叶 5 上，父盒 6D Taylor 证书**失败**、盒导数包络在 `y5` 轴
**定号**（`dPB.lo ≈ 153.87 > 0`）、重定心到 `y5 = lo` 的 5D 面后证书**通过**；用已落库的
`MVTCollapse.pos_of_collapse_check_lo` 收口得到 `deltaY > 0`，全链标准三、零 `sorryAx`。

> **诚实边界**：本叶证明的 `f` 是 **`deltaY`**（IXPOTPA 第 1 支的表达式本身），而
> `bank_IXPOTPA` 的第 1 析取支是 `deltaY < 0`；因此该定理**不闭合** `bank_IXPOTPA` 的任何析取支，
> `nliRestIXPOTPA` 债务原样未动。本 pilot 交付的是「父盒 literal + 子面重定心 + 导数定号 ⇒ 盒维数塌缩」
> 的完整语义链，不是 IXPOTPA 银行证明。

## §1 真实叶与数据（file:line）

| 项 | 值 | 出处 |
|---|---|---|
| 叶 id | `leaf 5`（IXPOTPA `bb_arb` 根盒的第 6 张未闭合叶；15 张未闭合叶之一） | `docs/assets/p4wave1/run_tmB_IXPOTPA.log:6`（`leaf 5:` 行） |
| 根盒/参数 | `hminus ∈ [322122547/2^28, 348966093/2^28]`；`y1..y6` 见下 | 同上 `[bb_arb] root box:` 行 |
| 6D 数据盒（`y1..y6`） | `y1 ∈ [2576980377/2^30, 711568707/2^28]`，`y2,y3 ∈ [4939212391/2^31, 10522669877/2^32]`，`y4 ∈ [7347229491/2^31, 15967687475/2^32]`，`y5,y6 ∈ [4939212391/2^31, 2791728743/2^30]` | 同上（`hminus` 不进多项式，严格丢弃） |
| 目标函数 | `deltaY`（第 1 支表达式；闭式 `y1²y4²(-y1²+y2²+y3²-y4²+y5²+y6²)+y2²y5²(y1²-y2²+y3²+y4²-y5²+y6²)+y3²y6²(y1²+y2²-y3²+y4²+y5²-y6²)-y2²y3²y4²-y1²y3²y5²-y1²y2²y6²-y4²y5²y6²`） | `pipeline/interval/out/cases/IXPOTPA.json` `prog`（`0 - delta_y`，再取负）；HOL `ineq.hl:1265`；Lean 闭式 `lean/Kepler/Text/SphereKit.lean:128` |
| 证书 DAG | 146 op 栈程序 → **51 节点**（hash-cons；cst 1 / coord 6 / add 12 / sub 12 / mul 20；仅 tag 0–4） | `IxpotpaLeaf5.lean` `cert.nodes` |
| 既有 `NLICert`？ | **无**（仓库里 IXPOTPA 只有 `nliRestIXPOTPA : bank_IXPOTPA := sorry` 与 PA21/PA25 的 `Prop` 声明；无 Lean `NLICert`/DAG） | `lean/Kepler/Nli/Assembly/Nli.lean:1197`、`PackingAuto21/Part01.lean:404` |
| 当前 checker 形态/成本基线 | 本叶现无 checker；同族真实叶（`C2570626711/Leaf0`，92 节点）单叶 `checkNLI6` kernel `decide` 可判；本叶 51 节点 `decide +kernel` 的实测见 §5 | `lean/Kepler/Text/TaylorSecond/NLI6/C2570626711/Leaf0.lean:144` |

> **数据缺口（如实记录）**：仓内 IXPOTPA **没有预制的 Lean `NLICert`/DAG**，只有 interval 管线的
> 真实 RPN `prog` 与 bb_arb 的真实叶盒。本 pilot 用发射器把这两份真实数据转成 `NLICert`——这正是
> 缺口③的打通内容，不是伪造数据；`bank_IXPOTPA` 的 `Prop` 语义未被修改。

## §2 三项缺口逐项

### §2.1 父盒 `Jet 6` literal（打通）

* `dataRoot cert : Jet 6`：**只**用数据折叠 `Fold (evalStep cert) cert.nodes []` 的根
  （`IxpotpaCollapseKit.lean` §1）；43 条 `QI` 通道全为闭有理端点，是内核可约简的 literal term。
  这样 `checkCollapse`/`dPB` 的 `decide +kernel` **不触碰语义 jet**（成本 ~14 s 含全部检查）。
* `sRoot_spec` / `sRoot_spec_of_length`：把 `checkNLI_sound` 的「根数据 = 折叠根 + `JetEqN`」
  中间段公开（不要求 `dSlackOk` 通过——父盒恰好不通过）。
* `collapseCheck : checkCollapse cert.wq (dataRoot cert) ⟨4, CollapseSide.lo⟩ = true`
  （`decide +kernel`；见 `IxpotpaLeaf5.lean`）。
* 与 kit U-1 的对应：kit 需要「box 级 `Jet n` + `JetEqN`」；本实现给出 fold-root literal +
  `JetEqN`，**未改** `NLICert`/`checkNLI`/`NLCtx` 任何既有定义。
* **未用 tag-7 编码**（如实记录）：tag-7 节点需要 instance 侧的 literal step 引理；本 pilot 的
  fold-root literal 与 tag-7 携带的是同一 43 条 `QI` 数据，`sRoot_spec` 已给出等价的 `JetEqN`，
  因此没有必要改 `NLICert`/checker。若 Batch 2 需要「字面量即根」的零计算形态，可再加
  `⟨7, …, lit := dataRoot cert⟩` 单节点证书（纯增量，checker 语义不变）。

### §2.2 子面重定心（打通）

面 `y5 = lo`（轴 4，`lo 4 = 4939212391/2^31`）：

```lean
childLo = ![y1lo, y2lo, y3lo, y4lo, y5lo, y6lo]      -- = leafLo (面坐标不变)
childHi = ![y1hi, y2hi, y3hi, y4hi, y5lo, y6hi]      -- 轴 4 钉到 lo
childCq = ![y1cq, y2cq, y3cq, y4cq, y5lo, y6cq]      -- c' = lo（面中心）
childWq = ![y1w,  y2w,  y3w,  y4w,  0,    y6w ]      -- w' = 0
```

* 重定心恒等式（`rfl`）：`childLo_eq : childLo = Function.update leafLo 4 (leafLo 4)`、
  `childHi_eq`、`childCq_eq`、`childWq_eq`（`w' = 0`）。
* `childCtx : NLCtx childCert := mkCtx childCert ...`，`hc/hcdef/hW/hconv/hw` 全部证出
  （`hconv` 是盒凸性，`hw` 是逐坐标端点不等式；`mkCtx` 为 kit 新增，语义与 4.36
  `T11Pilot.mkCtx` 相同但只依赖 4.32 `Sound`）。
* `childCheck : checkNLI6 preT childCert = true`（`decide +kernel`）。
* 重定心不新增节点：`childCert.nodes = cert.nodes`（同 51 节点），只换 `lo/hi/cq/wq` 数组。

### §2.3 Python 发射器（单叶打通）

`emitter/`：
* `ixpotpa_iv.py`：`cases/IXPOTPA.json` 的 `prog` 精确区间求值（Fraction 区间算术）；
* `deltaY_probe.py`：栈程序 → hash-cons DAG → `Cert`；对 15 张真实叶逐轴算 `dPB`、
  逐面算 `dSlackOk`，选轴/选面；
* `g5_probe.py`：G5 二分叶数测量；
* `gen_leaf5.py`：发射 `IxpotpaLeaf5.lean`（盒/证书/面/子证书全文件）；
* `branches_probe.py` / `eta_probe.py`：其它析取支与 `eta` 支的旁证（见 §6 U-3）。

发射器与 Lean 的每个 QR/QI 运算逐 op 对齐（复用落库的 `pipeline/nli6d/cert6.py` 精确模拟器），
所有 `decide +kernel` 的 Bool 结果与模拟器一致（父 false / 子 true / 塌缩 true）。

## §3 端到端定理与公理面

`IxpotpaLeaf5Pos.lean`：

```lean
theorem leaf5_deltaY_pos :
    ∀ x ∈ certBox cert, 0 < (sRoot cert ctxC (stdStep cert ctxC)).f x
```

`#print axioms` 原文（`logs/final_IxpotpaLeaf5Pos.log`）：

```
'Kepler.Text.TaylorSecond.NLI6.IxpotpaPilot.childBox_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.IxpotpaPilot.leaf5_deltaY_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```

链：`parentCheckFalse`（父 6D 失败）→ `collapseCheck`（`dPB₄.lo > 0`）→
`childCheck`（子 5D 面通过）→ `leaf_pos_T`（子证书语义终端）→
`sRoot_f_eq_of_shapes`（父子 DAG 函数重定心不变）→ `childBox_subset`（面 ⊆ 父盒）→
`pos_of_collapse_check_lo`（kit 终端）。无 `sorryAx`、无新增公理。

## §4 G3 / G5 实测（本叶）

| 指标 | 数值 | 说明 |
|---|---|---|
| G3 表示大小：原始栈程序 | 146 op | `cases/IXPOTPA.json` `prog` |
| G3 表示大小：`NLICert` DAG | **51 节点** | hash-cons，2.86× 压缩 |
| G3 子面证书 | **51 节点 + 1 collapse 指令**（16 B；轴 4/lo） | 重定心不增加 DAG 节点 |
| 父 6D `v.lo` / `infl` | 336.9458 / 357.8723 | 余量 **−20.9264**（失败） |
| 子 5D 面 `v.lo` / `infl` | 279.4686 / 276.4036 | 余量 **+3.0651**（通过） |
| `dPB₄`（父，`y5` 轴） | **[153.8707, 597.3070]** | `0 ≤ lo`，导数定号 |
| 子面 `dPB₄`（`w₄=0`） | lo ≈ 250.0071 | 子证书的 `dSlackOk` 通过 |
| G5 直接 6D | 0 叶闭合（父证书失败） | — |
| G5 沿轴 4 二分 | **4 叶**（深度直方图 1:1、2:1、3:2） | 每叶 `checkNLI` 通过 |
| G5 塌缩 | **1 叶（1 张 5D 面）** | 4 → 1，4× 子盒减少 |

> G5 的「塌缩后」= 1 张零宽度面盒（`w₄ = 0`）；对比的二分是在同一轴 4 上递归二分到每张子盒
> `checkNLI6` 通过所需的叶数（4 张）。这是本叶的实测，不是全库外推。

## §5 成本 / 预算自报

| 文件 | 行数 | wall | 峰值 RSS | olean |
|---|---|---|---|---|
| `IxpotpaCollapseKit.lean` | 440 | 4.43 s | 5.77 GB | 1,519,056 B |
| `IxpotpaLeaf5.lean` | 225 | 14.06 s | 6.62 GB | 1,077,400 B |
| `IxpotpaLeaf5Pos.lean` | 78 | 3.61 s | 5.73 GB | 77,800 B |
| `IxpotpaLeaf5Probe.lean` | 79 | 17.68 s | 6.78 GB | 23,672 B |

* 单件均 < 450 行（最大 440）；总 822 行。
* 编译：收线 fresh 串行 4 次（kit → leaf5 → pos → probe），另有 ~8 次迭代/探针编译；
  恒 1 lean；起始护栏 `go` 记录 `lean=2 rss=12.9–13.8GB pressure=1`（全局并发 ≤3、RSS <24 GB）。
* 墙钟：约 2 h 10 m（含 14 GB 池复制与数值侦察）。
* 池：`rsync -a --update` 复制式（14 GB，13,711 基线 oleans；收线 13,717）；`find -type l | wc -l = 0`；
  主仓 `.lake` 只读。

## §6 UNRESOLVED（严格限定）

| # | 项 | 内容 | 下一步 |
|---|---|---|---|
| U-1 | 无预制 IXPOTPA `NLICert` | 仓内只有 `bank_IXPOTPA` `Prop` 与 `prog`；本 pilot 发射了 1 张。**不构成 BLOCKED**（真实数据齐），但全库仍需 G4 发射 | 批量发射器（按 `q`/`prog` 生成） |
| U-2 | 目标不是银行析取支 | 证的是 `deltaY > 0`（第 1 支表达式），`bank_IXPOTPA` 第 1 支是 `deltaY < 0`；`nliRestIXPOTPA` 仍 `sorry`，SORRIED 443 不变 | 选真实析取支（见 U-3） |
| U-3 | `eta` 支仅数值旁证 | `eta_y(y1,y2,y6)^2 > 1.34^2` 在真实叶 7–14 上由 33 节点证书 + 精确模拟器判 true（父盒直接通过，无需塌缩）；**未** Lean 化 | 发射 `IxpotpaEta`（33 节点），桥到 `etaY`/`bank_IXPOTPA`，再挂 collapse（可选） |
| U-4 | 单叶、非量产 | 仅 1 张叶、1 个轴/面；无批量、无接线、无共享 DAG 打包 | 见 §7 |
| U-5 | DAG 函数未桥到 `SphereKit.deltaY` | 定理的 `f` 是 DAG 语义函数；闭式与 `SphereKit.deltaY:128` 的一致性只作文档记录，未做 `ring` 桥 | 需要时加 `deltaYBridge`（纯代数） |
| U-6 | `preT` 切片 | 只支持 tag 0–6（本叶只用 0–4）；tag 7/10/11 仍走 4.36 `T11Pilot` 资产 | 批量时按需扩 |

**未判数学 NO-GO**：以上均为发射器/桥接工程缺口；真实叶 5 的塌缩链已机器闭合（标准三）。

## §7 可推广工程项与风险

* **批量发射**：`prog` → hash-cons DAG → `NLICert6` 的流程可参数化；`dPB` 选轴/选面是纯
  `QR` 运算（模拟器逐 op 对齐），可直接对 15 张真实叶全跑。
* **共享 DAG**：同一 `prog` 的所有叶共享 51 节点模板；每叶只换 `lo/hi/cq/wq`（本 pilot 的
  `childCert` 已示范零新增节点）。
* **Collapse 节点入证书格式**：本 kit 已给 soundness（父 literal + `JetEqN` + `checkCollapse` +
  子证书 + 面包含），但没有改 `NLICert`/`checkNLI6` 的字段/语义；接线时建议新增顶层
  `CollapseCertNode`（kit DELIVERY §5.2），不改 checker。
* **风险**：`decide +kernel` 的 51 节点 ≈ 14 s（父 false + 子 true + 两个长度），批量 1–2 万叶
  的证书成本需先按叶数×单叶测；`childCheck` 的通过依赖 `w₄=0` 去掉整轴误差，轴选错则失败
  （本 pilot 由 `dPB` 定号保证）。
* **桥接风险**：`deltaY` 闭式与 `SphereKit.deltaY` 的一致性、以及 `eta` 支到 `bank_IXPOTPA`
  的 `etaY` 语义，都是下一步真实析取支闭合的前置。

## §8 复验命令

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/ixpotpa-collapse-pilot-w1/patch.diff   # PASS

# 车道池（复制式；本快照不含池）
/tmp/ixpotpa-collapse-pilot-w1/lane_compile.sh Kepler/Text/TaylorSecond/NLI6/IxpotpaCollapseKit
/tmp/ixpotpa-collapse-pilot-w1/lane_compile.sh Kepler/Text/TaylorSecond/NLI6/IxpotpaLeaf5
/tmp/ixpotpa-collapse-pilot-w1/lane_compile.sh Kepler/Text/TaylorSecond/NLI6/IxpotpaLeaf5Pos
/tmp/ixpotpa-collapse-pilot-w1/lane_compile.sh Kepler/Text/TaylorSecond/NLI6/IxpotpaLeaf5Probe

grep "depends on axioms" ~/c17_backup/lane_snapshots/ixpotpa-collapse-pilot-w1/logs/final_*.log
```
