# DELIVERY — `mvt-collapse-kit-w1` (2026-12-01)

> 车道：`mvt-collapse-kit-w1`（Lean 工具车道，NLI6 检查器 `collapse(i, side)` 规则）。
> 主仓 `~/repos/kepler-conjecture-lean4`，**零 tracked 改动、零仓内未跟踪文件**。
> 车道工作区 `/tmp/mvt-collapse-kit-w1/`；工具链 Lean 4.32.2（`leanprover--lean4---v4.32.2`），
> 岛协议单文件编译（`nice -n 19 -j 1 --threads=1`，逐次过 `orch_guard.sh`）。
> 产物快照：`~/c17_backup/lane_snapshots/mvt-collapse-kit-w1/`。

## §0 判词

| 项 | 判词 | 证据 |
|---|---|---|
| MVT 健全性引理 | **CLOSED（标准三）** | `exists_slope_segment` / `mono_along_of_PBq_nonneg` / `mono_along_of_PBq_nonpos`：`#print axioms` = `[propext, Classical.choice, Quot.sound]` |
| `collapse(i, side)` 节点 + `checkCollapse` | **AVAILABLE（标准三 / 零公理）** | `checkCollapse` 是纯 Bool 计算（`#print axioms` → 不依赖任何公理）；`checkCollapse_*` 经 `PBqN_*_of_check` 桥到语义 |
| 语义终端（面正 ⇒ 盒正） | **CLOSED（标准三）** | `pos_of_collapse_lo_box` / `pos_of_collapse_hi_box` / `pos_of_collapse_check_lo` / `_hi` |
| 微型端到端探针 | **PASS（合成例，非真实 IXPOTPA 叶）** | `probe_end_to_end`：kernel `decide` 的 `checkCollapse` + `hMulN`/`dMul` 组合 jet ⇒ `∀ x ∈ [1,2], 0 < x²`；标准三 |
| 真实 IXPOTPA / 8293 pilot（G3/G5） | **不在本车道范围；未做** | 本车道只交付规则与 checker，不发射树、不宣称叶数下降 |

**一句话**：HOL `allow_derivatives` 的「导数定号 ⇒ 盒维数塌缩」规则，其 Lean 侧
健全性缺口已按最小形态补上：数据检查 `checkCollapse`、MVT 语义桥、面终端三层全部
标准三；现有 `checkNLI6` 与任何既有定义**零改动**，接入是纯组合（§5）。

## §1 API 地图（逐条 `#check`/源文件行号核实）

### §1.1 数据层（`Kepler/Text/TaylorSecond/NLI6/Jet6.lean`）

| 名称 | 行 | 确切类型 / 语义 |
|---|---|---|
| `Jet n` | `Jet6.lean:40` | `structure Jet (n : Nat) where v : QI; g : Fin n → QI; e : Fin n → Fin n → QI`。无证明字段，全部通道内核可约简；`e` 只读下三角，`eL` 做对称转置（`Jet6.lean:47`）。 |
| `Jet.g` | 同上 | `Fin n → QI`：**中心点**的梯度区间通道；通道 `i` 的语义由 `JetEqN.g` 绑定到 `partial1 i f c`（见 §1.2）。 |
| `dPB w X i` | `Jet6.lean:83` | `QI` 值：`[g i.lo − Σ_k w_k·|eL i k|, g i.hi + Σ_k w_k·|eL i k|]`。HOL `eval_m_taylor_partial_bound`；`w` 是**盒半宽**（不是端点差的一半以外的量）。 |
| `dSlackOk w X` | `Jet6.lean:92` | 既有 pass 终端 `(dInfl w X).lt X.v.lo`；本车道不改。 |

### §1.2 语义层（`Kepler/Text/TaylorSecond/NLI6/Sem.lean`）

| 名称 | 行 | 确切类型 / 语义 |
|---|---|---|
| `HOL2JetN D c wQ f` | `Sem.lean:79` | `v : QInterval`；`g : Fin n → QInterval`；`e : (i j : Fin n) → j ≤ i → QInterval`；`hc : c ∈ D`；`diff2c : ∀ x ∈ D, ContDiffAt ℝ 2 f x`；`v_mem : v.mem (f c)`；`g_mem : ∀ i, (g i).mem (partial1 i f c)`；`e_mem : ∀ x ∈ D, ∀ i j (hij : j ≤ i), (e i j hij).mem (partial2 j i f x)`。 |
| `JetEqN J X` | `Sem.lean:151` | `v : J.v = X.v.toQI`；`g : ∀ i, J.g i = (X.g i).toQI`；`e : ∀ i j, eLN J i j = (X.eL i j).toQI`。即证书数据 `X` 是语义 jet `J` 的**精确网格值**。 |
| `PBqN J i` | `Sem.lean:130` | `[g i.lo − Σ_k wQ_k·|eLN i k|, g i.hi + Σ_k wQ_k·|eLN i k|]`。**盒上**（不是中心点）的 `∂_i f` 包络。 |
| `PBq_eqN` | `Sem.lean:224` | `JetEqN J X → (∀ k, (w k).toQ = wQ k) → PBqN J i = (dPB w X i).toQI`。数据/语义的逐通道桥。 |
| `mem_PBQN` | `Sem.lean:307` | `(J) → hconv → hw → x ∈ D → (PBqN J i).mem (partial1 i f x)`。**这是 `g`/`dPB` 通道与真实函数 `partial1` 的唯一语义接口**：`g i` 只包 `∂_i f(c)`（`g_mem`），盒上每个 `x` 的 `∂_i f(x)` 由 Hessian 行和的 `PBqN` 包住（经一阶 Taylor `taylor2N_lower/upper`）。 |
| `partial1 i f x` | `Basic.lean:24` | `fderiv ℝ f x (coord i)`；`partial2 j i f x = fderiv ℝ (fun y => partial1 i f y) x (coord j)`（`Basic.lean:28`）。 |
| `Box lo hi` | `Basic.lean:32` | `{x | ∀ i, x i ∈ Set.Icc (lo i) (hi i)}`（闭坐标盒）。 |

### §1.3 盒凸性 / 宽度的可用形态

`HOL2JetN` 的 Taylor 界消费两个实例前提（不是 structure 字段）：

* `hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc 0 1, (fun i => c i + t * (x i - c i)) ∈ D`
  — 以 `c` 为星点的段闭性；每个真实叶的 `NLCtx` 自带（`Sound.lean:73` `hconv` 字段，
  C549 的 `ctxC` 从 `boxC` 凸性证）。
* `hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ)` — 盒宽度覆盖；同样在 `NLCtx`（`Sound.lean:85`）。

**塌缩需要比 `hconv` 更强的东西**：任意两个盒点 `x,y` 的连线仍在 `D`（`hconv` 只给
`c→x`）。本模块对 `D = Box lo hi` **内部证明**了它（`box_seg_mem`），因此真实叶
（`D` 都是 `Box` 形）无需新增假设；对一般 `D` 的通用引理保留 `hseg` 参数
（`mono_along_of_PBq_nonneg/_nonpos`），供非 Box 域使用。

### §1.4 证书里梯度通道如何对应真实函数

1. `X.g i`（数据）↔ `J.g i`（语义）↔ `∂_i f(c)`（`JetEqN.g` + `g_mem`）；
2. `dPB w X i`（数据）↔ `PBqN J i`（语义）↔ `{∂_i f(x) | x ∈ D}` 的包络（`PBq_eqN` + `mem_PBQN`）；
3. 塌缩判定用 **`dPB`**，不用 `g`：中心点梯度定号不足以推出盒上单调（`g` 只有一个点），
   `dPB` 的 Hessian 行和把定号扩展到整个盒。这正是 RECON §5(e) 记的「`dPB` 已存在但
   没有盒上导数定号的公开引理」缺口的闭合点。

## §2 MVT 健全性引理

### §2.1 陈述

```lean
theorem exists_slope_segment {n} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)} {x y}
    (hdiff : ∀ z ∈ D, ContDiffAt ℝ 1 f z)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun k => x k + t * (y k - x k)) ∈ D) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      f y - f x = ∑ k, (y k - x k) * partial1 k f (fun k => x k + t₀ * (y k - x k))
```

证明用 Mathlib `exists_hasDerivAt_eq_slope`（与 `TaylorN.taylor2N_upper:323` 同一
引理、同一参数序），沿段 `γ t = x + t(y−x)` 取 `G = f ∘ γ`；方向导数用
`clm_apply_eq_sum_coordN` 展开成 `Σ_k (y_k−x_k)·partial1_k f(γ t₀)`。

### §2.2 两个单调性推论

```lean
theorem mono_along_of_PBq_nonneg (J : HOL2JetN D c wQ f) hconv hseg hw
    (hPB : 0 ≤ (PBqN J i).lo) (hx : x ∈ D) (hy : y ∈ D)
    (heq : ∀ k, k ≠ i → x k = y k) (hle : x i ≤ y i) : f x ≤ f y

theorem mono_along_of_PBq_nonpos (J : HOL2JetN D c wQ f) hconv hseg hw
    (hPB : (PBqN J i).hi ≤ 0) (hx : x ∈ D) (hy : y ∈ D)
    (heq : ∀ k, k ≠ i → x k = y k) (hle : x i ≤ y i) : f y ≤ f x
```

`hPB` 从 `mem_PBQN` 转成 `partial1` 的逐点号，再乘 `(y i − x i) ≥ 0` 收口。
`hconv` 只用于 `mem_PBQN` 的 Taylor 前提；`hseg` 用于段上取点。

### §2.3 对盒的可直接用形态（`D = Box lo hi`）

* `box_seg_mem`：`x,y ∈ Box lo hi` ⇒ 段 ∈ `Box lo hi`（凸性，内部证明）。
* `box_update_mem`：`x ∈ Box`、`lo i ≤ v ≤ hi i` ⇒ `Function.update x i v ∈ Box`。
* `collapse_lo_box`：`0 ≤ (PBqN J i).lo` ⇒ `f (update x i (lo i)) ≤ f x`。
* `collapse_hi_box`：`(PBqN J i).hi ≤ 0` ⇒ `f (update x i (hi i)) ≤ f x`。
* `pos_of_collapse_lo_box` / `_hi_box`：面正 ⇒ 盒正（终端）。
* `pos_of_collapse_check_lo` / `_hi`：把 `checkCollapse = true` 作为唯一新增前提
  （Batch 2 包装接口）。

## §3 `collapse(i, side)` 证书节点与 checker

### §3.1 表示（最小可用）

```lean
inductive CollapseSide where | lo | hi
structure CollapseNode (n : Nat) where
  i : Fin n
  side : CollapseSide

def checkCollapse (w : Fin n → QR) (X : Jet n) (nd : CollapseNode n) : Bool :=
  match nd.side with
  | .lo => dZero.le (dPB w X nd.i).lo      -- 0 ≤ (dPB).lo
  | .hi => (dPB w X nd.i).hi.lt dZero      -- (dPB).hi < 0
```

* 端点不单独存：塌缩面由父盒的 `lo i` / `hi i` 决定（HOL `has_monotone` 同样把
  面钉在当前胞的边界 `x_j`/`z_j`，`recurse.hl:189-201`）；这样语义终端无需额外
  「端点在盒内」证明。
* 符号约定（**发射器必须按此**）：NLI 的 pass 终端是「函数为正」，所以塌缩的是
  **最小值面**：`lo` 侧要求 `∂_i f ≥ 0`（下表面最小），`hi` 侧要求 `∂_i f < 0`
  （上表面最小）。HOL 的 `has_monotone` 为反例搜索选的是**最大值面**
  （`allpos` → 右边界、`allneg` → 左边界），单调性定理相同、保留的面相反。
* `hi` 用严格 `< 0`，与 HOL `allneg = upper_partial < 0` 一致；数学上 `≤ 0`
  已足够（本模块的 `collapse_hi_box` 就接受 `≤ 0`），checker 从宽是后续
  pilot 的单行决策（未做，见 §7 U-6）。

### §3.2 健全性链（全部标准三）

| 引理 | 作用 |
|---|---|
| `PBqN_lo_nonneg_of_check` | `checkCollapse w X ⟨i,.lo⟩ = true` + `JetEqN` + `hW` ⇒ `0 ≤ (PBqN J i).lo` |
| `PBqN_hi_neg_of_check` | 同上 `hi` ⇒ `(PBqN J i).hi < 0` |
| `mono_along_of_PBq_nonneg` / `_nonpos` | MVT ⇒ 沿轴单调 |
| `collapse_lo_box` / `_hi_box` | 面支配全体盒点 |
| `pos_of_collapse_lo_box` / `_hi_box` | 面正 ⇒ 盒正 |
| `pos_of_collapse_check_lo` / `_hi` | 上一条 + 数据桥（包装接口） |

`#print axioms` 原文见 `Evidence.md` §1：14 条新声明全部
`[propext, Classical.choice, Quot.sound]`，`checkCollapse` 不依赖任何公理；零 `sorryAx`。

## §4 微型端到端探针（合成例，**不是**真实 IXPOTPA 叶）

`MVTCollapseProbe.lean`（150 行）：

* 函数 `probeF x = (x 0)^2`，盒 `[1,2]`，中心 `3/2`，半宽 `1/2`；
* 语义 jet：`hCoordN` → `hMulN`（经 `gridJetN`），数据 jet：`dCoordK` → `dMul`；
  `JetEqN` 由既有 `stepCoordN` / `stepMulN` 组合得到（无手写证书数据）；
* `dPB = [3−1, 3+1] = [2,4]`；
* **kernel 判定**：`probeCheckLo : checkCollapse probeW probeX ⟨0,.lo⟩ = true := by decide +kernel`；
  `probeCheckHiFalse : … ⟨0,.hi⟩ = false`（`4` 不 `< 0`）；
  递减合成数据 `3 − x`（梯度 `−1`，Hessian 0）上
  `probeCheckHiTrue : checkCollapse … ⟨0,.hi⟩ = true`；
* **端到端**：`probe_end_to_end : ∀ x ∈ Box probeLo probeHi, 0 < probeF x`，由
  `pos_of_collapse_check_lo`（数据检查 → `PBqN` → MVT → 面终端）得到，标准三。

量（本机，岛协议，`-j 1 --threads=1`，`nice -n 19`）：

| 文件 | wall | 峰值 RSS | olean |
|---|---|---|---|
| `MVTCollapse.lean`（374 行，18,159 B） | **4.31 s** | **5.76 GB** | 596,904 B |
| `MVTCollapseProbe.lean`（150 行，5,970 B） | **3.48 s** | **5.74 GB** | 251,632 B |
| 对照：`Sem.lean` 岛探针（最深消费叶，链路健康） | 25.87 s | 5.78 GB | — |

`decide +kernel` 只用于 `checkCollapse` 的 Bool 判定（QR 是 `Int`/`Nat` 可约简表示）；
语义部分一律走证明项，`native_decide` 零使用。

## §5 Batch 2 接入点（设计，未改既有 checker）

### §5.1 为什么是「独立可组合」

`checkNLI6`（`Sound.lean:559`）的终端是 `∀ x ∈ ctx.D, 0 < (sRoot cert ctx sStep).f x`，
没有盒分裂/塌缩节点概念；把 collapse 塞进去需要给 `NLICert`/`NLCtx` 加字段
（改既有定义，禁止）。因此本车道交付**独立 checker + 终端引理**，接入是
「父证书 + 子面证书」的组合，不改任何既有声明。

### §5.2 建议的数据结构（Batch 2 实现）

```lean
structure CollapseCertNode (n : Nat) where
  parentLo  : Fin n → QR
  parentHi  : Fin n → QR
  parentCq  : Fin n → QR
  parentWq  : Fin n → QR
  parentJet : Jet n          -- 父盒的网格 jet（tag-7 literal 形态）
  node      : CollapseNode n -- 轴 + 面
  child     : NLICert n      -- 塌缩面上的子证书
```

### §5.3 证明义务（逐条对应本模块引理）

设父盒 `Box lo hi`（`lo = parentLo.toQ`、`hi = parentHi.toQ`），父语义 jet
`parentJ : HOL2JetN (Box lo hi) c wQ f`，`parentX = parentJet`：

1. **父 jet 正确**：`ha : JetEqN parentJ parentX`；`hW : ∀ k, (parentWq k).toQ = wQ k`。
2. **数据检查**：`hck : checkCollapse parentWq parentX node = true`（kernel `decide` 可判）。
3. **面证书**：子证书在面盒上通过 `checkNLI6_sound`：
   * `lo` 侧：`D_child = Box lo (Function.update hi i (lo i))`（即 `x_i = lo_i` 面），
     `c' i = lo i`、`w' i = 0`，其余坐标沿用；
   * `hi` 侧：`D_child = Box (Function.update lo i (hi i)) hi`，`c' i = hi i`、`w' i = 0`。
   子证书给 `∀ y ∈ D_child, 0 < f y`（同一函数 `f`，重新在面中心发射 jet）。
4. **面 → 父盒的包含**：`D_child ⊆ Box lo hi`（`Glue.lean` 的
   `box_update_hi_subset` / `box_update_lo_subset`，或 `Box` 逐坐标展开），于是
   `hface : ∀ y ∈ Box lo hi, y i = lo i → 0 < f y`（`lo` 侧）由子证书结论直接得到；
   `hi` 侧同理。
5. **收口**：
   ```lean
   pos_of_collapse_check_lo (J := parentJ) hw ha hW hck hface
   -- 或 pos_of_collapse_check_hi
   ```
   给出 `∀ x ∈ Box lo hi, 0 < f x`，即父盒的 pass 终端。

### §5.4 发射器侧（未做，明确留给 pilot）

* 父盒 jet literal 的发射（当前 `NLICert` 的 tag-7 literal 只在叶 DAG 内；Batch 2 需要
  box 级 literal 或一个 `dMul`/`dAdd` 的父盒求值点）；
* 选轴/选面：对每个候选 `(i, side)` 计算 `dPB`，按 §3.1 符号约定挑；
* 子面证书重定心（`c' i = lo i` 或 `hi i`，`w' i = 0`，其余不变）；
* 证书树格式加 `CollapseCertNode` 节点 + 子证书引用。

## §6 预算 / 纪律

* 源码：`MVTCollapse.lean` **374 行**（MVT + checker + 终端，落在 200–400 行 EST 内），
  probe 150 行；合计 524 行（单件均 < 450 行止损线）。
* 编译：本车道共 7 次 island 编译（Sem 探针 1、API `#check` 1、模块 3 轮、probe 2 轮），
  ≤ 30 次预算；并发恒 1；全部过 `orch_guard.sh`（lean=0 / rss=0 / pressure=1 起始）。
* 墙钟：约 40 分钟（含池拷贝）。
* 池纪律：`rsync -a` 复制式（14 GB，13,708 Kepler oleans）；主仓池拷贝中 4 条 **pre-existing**
  `shadow/` symlink 在车道池中剔除（主仓不动），车道池 `find -type l | wc -l = 0`；
  入池/回灌全用复制，无 symlink。开池三查见 `Evidence.md` §3。

## §7 残件 / UNRESOLVED（限定「当前表示/当前引擎」）

| # | 项 | 缺口 | 收口路径 |
|---|---|---|---|
| U-1 | 父盒 jet literal | `NLICert` 现在只有叶 DAG 内的 tag-7 literal；collapse 需要 box 级 `Jet n` + `JetEqN` | Batch 2 发射器：复用 tag-7 literal 或父盒 DAG 求值 |
| U-2 | 子面证书重定心 | 面盒的 `NLCtx`（`hc`/`hconv`/`hw`）与 `c'`/`w'` 重算 | 发射器生成；面盒仍是 `Box`，`hconv` 可像 C549 `ctxC` 一样证 |
| U-3 | 真实 IXPOTPA / 8293 叶 pilot（G3/G5） | 未发射、未测叶数；本车道不宣称叶数下降 | 后续 pilot（RECON §6） |
| U-4 | 6D `checkCollapse` 单次成本 | 未单独计时；检查 = 一次 `dPB`（O(n²) QR 运算），合成 n=1 的 kernel 判定亚秒级 | pilot 首叶计时入 G3/G5 |
| U-5 | `hi` 的严格性 | checker 用 `< 0`（HOL `allneg`），数学上 `≤ 0` 已足够 | 若 pilot 需要放宽：改 `checkCollapse` 的 `lt` 为 `≤` + `PBqN_hi_nonpos_of_check`（一行级；本车道未做，避免与 HOL 口径分叉） |
| U-6 | 非 Box 域 | 通用单调引理带 `hseg`；真实叶全是 `Box`，未受影响 | 若出现非 Box 域，需实例证 `hseg` |
| U-7 | 反例面 / 最大值面 | 本模块只做「最小值面」（NLI pass 是正性）；HOL 的反例搜索用最大值面 | 若 pilot 需要证 `f < 0` 或反例搜索，用 `mono_along_of_PBq_nonneg` 的反向读法（`f x ≥ f(lo)`），无需新数学 |

**未判数学 NO-GO**：以上均为工程/发射器缺口，不构成对原命题或方法的否定
（AGENTS §7.2）。

## §8 复验命令

```bash
# 1) patch 纯新增、双侧 a/lean/... b/lean/...、主仓可应用（只读检查，不 apply）
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/mvt-collapse-kit-w1/patch.diff

# 2) 岛协议编译（车道池）
/tmp/mvt-collapse-kit-w1/lane_compile.sh Kepler/Text/TaylorSecond/NLI6/MVTCollapse
/tmp/mvt-collapse-kit-w1/lane_compile.sh Kepler/Text/TaylorSecond/NLI6/MVTCollapseProbe

# 3) axioms（原文见 Evidence.md §1）
grep "depends on axioms\|does not depend" \
  ~/c17_backup/lane_snapshots/mvt-collapse-kit-w1/logs/compile_mvt_03.log \
  ~/c17_backup/lane_snapshots/mvt-collapse-kit-w1/logs/compile_probe_02.log
```

## §9 与 RECON §5(e) 的对应

| RECON 记的缺口 | 本车道交付 |
|---|---|
| MVT 健全性引理（`JetEqN → g 定号 ⇒ sup 面`） | `exists_slope_segment` + `mono_along_of_PBq_*` + `collapse_*_box` + `pos_of_collapse_*` |
| 新 cert 节点 `collapse(i, side)` | `CollapseSide` / `CollapseNode` / `checkCollapse` |
| 零新公理 | 全部标准三；`checkCollapse` 零公理 |
| 发射器（Python） | **未做**（明确不在本车道范围；接入点见 §5） |
| 不改陈述/定义 | 纯新增两个文件，既有声明零改动 |
