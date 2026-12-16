# DELIVERY — `taylor-cert-tighten-w1`（TaylorCert 全箱 Hessian 包络收紧 R&D）

> 车道 `taylor-cert-tighten-w1`（2026-12-02）。**零 Lean / Python only**：
> 不跑 `lake`/`lean`、不碰主仓 `.lake`、不新增 axiom/sorry/证书数据。
> 工作目录 `/tmp/taylor-cert-tighten-w1/`；快照
> `~/c17_backup/lane_snapshots/taylor-cert-tighten-w1/`（0 symlink）。
> 主仓 tracked 零改动。Python 一律 `python3 -I`。
>
> **口径（编排者 2026-12-02 两线更新，已按此重排）**：
> **(a) 整 prep 箱 3× 线**：HOL 整 prep 箱 = 6,963 pass 叶；3× 预算
> ≈20,889 叶/族。现 kit 的 8,608 叶/族 = **1.24×**（378 族对全 ox3q1h
> 1.60M = 2.03×）⇒ **(a) 已 PASS，不需要更紧的 H**。
> **(b) 子箱 ≤100 叶线（ε_H ≤13）**：本车道的 agg_ratio_H 指标；stretch 目标。
> 本报告每行都标注对象与所测口径。

---

## §0 判词

1. **基线逐位复现**：C549 93 节点叶 `agg_ratio_H = 17.145883109080167`
   （gen lane 17.146）；Ox 11 叶 `median 67.357538 / max 87.383830`
   （gen lane 67.36 / 87.38）；`errq = Σ_ij w_i w_j |e_ij|` 全对称和与 kit
   `errq` **逐位相等**（12/12 build），`term2 = ½Σ_ij w_i w_j |H_ij(c)|`
   用精确点 AD。口径一致。
2. **C549 达标**：路线 (b)（细分 H 求值箱 + union）**k=1（2 子箱）即 9.691**，
   **0.095 s/叶**，slack 从 0.253934 升到 **0.375281**（exact Q，PASS）；
   k=0 的 17.146 本来就 ≤20 且 0.047 s/叶。**C549 两线都过**。
3. **Ox 未达 ≤13**：sound 路线里最好的是路线 (c) 的一阶 Taylor model（TM）
   k=3（8 子箱）：fleet 4 叶 **median 17.683 / max 25.819**，**35.0 s/叶**；
   k=2：22.368 / 31.387 @17.2 s。路线 (b) kit union k=4：31.257/54.123 @8.5 s；
   k=6 仍 46.854 @32.7 s（单叶）。**没有 sound 路线在 ≤1 s/叶 下把 Ox 做到
   ≤20/≤13**。明确原因（当前表示）：kit `e` 的依赖膨胀随细分每 k 只降
   ~0.8–0.9×（fleet_04 k=4→6：54.1→46.9），外推到 20 需 k≈10–17
   （2^10–2^17 子箱，单叶分钟到小时级）；TM 的 O(w²) 余项在 k=0 仍是真值的
   ~40×；N/D 的单项式求值丢相消。**不是叶公式、点值精度或分裂规则的问题**。如实报 `UNRESOLVED`（限定当前表示/引擎/预算，
   不判数学 NO-GO）。
4. **路线 (a) N/D 数值上不可用（不是 soundness 失败）**：代数上精确的因式化
   `f=N/D` 已建出（D = 3 个原子 `delta²U²V²`，N 4,134–13,972 单项式，0.52 s
   一次性），`N(2,0)=2N(1,0)-N(0,0)`、`N(0,2)=2N(0,1)-N(0,0)` 符号逐项验证；
   但叶箱上**单项式/中心形式求值丢失 N、D 的相消**（叶中心
   `Σ|coef·mono(c)|/|P(c)|`：D 2,904、N 32,103、∂²N median 3,424 max 50,784；
   N 区间相对宽 ≈2），H 的 `agg_ratio_H = 738,654`（16.6 s/叶）。
   要救它必须换「保相消」的求值表示（未做）。
5. **认证缺口最小的是路线 (b)**：cover + 每子箱 kit `e_mem`，Lean 侧只多一个
   cover 完备性字段（格式 G2），union 包含是显然的区间包含；`ValidA.h_mem`
   的信任类与现叶 `e_mem` 相同。TM 需要新的 TM 算术 replay（或 generator
   manifest），N/D 需要 ~4k–14k 单项式 × 21 项的内核重放（数据面最大）。
6. **两线结论**：(a) 整 prep 箱 3× 线在 **k=0 kit 上已 PASS**（8,608/6,963 =
   1.24×；378 族 2.03×）；(b) 子箱 ≤100 叶线 **C549 PASS（9.691）**、**Ox 未达**
   （TM k=3 median 17.68，成本 35 s/叶）。

---

## §1 对象、基线与口径

- C549 标定叶：93 节点（91 非零），`lo=[4]^6`、`hi=[11469/2500]^6`、
  `c=21469/5000`、`w=1469/5000`；1 atan / 1 sqrt / 2 inv
  （`C549NLI0.lean:20-27`；kit `expr.DIH1`）。
- Ox S2a `chain_idx2/c2_mfuna` y4 box1：736 节点精确有理 AST（0 sqrt/0 atan），
  `f=-f''/S`，B=0.129913；fleet 8,608 叶（depth 12–17）。AST 的两个无理常数原子
  `A1=2·MM1/π`、`A2=8·MM2/π`；其余常数全为精确有理数（B=129913/10^6 等）。
- 指标（format lane）：
  `agg_ratio_H = errq/(2·term2)`，
  `errq = Σ_i w_i(w_i|e_ii| + 2Σ_{j<i} w_j|e_ji|) = Σ_ij w_i w_j |e_ij|`（全对称和），
  `term2 = ½Σ_ij w_i w_j |H_ij(c)|`（点二阶项，精确有理点 AD）。
- 基线（`logs/baseline.json`、`data/baseline_agg_ratio_H.json`）：

| 对象 | n | median | max | 备注 |
|---|---:|---:|---:|---|
| C549 93 节点 | 1 | **17.145883** | — | errq/2=0.279084，term2=0.016277 |
| Ox fleet 采样叶 | 11 | **67.357538** | 87.383830 | depth 12–17 |
| Ox depth-6 cells | 8 | 5,562.29 | 17,574.15 | 粗盒现象 |
| Ox oracle 72 叶 | 72 | 4,469.18 | 30,313.54 | 上限探针，非 parity 目标 |

`errq == Σ_ij w_i w_j |e_ij|` 在全部 12 个 baseline build 上 `True`
（`logs/baseline.log`）；C549 slack 0.25393418331904016 与 `C549NLI0.lean`
注释逐位一致。

---

## §2 路线 (a)：叶箱上的 N/D 单除法（Ox；C549 N/A）

### 2.1 表示与算法

`gen/factor_rat.py` + `gen/poly_rat.py` + `gen/probe_nd_poly2.py`：

1. 把 736 节点有理 AST 化成精确有理函数 `f = N/D`：
   - 分母按**原子幂的 lcm**维护（δ、各 U、各 V），加法用 max 指数、
     乘法加指数；避免了朴素交叉相乘把 `delta² + delta²` 变成 `delta⁴` 的爆炸；
   - 分母实测只有 **3 个原子**：`[22, 6, 6]` 单项式，指数 `[2,2,2]`
     ⇒ `D = delta²·U²·V²`；`|D| = 3,886` 单项式，deg 28；
   - `N` 对 `(A1,A2)=(0,0),(1,0),(0,1)` 三次 build：`|N| = 4,134 / 11,976 /
     13,972`，deg 26；三次 build 共 **0.52 s**；分母三次完全一致。
2. **仿射性符号验证**（`Evidence §E3`）：`D` 与 A1/A2 无关，
   `N(2,0) ≡ 2N(1,0) − N(0,0)`、`N(0,2) ≡ 2N(0,1) − N(0,0)` 逐单项式相等
   ⇒ `H_ij = H0 + A1(HA−H0) + A2(HB−H0)`，A1/A2 用 kit `const_iv` 的
   Lean 已证有理包围（宽 ~1e-20）做区间组合。
3. Hessian 单除法公式（对 `f=N/D` 直接推，分母 D³）：
   ```
   f_ij = [ N_ij D² − (N_i D_j + N_j D_i + N D_ij) D + 2 N D_i D_j ] / D³
   ```
   `D_i, D_ij` 用 log-导数恒等式从原子区间算（不展开 D²/D³）：
   `D_i/D = Σ_a e_a a_i/a`，
   `D_ij/D = (D_i/D)(D_j/D) + Σ_a e_a(a_ij/a − a_i a_j/a²)`；
   `D>0` 在每个子箱上断言。所有区间运算外向舍入到 2^-256。

### 2.2 soundness 论证

- `N,D` 是 AST 的**精确**有理函数（多点逐值对照通过；`N(2)=2N(1)−N(0)` 等
  符号恒等式通过）；`A1/A2` 的区间来自 kit `REGISTRY`/`const_literals.json`
  的 Lean 已证包围。
- 若 `D` 区间严格正、`N/D` 的区间求值包含真值，则 `f_ij` 公式给出的区间
  包含 `∂²f` 在箱上的真值。公式本身是商法则的恒等式，无近似。
- 因此该路线**在数学上 sound**；失败只在**区间求值的紧度**（下一步）。

### 2.3 实测与失败机理

- 叶箱单项式求值：`N` 的区间相对宽 ≈ **2**（即 `[-2|N|, 2|N|]`），
  因为展开多项式在叶上的系数相消因子很大：

| 多项式 | 项数 | 叶中心 `Σ|coef·mono(c)|/|P(c)|` |
|---|---:|---:|
| `D` | 3,886 | 2,904 |
| `N(fA)` | 11,976 | 32,103 |
| `∂N(fA)` | 9,654 (median) | 6,692 (median) / 8,016 (max) |
| `∂²N(fA)` | 7,889 (median) | 3,424 (median) / 50,784 (max) |

21 个 Hessian 共享这些多项式：`D` 一份（3,886 项）、`N_i` 6 个、`N_ij` 21 个；
`∂²N` 的 21 项 max 10,324 / median 7,889（fA）；没有任何 entry 爆到 cap
（4M），规模本身可承受，失败是相消（下表）。

- 结果：fleet_04_d17 单叶 `agg_ratio_H = 738,654`，**16.6 s/叶**
  （`logs/nd_poly_probe.json`）。`e_abs_max = 32,148` vs 真 `|H| ~ 0.15`。
- 结论：N/D 单除法**代数上 sound、数值上不可用**。要救它需要
  「保相消」的求值（例如按原子/子表达式分组的 Horner、或只对*每个 top-level
  term*做 N/D 而不是全局公分母）；本车道未实现，标 `UNRESOLVED`。
- **C549 不适用**：C549 含 1 sqrt + 1 atan，非有理函数；其 sqrt 参数
  `P=4·y1²·delta` 是多项式，但 atan 链无法进入同一 N/D 表示。

---

## §3 路线 (b)：细分 H 求值箱 + union（kit e 通道）

### 3.1 算法

`gen/probe_subdiv.py` / `probe_subdiv_ext.py` / `probe_subdiv_tags.py`：

1. 从叶箱开始，重复 k 次：对**每个**当前子箱按自身最宽维在**精确有理中点**
   `(lo+hi)/2` 二分 ⇒ `2^k` 个闭子箱（分裂规则与 fleet 相同；不用 float 中点）。
2. 每个子箱用 kit `jet6_v2`（`QitnpeaKit6` 的精确有理镜像，2^-256 外向舍入）
   求全箱 Hessian `e`，取**逐项 union**：
   `H_int_ij = [min_k e^k_ij.lo, max_k e^k_ij.hi]`。
3. 叶 slack 公式不变：`f_int/g_int` 仍用原叶 kit 的点通道；`errq` 用**原叶 w**
   对新 `H_int` 重算；`slack = f_int.lo − (sum2q + errq/2)`。

### 3.2 soundness 论证（写死）

- **覆盖**：每步把每个闭子箱 `[lo,hi]` 按维 `ax` 分成 `[lo,mid]`、`[mid,hi]`
  （`mid=(lo+hi)/2` 精确有理）；二者并 = 原子箱，且内部不相交（只共享边界面）。
  迭代后 `∪_k B_k = B_leaf` 精确成立（`check_union_sound.py` 用有理体积
  逐位验证 `Σvol(B_k)=vol(B_leaf)`，`tile_ok=True`）。
- **每子箱包含**：kit `e` 是 `QitnpeaKit6` 的逐构造镜像；其 VB/PB 传播的
  `e_mem` 语义 = `∀x∈B_k, ∂²f(x) ∈ e(B_k)`（生成器信任类与现叶一致）。
  子箱中心 `y` 取精确中点、`w` 取精确半宽，满足 kit 的 `y∈B_k`、
  `w_i ≥ max(y_i−lo_i,hi_i−y_i)` 前提。
- **union 包含**：`∀x∈B_leaf`，存在 k 使 `x∈B_k`；`∂²f(x)∈e(B_k)` ⊆
  `[min lo, max hi]`。所以 `H_int` 是叶箱上的 sound 包络。
- **slack 单调性**：`errq` 只通过 `|H_int_ij|` 的上界
  `max(|lo|,|hi|)` 进入；任何包含真值的区间都给出合法上界。
- 采样自检（**诊断，不是证明**）：C549 k=1、fleet_00 k=2（kit union）与
  fleet_00 k=1（TM union）各 4,200 个随机点 × 21 项，**0 violations**；
  `tile_ok=True`（`logs/union_sound_check.json`）。

### 3.3 结果

| 对象 | k=0 | k=1 | k=2 | k=3 | k=4 | k=5/6 |
|---|---:|---:|---:|---:|---:|---:|
| **C549** | 17.146 | **9.691** | 7.609 | 6.121 | 5.107 | — |
| C549 s/叶 | 0.047 | **0.095** | 0.190 | 0.380 | 0.773 | — |
| Ox fleet 4 叶 median | 69.604 | 52.385 | 40.989 | 34.960 | 31.257 | — |
| Ox fleet 4 叶 max | 87.384 | 76.931 | 68.992 | 61.288 | 54.123 | — |
| Ox fleet s/叶 median | 0.53 | 1.08 | 2.16 | 4.30 | 8.53 | — |
| fleet_04_d17（最坏） | 87.384 | 76.931 | 68.992 | 61.288 | 54.123 | 50.497 / 46.854 |
| d6_07 | 6,484.5 | 2,547.6 | 812.6 | 392.0 | — | — |
| oracle_00 | 16,515.4 | 5,892.0 | 1,579.5 | 704.0 | — | — |

- C549 k=1 slack（exact Q）= **0.375281**（k=0 0.253934；k=2 0.409165），
  `errq` 0.558169 → 0.315475 → 0.247708（`logs/slack_check_c549.json`）。
- 收敛慢：fleet_04 从 k=4 到 k=6 只 54.1→46.9；外推要到 20 需 k≈13–17
  （2^13–2^17 子箱）⇒ **kit e 的区间依赖膨胀不是简单细分能消掉的**。

---

## §4 路线 (c)：中心形式 / affine / 一阶 Taylor model

### 4.1 朴素中心形式（H(c) + 区间 ∂H 的界）— sound 但不可用

`gen/probe_centered.py`：`H_int_ij = H_ij(c) ± Σ_k |T_ijk(box)| w_k`，
`T = ∂³f` 用 `taylor_ad` order=3 的精确有理区间 AD（sound）。

| 叶 | agg_ratio_H | s/叶 |
|---|---:|---:|
| fleet_00_d12 | 149,079 | 1.78 |
| fleet_03_d13 | 11,345 | 1.84 |
| fleet_04_d17 | 2,598 | 1.81 |
| fleet_10_d13 | 60,192 | 1.81 |
| C549 | **sqrt 域守卫 FAIL**（P 的区间 [-1075.6, 7294.4] 跨 0） | 0.02 |

T 箱相对真值膨胀 1e3–1e5×（与 gen lane 一致）⇒ 中心形式本身没问题，
**区间 ∂H 的表示**是瓶颈。附：完整箱 naive interval-AD H（不居中）也 sound，
median 10,886 / max 31,900，同样不可用。

### 4.2 一阶 Taylor model（TM）AD — 已实现，最好的 sound 路线

`gen/tm_ad.py`：TM `q(x) = c0 + Σ_i c_i h_i + [rlo,rhi]`，`|h_i|≤w_i`，
系数是**精确有理数**，余项区间显式。只需 `+,-,*,inv`（Ox AST 恰好只有这些）：
- `mul`：`ab = a0b0 + a0B + b0A + [A·B + a0 rb + b0 ra + A rb + B ra + ra rb]`，
  `|A|≤Σ|a_i|w_i`，二次项 `|A·B|≤radA·radB` 进余项；所有区间精确。
- `inv`：`1/(m+δ) = 1/m − δ/m² + δ²/(m²(m+δ))`，
  `|δ|≤D=rad+r`，`|m+δ|≥|m|−D` ⇒ 余项 `≤ D²/(|m|³(1−D/|m|))`；
  要求 `|m|>D`（叶中心 δ、U、V 满足）。
- AD 通道 `v,g[6],H[21]` 用与 `taylor_ad.j_mul/j_inv` 相同的二阶链式法则，
  只是值换成 TM；`H` 的线性系数 = 精确三阶导数，余项 O(w²)。
- H 箱：`[c0 − Σ|c_i|w_i + rlo, c0 + Σ|c_i|w_i + rhi]`。
- **A1/A2**：三次 build（0/1）+ 仿射组合（§2.1 的恒等式已符号验证）；
  A1/A2 用 kit 的 Lean 已证有理包围。

**soundness**：TM 每个 op 的余项是显式上界（精确有理不等式）；AD 是标准
二阶链式法则；H 箱是 TM 在箱上的外包围；A1/A2 仿射组合的恒等式已逐项符号
验证。全部常数精确有理（无理常数只在 A1/A2 原子里，已由 kit 包围）。
采样自检：fleet_00 k=1 TM union，0/4,200 violations。

### 4.3 结果

| 对象 | k=0 | k=1 | k=2 | k=3 |
|---|---:|---:|---:|---:|
| Ox fleet 4 叶 median | 44.095 | 31.118 | 22.368 | **17.683** |
| Ox fleet 4 叶 max | 45.040 | 37.419 | 31.387 | 25.819 |
| s/叶 median（3 build） | 4.32 | 8.85 | 17.24 | 35.01 |
| fleet_00_d12 | 43.430 | 29.442 | 22.195 | **16.195** |
| fleet_03_d13 | 29.329 | 21.214 | 14.594 | **12.347**（≤13） |
| fleet_04_d17 | 45.040 | 37.419 | 31.387 | 25.819 |
| fleet_10_d13 | 44.761 | 32.793 | 22.542 | 19.172 |
| d6_07 | 1,684.9 | 905.2 | — | — |
| oracle_00 | 3,263.5 | 1,633.7 | — | — |

- TM k=0 已比 kit k=0 好 1.6×（fleet median 44.1 vs 69.6）/ 3.8×（d6 1,685 vs 6,485）
  / 5.1×（oracle 3,264 vs 16,515），成本 4.3 s/叶。
- k=3 有 2/4 叶 ≤20（fleet_00 16.19、fleet_03 12.35），但 fleet_04 仍 25.82；
  成本 35 s/leaf。**未达「≤13 且 ≤1 s/叶」**。

---

## §5 报告矩阵（全部实测）

对象：C549 93 节点叶；Ox fleet 4 代表叶（d12/d13/d13/d17）；d6_07；oracle_00。
口径：`agg_ratio_H` 是**子箱 ≤100 叶线**的 per-leaf 指标；整 prep 箱 3× 线
用叶数（§6）。

k = 2^k 子箱数（k=0,1,2,3,4,6 ⇒ 1,2,4,8,16,64 子箱）；all rows certified
enclosures（sound），采样只用于实现自检。

| 路线 | C549 | Ox fleet median/max | Ox d6/oracle | s/叶（Ox） | sound? | 认证缺口 |
|---|---:|---:|---:|---:|---|---|
| 基线 kit `e` | 17.146 | 67.36 / 87.38 | 5,562 / 4,469（全 8/72） | 0.50 | 是（kit） | 现 `e_mem` 信任类 |
| **(b) kit union k=1** | **9.691** | 52.39 / 76.93 | 2,548 / 5,892 | 1.08 | 是（union） | cover + 子箱 `e_mem` |
| **(b) kit union k=4** | 5.107 | 31.26 / 54.12 | — | 8.53 | 是 | 同上（16 子箱） |
| **(b) kit union k=6** | — | 46.85（fleet_04 单叶） | — | 32.72 | 是 | 64 子箱 |
| **(c) naive 中心 T** | FAIL（sqrt guard） | 35,769 / 149,079 | — | ~1.8 | 是 | 新 ∂³ 箱义务 |
| **(c) TM k=0** | N/A（sqrt/atan） | 44.10 / 45.04 | 1,685 / 3,264 | 4.32 | 是（TM） | TM replay / manifest |
| **(c) TM k=2** | N/A | 22.37 / 31.39 | — | 17.24 | 是 | 同上 |
| **(c) TM k=3** | N/A | **17.68 / 25.82** | — | **35.01** | 是 | 同上 |
| **(a) N/D 单除法** | N/A（非有理） | 738,654（fleet_04 单叶） | — | 16.6 | 代数 sound，求值失败 | 4k–14k 单项式重放 |
| naive full-box interval AD | FAIL | 10,886 / 31,900 | — | ~1.8 | 是 | 同 `e_mem` 但更松 |

C549 结论：**(b) k=1 = 9.691 ≤13，0.095 s/叶** ⇒ 子箱线 PASS；k=0 17.146
≤20，0.047 s/叶 ⇒ 3× 线 PASS。

Ox 结论：**没有 sound 路线在 ≤1 s/叶 达 ≤20**；最好的 sound 前沿是
TM k=3（17.68 median，35 s/叶）与 (b) k=4（31.26，8.53 s/叶）。

---

## §6 8,608 叶成本外推（CPU·h/族）与两线验收

| 路线 | s/叶 | 8,608 叶 CPU·h | 备注 |
|---|---:|---:|---|
| kit k=0（现状） | 0.50 | **1.20** | 叶数 8,608 = 1.24× HOL 6,963 |
| (b) k=1 | 1.08 | 2.58 | C549 达标；Ox 52.4 |
| (b) k=4 | 8.53 | 20.39 | Ox 31.3 |
| (b) k=6 | 32.72 | 78.23 | Ox 46.9（单叶） |
| (c) TM k=0 | 4.32 | 10.33 | Ox 44.1 |
| (c) TM k=2 | 17.24 | 41.22 | Ox 22.4 |
| (c) TM k=3 | 35.01 | 83.72 | Ox 17.7 |
| (a) N/D | 16.6 | 39.68 | 数值不可用 |

HOL 锚：每 pass 叶 1.402 / 3.606 s；整 prep 箱 6,963 叶 =
**2.71–6.98 CPU·h**；3× 预算 = 20,889 叶/族。
- **(a) 整 prep 箱线**：kit k=0 的 8,608 叶 = **1.24×**（<3×）；378 族
  3.25M vs HOL 1.60M = 2.03×（编排者口径）。**已 PASS，无需收紧 H**。
- **(b) ≤100 叶子箱线**：C549 PASS（9.691）；Ox 未达（TM k=3 median 17.68）。

---

## §7 进 `ValidA.h_mem` 的认证缺口（逐路线）

`ValidA.h_mem : ∀x∈box, ∂²f(x) ∈ H_int` 是 checker 的前提（`tmCheckA_sound`
的 hypothesis），**不由 checker 自动证明**。三条路线的缺口：

1. **(b) 细分 union（最小）**：证书 = 原叶 + 子箱列表（cover）+ 每子箱
   `H_int^k`。Lean 侧新增义务只有：① cover 完备（前缀树/体积划分，格式 G2
   已有草案）；② union 区间包含（`min/max` 的逐项包含，纯算术）；③ 每子箱
   `e_mem`（与现叶同一信任类：kit 的 Lean 证明或 generator manifest）。
   没有新数学；f/g 仍用原叶点通道。**推荐作为 Phase 1 的可认证收紧路线。**
2. **(c) TM（中等）**：证书 = 三次 A1/A2 build 的 TM 系数 + 余项（精确有理）
   或最终 H_int + manifest。TM 算术 replay 需要在 Lean 里新写 TM 的
   `mul/inv` 余项引理（或只信生成器）；A1/A2 仿射组合的恒等式已符号验证，
   可在 Lean 里用一次线性代数检查。**新义务 = TM 算术层，不是新数学。**
3. **(a) N/D（最大）**：证书 = N,D 的多项式 DAG + 21 个 H 的公式。Lean
   重放要对 4k–14k 单项式 × 21 项做区间求值，数据面/内核成本最大；好处是
   代数上最容易人工审计（N,D 就是 AST 的精确有理形式）。当前数值上也不可用。
4. **负控提醒**（format lane 已测）：一致收窄 `H_int` 并同步改 `slack` 时
   算术检查器无法拒绝；只能由 `Valid.e_mem` 的语义义务拦住。所有路线都
   继承这一性质。

---

## §8 UNRESOLVED / 下一步（限定当前表示/引擎/预算，不判数学 NO-GO）

1. **Ox ≤13 且 ≤1 s/叶：未达**（UNRESOLVED）。sound 前沿：TM k=3 median
   17.68 @35 s/叶；TM k=2 22.37 @17.2 s；kit k=4 31.26 @8.5 s。
   若要 ≤13，按当前趋势需 TM k≈4–5（70–140 s/叶）或 QTM。
2. **已识别的两条提速/收紧路径（未实现）**：
   - **二阶 Taylor model（QTM）**：保留二次项，余项 O(w³)；预计把 TM 的
     e_width 从 40× 真值降到 ~1×，从而 k=0 就可能 ≤13；代价是 QTM mul/inv
     系数更多（~10–30 s/叶，仍 >1 s）。
   - **单 build 仿射系数 TM**（把 A1/A2 做成第 7/8 个 TM 变量，或系数取
     `(c0,cA1,cA2)` 三元组）：把 3 build 降到 ~1.6× 单 build ⇒ TM k=2 从
     17.2 s 降到 ~9 s，TM k=3 从 35 s 降到 ~19 s。仍不达 1 s。
   - 若允许 float64 外向区间（`nextafter` 逐步加宽）做 TM，可再 ~10–50×，
     但需单独的 soundness 论证与审计。
3. **路线 (a) 的救法**：保相消的求值（按 top-level term 的 N/D、或按原子
   分组的 Horner/子表达式 DAG），或直接在 Lean 里对 N/D 做精确有理重放
   （数据面大）。当前全局 N/D 的单项式求值不可用。
4. **C549 端到端 Lean 未跑**（零 Lean 车道）；`H_int` 数据格式按 gen lane 的
   `CertA` 线格式，可直接复用。
5. **oracle/d6 粗盒**：即使 TM k=1 仍 905/1,634；这些盒不是目标叶形，报告只
   作对照，不当作 parity 目标（与 SPEC_NOTE §C.5 一致）。

---

## §9 合规

- 零 Lean：未跑 `lake build`/`lean`/`auto_gate.sh`/地图仪器；未碰主仓 `.lake`。
- 主仓 tracked 零改动（`git status` 见 Evidence §E7）。
- 快照 `~/c17_backup/lane_snapshots/taylor-cert-tighten-w1/`：0 symlink；
  `SHA256SUMS` 全 OK。
- 未新增 `axiom`/`sorry`/`admit`/`native_decide`（本车道不产 Lean 证明）。
- Python 一律 `python3 -I`；所有数字带日志/命令出处；取不到标 UNRESOLVED，
  未估未编。
