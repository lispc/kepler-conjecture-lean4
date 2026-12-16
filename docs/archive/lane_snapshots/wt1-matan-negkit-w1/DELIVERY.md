# DELIVERY — lane `wt1-matan-negkit-w1`（G3：matan 负支 atanh 区间括线套件）

日期：2026-11-24。交付状态：**COMPLETE（RC=0 / error=0 / 22 件全恰标准三 / 零 sorryAx /
自检 0 fail / 主仓 tracked 零改动 / patch 对 `7de78979` 时点 git apply --check PASS）**。

## 0. 一句话

新文件 `lean/Kepler/Text/TaylorSecond/MatanNegKit.lean`（纯新增，670 行 / patch 675 行）：
`matan` 负支（t ∈ (−1, 0]）的 artanh 五阶部分和括线套件——`HasDerivAt Real.artanh`、
下界/上界两项级数差界、负支恒等式、`g(u) = artanh u/u` 单调性、生成器可直接消费的
精确有理点括线引理、跨零/负支 slot 运输、负支 `matanD`/`matanDD` 区间件。Mathlib 无
现成品（`Mathlib.Analysis.SpecialFunctions.Artanh` 只有代数/单调性，无 `hasSum_atanh`），
落地件全部自证。

## 1. 引理清单（22 条，全部 `#print axioms` 恰 `[propext, Classical.choice, Quot.sound]`）

§0 artanh 导数与部分和：
- `lkB_hasDerivAt_artanh {x} (h1 : x < 1) (hm1 : -1 < x) : HasDerivAt Real.artanh (1/(1-x²)) x`
  ——经落库 `Kepler.NliBanks12.nb12_hasDerivAt_artanh`（log-形导数）+ `artanh_eq_half_log`
  eventualEq 桥接（配方第 2 步）。
- `lkB5` / `lkB5_hasDerivAt` / `lkB5_deriv` / `lkB5_zero` / `lkB5_nonneg`：
  五阶部分和 `u + u³/3 + u⁵/5 + u⁷/7 + u⁹/9` 及其导数多项式
  `1 + u² + u⁴ + u⁶ + u⁸`（配方第 1 步，N=5）。
- `lkB_artanh_continuousOn {s} (hs1 : s < 1) : ContinuousOn Real.artanh (Icc 0 s)`。

§1 两项级数差界（配方第 3/4 步，`monotoneOn_of_deriv_nonneg` 单调法）：
- `lkB_gap_deriv`：差函数导数恰 `u^10/(1−u²)`。
- `lkB5_le_artanh {u} (h0 : 0 ≤ u) (h1 : u < 1) : lkB5 u ≤ artanh u`（下界；d(0)=0，d' ≥ 0）。
- `artanh_le_lkB5_add {u uh} (h0 : 0 ≤ u) (hu : u ≤ uh) (h1 : uh < 1) :
  artanh u ≤ lkB5 u + u * (uh ^ 10 / (1 - uh ^ 2))`（上界；M = uh^10/(1−uh²) 字面量；
  d' ≤ 0 由因子级比较 `u^10 ≤ uh^10` 与 `1/(1−u²) ≤ 1/(1−uh²)` 合成，无第二次单调性套件）。
- `lkB_artanh_le_div {u} (h0 : 0 ≤ u) (h1 : u < 1) : artanh u ≤ u / (1 − u²)`（推论）。

§2 负支恒等式与 g 单调性：
- `lkB_matan_neg_eq {u} (h0 : 0 < u) (h1 : u < 1) : matan (-(u ^ 2)) = artanh u / u`
  ——与仓内 `IneqClosureDefs.matan` 定义逐字核对后的真实恒等式（配方核实项 ✓）。
- `lkB_g_mono {a b} (h0 : 0 < a) (hab : a ≤ b) (h1 : b < 1) :
  MonotoneOn (fun u => artanh u / u) (Icc a b)`（g' = (u/(1−u²) − artanh u)/u² ≥ 0）。

§3 生成器最终产品（精确有理端点）：
- `lkB5r` / `lkB5r_cast`：`lkB5` 的 ℚ 镜像与 cast 桥。
- `lkB_matan_neg_pt (tI ql qh : ℚ) (V : QInterval) (htm1 : -1 < tI) (ht0 : tI < 0)
  (hq0 : 0 < ql) (horder : ql ≤ qh) (hq1 : qh < 1)
  (hql2 : ↑ql² ≤ -↑tI) (hqh2 : -↑tI ≤ ↑qh²)
  (hV : V = QInterval.mk (lkB5r ql / ql) ((lkB5r qh + qh * (qh^10/(1−qh²))) / qh)) :
  V.mem (matan ↑tI)`
  ——ql/qh 有理 √ 括线由落库 InvSqrt/√ 底座供给（配方第 5 步；端点方向由
  `lkB_g_mono`（g 增）合成：`g(ql) ≤ g(u) ≤ g(qh)`，ql/qh 两侧各自用 §1 两界，
  **不需要** artanh 自身单调性）。

§4 运输（跨零与负支共用）：
- `lkB_matan_transport (lo hi t) (hm : -1 < lo) (hlt) (htu) Vl Vh hVl hVh :
  (QInterval.mk Vh.lo Vl.hi).mem (matan t)`——分支无关（`nb12w_matan_strictAntiOn`
  覆盖全 (−1, ∞)）；同一引理即负支 slot 组装**与**跨零合成（两端点括线可来自不同支；
  配方"跨零拆段"在 Lean 侧因 StrictAntiOn 全域成立而归一为一条）。端点方向：
  更负的端点携带**上**边（matan 递减）——docstring 显式警告。
- `lkB_matan_neg_slot`：有理 slot 版便捷包装（`-1 < TI.lo ≤ TI.hi ≤ 0`）。
- `lkB_matan_zero : matan 0 = 1`（跨零 slot 的零点）。
- `lkB_matan_cross (tlo thi t) (hm) (hzlo : tlo < 0) (hzhi : 0 < thi) ...`：
  显式跨零合成签名（负支括线在 tlo + 正支括线假设在 thi —— 正支括线本身是
  G2/LeafKit 件，以 `QInterval.mem` 假设注入，不 import 未落库 LeafKit）。

§5 matanD/matanDD 负支件（配方第 6 步）：
- `lkB_matanD_ops_neg (TI VI) (hm1 : -1 < TI.lo) (hneg : TI.hi < 0) (horder) (hVI) :
  slot 上 matanD t ∈ ((const 1 + TI).inv − VI) * ((const 2·TI).inv)`——与落库正支
  ops 同表达式，倒数符号侧条件翻转（1+TI > 0 走 Or.inl；2·TI < 0 走 Or.inr）。
- `lkB_matanDD_pt (tI) (ht0 : tI ≠ 0) ...`：**分支无关** matanDD 点括线（e-区间相干，
  纯区间算术），负支消费时取 tI < 0。
- `lkB_coef_mem (TI) (horder) (hneg)`：负支 slot 上 `3/(4t²)` 的精确系数区间
  `[3/(4·TI.lo²), 3/(4·TI.hi²)]`（t² 在负半轴递减 ⇒ 系数递增；端点方向已按此写死）。
- `lkB_matanDD_ops_neg (TI VI) (hm1) (hneg) (horder) (hVI)`：负支 matanDD **slot** 括线，
  经 `e(t) = 1/(1+t) − matan t` 的系数×区间积与 `(2·TI)⁻¹·B⁻¹·B⁻¹` 全角积合成——
  **不使用** matanDD 在负支的任何单调性假设（`1/(2t(1+t)²)` 非单调，端点积不健全，
  已绕开）。

## 2. 验收原文（`#print axioms`，v9.log 全文 22 行）

```
'Kepler.Text.TaylorSecond.lkB_hasDerivAt_artanh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB5_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB5_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB5_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB5_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_artanh_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_gap_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB5_le_artanh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.artanh_le_lkB5_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_artanh_le_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matan_neg_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_g_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB5r_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matan_neg_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matan_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matan_neg_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matan_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matan_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanD_ops_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_coef_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_ops_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`grep -c sorryAx v9.log` = 0；`grep -c error v9.log` = 0；编译 5.72 s wall / 峰值 RSS
5.80 GB（memlim 12 GB 护栏内、nice 19、槽协议 `pgrep -x lean ≤ 2` 下启动）。

## 3. 数值自检（PR-55：方向与包含性，全精确 Fraction，mpmath 200dps 仅交叉核对）

`scripts/verify_brackets.py`（logs/verify_brackets.out 为完整输出）：**TOTAL FAILS: 0**。

| 形状 | 抽样 | 结果 |
|---|---|---|
| S1 恒等式 matan(−u²)=artanh u/u | u ∈ {1/100,…,9/10} 九点 | 9/9 OK（mpmath 200dps 独立核对）|
| S2 下界 lkB5 ≤ artanh | 同上 | 9/9 OK（精确）|
| S3 上界 artanh ≤ lkB5 + u·M(uh) | 同上（uh = u）| 9/9 OK（精确）|
| S4 点括线（终产品形状，含 ql²≤−tI≤qh² 有理 √ 括线）| t ∈ {−1/100, −1/25, −9/400, −1/16, −1/10, −1/4, −1/2, −9/10, −1/10⁶} | 9/9 OK（精确，方向+包含性）|
| S5 slot 运输方向（antitone 端点别接反）| [−1/4,−1/16], [−1/2,−1/4], [−1/10,−1/50] | 3/3 OK |
| S6 宽度表 | u ∈ {0.01,…,0.7} | 见下 |

S6 宽度（2⁻⁴⁰ √ 括线、N=5）：u=0.01 → 1.2e−14；u=0.05 → 1.6e−13；u=0.1 → 1.0e−10；
u=0.2 → 1.1e−7；u=0.25 → 1.0e−6；u=0.4 → 1.2e−4；u=0.5 → 1.3e−3。

**工作域结论（N=5）**：配方目标「宽度 ≪ 1e−6」在 **u = √(−t) ≲ 0.2** 成立；u ≈ 0.25 时
≈1e−6；更大 u 需升 N。宽度的主导项是上界尾项 `qh^10/(1−qh²)`（log-标度）。
**升 N 路径**：按 PR-32 整文件重生成——`lkB5`/`lkB5r`（添项）、`lkB5_hasDerivAt`
（添导数项）、`lkB_gap_deriv`/`lkB_artanh_le_div`（次数 10→2N、2N+1 项）、
`lkB_matan_neg_pt` 上端公式（10→2N）；其余（恒等式/g 单调/运输/ops）**零改动**。
不 loaf 正则补丁。

## 4. 与配方/任务书的偏差与边界（诚实记录）

1. **恒等式核实**（配方 §1.4 要求先核）：仓内 `matan` 负支定义 =
   `log((1+√(−t))/(1−√(−t)))/(2·√(−t))`，代入 u=√(−t) 恰为 `artanh(u)/u`
   （`Real.artanh x = log √((1+x)/(1−x))` + `artanh_eq_half_log`）——配方形状正确，已按此落地。
2. **上端点公式分组**：`V.hi` 写作 `(lkB5r qh + qh*(qh^10/(1−qh²)))/qh`，与配方
   `lkB5r qh/qh + qh^10/(1−qh²)` 代数恒等（脚本按等值核对）；分组原因 = Lean 证明
   与 `artanh_le_lkB5_add` 直接合成（除法分配的后置代数在 ring 路径下不可靠）。
   生成器按 ℚ 精确计算，两形同值。
3. **未含**：matanDD 在负支 (−1, 0) 的 StrictAnti/端点相干 slot 运输（需三阶导数在负支
   的定号分析，正支对应件 `Wt1MatanDDAnti` 用了专门 arctan 不等式，非本车道配方项；
   负支 slot 级 DD 括线已由 `lkB_matanDD_ops_neg` 的因子-区间路线健全替代）。若 G1
   生成器需要负支 matanDD 端点相干运输，属新缺口，须另派。
4. **导入面**：只 import 落库件（`Kepler.Text.TaylorSecond.QInterval`、
   `Kepler.Text.Wt1TowerKit`）+ 显式 `Mathlib.Analysis.SpecialFunctions.Artanh`。
   未 import 未落库 LeafKit；未改 LeafKit；`/tmp/wt1-leaf-chain-w1` 只读未动。
5. 主仓 tracked 零改动（`git status --porcelain` 空）；patch 对 lane 启动时点 HEAD
   `292b04f7` 之后的文档 commit 无关（纯新增文件），对验收时点 `7de78979`
   `git apply --check` PASS。

## 5. 产物与校验

- `patch.diff`（675 行，双侧 `a/lean/... b/lean/...`，new file）— git apply --check PASS
- `MatanNegKit.lean`（源文件副本，与 patch 内容一致）
- `scripts/compile_one.sh`（槽协议 + memlim 12GB + nice 19 + 孤儿自杀）
- `scripts/verify_brackets.py`（终形状自检，exit 0）/ `scripts/probe_recipe.py`（开工配方探针）
- `logs/v9.log`（RC=0 编译 + 22 条 axioms 审计原文）/ `logs/verify_brackets.out`
  （自检全文）/ `logs/probe1.log`、`logs/probe2.log`（导入面探针）
- `SHA256SUMS`
- 工作区：`/tmp/wt1-matan-negkit-w1/`（lean/ 树 + build/ olean，主池 LEAN_PATH 直编，
  未动主仓 .lake）
