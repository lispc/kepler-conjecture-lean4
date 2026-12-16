# DELIVERY — wt1-leaf-chain-w1 (2026-11-24)

## 0. TL;DR 状态

| 件 | 状态 |
|---|---|
| `Kepler/Text/TaylorSecond/LeafKit.lean` (582 行) | **RC=0，0 error**，12 件声明全部 `[propext, Classical.choice, Quot.sound]` |
| 三数（LeafKit 单文件完整编译） | 墙钟 **9.55 s**（`/usr/bin/time -l`）；峰值 RSS **5.87 GB**；行数 **582** |
| 叶定理 `∀ x∈leafBox, w1F2 … ≤ D11hi ∧ D11hi < 0` | **未完成**（生成器 `gen_leaf.py` 未写；见 §4 精确缺口与已验证配方） |
| G3（matan 负支/atanh 括线） | 已评估：Mathlib 无 atanh 级数引理，需 ~200 行；**建议另派**（配方见 §5） |

`#print axioms` 原文（`logs/LeafKit.PASS.log` 尾）：
```
'Kepler.Text.TaylorSecond.lk_a5_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_a7_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_arctan_wminus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_arctan_wplus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_arctan_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_matan_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_matan_wplus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_matan_u' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_matan_val_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_matanDD_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_matanDD_pt_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lk_matanD_ops' depends on axioms: [propext, Classical.choice, Quot.sound]
```
零 `sorryAx`、零新 `axiom`/`native_decide`。

## 1. LeafKit 内容（落库件 = `patch.diff`）

§0 常量括号（π/√2/mm1/mm2 有理括号 + norm_num 桥）；§1 A7/A5 级数 + `[0,1]` 单调；
§2 三条 arctan 恒等式（`arctan_add` / `arctan_inv_of_pos`）；§3 matan 点括线三形式
（direct `r ≤ 1`、w+ `1 < r < 1.3²`、u `r ≥ 1.3²`，全部落在有理括号上，零新分析）；
§4 运输：`matan` 值 antitone hull、`matanDD` 端点相干 + landed 严格反序运输、
`matanD` 纯区间 ops（`e(t)=1/(1+t)−matan t`，`matanD t=(1/(2t))e(t)`）。

**签名注意（与派单原设计的偏差，均为必要修正，非陈述放松）**：
- `lk_matanD_ops` 增假设 `horder : TI.lo ≤ TI.hi`（`(const 2).mul TI).lo` 是四角 min，
  positivity 只能经 horder 证）；
- `lk_matan_wplus` 需 `hq4 : 1 ≤ ql`（hq3 之外，w− 侧用到）。

## 2. 关键实测（供后续车道直接引用）

1. **2³=8 子盒是硬要求**：单盒 D11.hi=+0.021；4 盒变体最好 +0.00012；8 盒 −0.0120。
2. **只需 Dlt 做角点配对**（D11 = [−0.09749, −0.01199]，hi<0 ✓）；若 aA/aB/aC/d4A/B/C 也纯
   区间 ops 仍过（比全配对 −0.0197 更宽但足够）。全 op 不配对 = +0.046 ✗。
3. matan 六槽（tA,tB,tC,gA,gB,gC）在叶内全部 **direct 形式**（值约 0.003 / 0.09 ≤ 1），
   w+/u 形式本叶用不到（但已备好，跨零叶/负支叶另需 G3）。
4. `out/lean_eval.json` 已含 8 子盒 × 全 slot 的精确有理区间端点（`lit()` 向外取整到 1e-20
   网格，与 Lean 侧语义逐 op 一致，560 项校验 0 失败）。

## 3. 已验证的 Lean 发射模式（两个关键模式已 RC=0 探针验证，`logs/ProbeKit3.log`）

(a) **字面量等式引理**（每个 op-node 一条，PR-55 信任路径：Python 算数、Lean 逐步验）：
```lean
def b0_x4 : QInterval := b0_y4.mul b0_y4
theorem b0_x4_eq : b0_x4 = QInterval.mk ((1:ℚ)/4) ((9:ℚ)/16) := by
  unfold b0_x4 b0_y4 QInterval.mul
  norm_num [min_def, max_def]
theorem b0_x4_pos : (0:ℚ) < b0_x4.lo := by rw [b0_x4_eq]; norm_num
```
深层节点用 `rw [<输入>_eq]` 后 `norm_num [QInterval.mul, …, min_def, max_def]`（浅层，
避免一次性深 norm_num）。

(b) **mem 组合 + cast 桥**（`mem_mul/mem_add/…` 组合，常量槽 cast 用 `simpa only
[Rat.cast_ofNat, Rat.cast_one, Rat.cast_div] using …` 把 `↑(4:ℚ)` 归到 `4`）。

(c) **Dlt 角点配对**（唯一需要单调性的槽）：
```lean
theorem lk_Dlt_anti_y4 {a b y5 y6 : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hs : 4*(y5*y5) + 4*(y6*y6) - 2*(a*a + b*b) - (y5*y5)*(y6*y6) ≤ 0) :
    w1Dlt b y5 y6 ≤ w1Dlt a y5 y6 := by
  unfold w1Dlt
  have hprod : 0 ≤ (b*b - a*a) * (2*(a*a+b*b) - 4*(y5*y5) - 4*(y6*y6) + (y5*y5)*(y6*y6)) :=
    mul_nonneg (by nlinarith) (by linarith)
  nlinarith [hprod]
```
x5/x6 方向同构；符号前提 `hs` 每子盒由自然区间扩张证（Python 已核 p.hi<0），
生成器发射 `have hs : 4*(y5*y5)+… ≤ 0 := by nlinarith [hy5lo, hy5hi, hy6lo, hy6hi, <corner literal>]`。

## 4. 精确缺口（下一轮可直接续作，不需再侦察）

`gen_leaf.py` 待写：按 §3 三模式逐箱发射 ~110 个节点 × 8 箱（≈5–6k 行生成文件），节点清单与
数值全在 `out/lean_eval.json`；叶定理装配 = 3 层 `by_cases`（y_i ≶ 子盒中线）+ 8 个箱引理 +
`D11hi = -0.011986132…`（hi<0 由 `norm_num` 一条）。

注意事项（本轮踩过、已定位）：
- **oleans 必须落在主池 `.lake`**（PR-9：LEAN_PATH 首个含 `Kepler/` 的 entry 独占解析；
  lane 自建 `Kepler/` 树会遮蔽整池）。`scripts/compile_one.sh` 已改为输出到
  `$POOL/<SRC_REL>.olean`（=主仓 `.lake` 未跟踪产物，岛协议允许；可随时删）。
- 组件间接口：每槽 mem 引理只 `unfold` 自己那一个 w1-def（`w1tA` 需同时 unfold `w1tOf`），
  实数侧用 `w1Xxx y4 y5 y6` 应用形式贯通；`simp only [pow_two, div_eq_mul_inv]` 后组合。
- `simpa only [Rat.cast_ofNat, Rat.cast_one, Rat.cast_div] using <组合>` 是常量槽的固定 cast 桥。

## 5. G3（matan 负支，另派配方）

Mathlib 仅有 `Mathlib/Analysis/SpecialFunctions/Artanh.lean`（代数/单调性，无 `hasSum_atanh`）。
配方：`lkB u = Σ_{i<N} u^{2i+1}/(2i+1)`；`HasDerivAt artanh (1/(1−x²))`（经
`artanh_eq_half_log`）；下界 = 单调法（`d'=u^{2N}/(1−u²)≥0`，同 `lk_a5_mono`）；
上界 = `M = uh^{2N}/(1−uh²)` 字面量、`d' = u^{2N}/(1−u²) − M ≤ 0`；
`matan(−u²) = artanh u / u`；运输复用 `nb12w_matan_strictAntiOn : StrictAntiOn matan (Set.Ioi (-1))`
（已覆盖负支）。约 200 行、2–3 个编译轮。

## 6. 交付物

- `patch.diff` — LeafKit.lean 新增（双侧 `a/lean/… b/lean/…`）。
- `lean/Kepler/Text/TaylorSecond/LeafKit.lean`（582 行，RC=0）。
- `scripts/`：`leaf_eval.py`（Lean 语义求值器 + 560 校验）、`eval_oponly.py`（子盒数可行性）、
  `eval_mix.py`（角点配对需求判定）、`leaf_mirror.py`（上车道镜像）、`compile_one.sh`（槽协议。
  PPID 自检、memlim 12GB、nice 19、olean 入池）。
- `logs/`：LeafKit.PASS.log（验收原文）+ 全部迭代/探针日志。
- `out/lean_eval.json`：8 子盒全 slot 精确区间端点 + 560 项校验。
- `SHA256SUMS`。

## 7. 止损说明（§7 纪律）

本轮在「生成器全链发射」前止损：单件（gen_leaf.py + 8×110 节点）超出本轮剩余预算；
所有结构性未知已用探针消掉（§2/§3 全部机器证据在 logs/），续作无需再侦察。
未编造任何"完成"：叶定理未交出，本节如实列缺口。
