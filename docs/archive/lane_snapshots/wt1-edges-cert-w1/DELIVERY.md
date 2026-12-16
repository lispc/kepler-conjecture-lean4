# DELIVERY — wt1-edges-cert-w1

## 判词：`PARTIAL_DELIVERED`（括线 kit 落件 RC=0；51 分件/顶层边定理为已验证设计未发射）

派单时基：主仓 HEAD（lane 全程零 tracked 改动；patch.diff 双侧 `a/lean` `b/lean`）。

本车道交付 wt1 关闸缺口 G6（3 条 1D 边证书）的：

1. **已落件、编译通过（RC=0）**：`lean/Kepler/Text/Wt1Edges.lean`（纯新增，595 行）——
   wt1 边证书所需的 matan 括线套件与常数括线，**17 个定理，`#print axioms` 全部
   恰 `[propext, Classical.choice, Quot.sound]`、零 `sorryAx`**（原文见 §1）。
2. **数值面全量闭环**：E00/E01/E11 三边的 51 件切分、逐件字面量表与正余量、
   括线 soundness 扫描、数据车数字交叉核对（§3，全绿；`out/selfcheck.json`）。
3. **接线蓝图**：`ASSEMBLY_SPEC.md`（aux 模板、分件发射规格、装配次序、缺口清单）。
4. **未完成（UNRESOLVED，如实申报）**：三条顶层边定理 `wt1e_E00/E01/E11` 本体
   （= 51 个分件 + 3 个 aux 的 Lean 发射与编译）。**本车道未减任何 sorry**，
   未声称 `bank_QZECFICwt1` 或三边已证；后续车道按 §4 蓝图 + 本包数值表发射即可。

## 1. Lean 侧验收（原文）

```
$ bash scripts/compile_one.sh Kepler/Text/Wt1Edges.lean
RC=0 log=/tmp/wt1-edges-cert-w1/logs/compile.log     # errors = 0

$ grep 'depends on axioms' logs/compile.log   # 17 条，全部：
'Kepler.Text.wt1e_sqrt2_br' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_pi_br' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_atan_le_p13' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_atan_ge_p15' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_p15_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_not_halfpi' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_atan_add_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_matan_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_matan_ub_big' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_matan_lb_big' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_matan_ub_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_matan_ub_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_matan_lb_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_matan_br_small_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_w_br' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_alpha_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wt1e_alpha_br' depends on axioms: [propext, Classical.choice, Quot.sound]
$ grep -c sorryAx logs/compile.log → 0
```

内容（对 G6 的贡献）：
* `wt1e_atan_le_p13` / `wt1e_atan_ge_p15` / `wt1e_p15_mono`：13/15 阶交错 arctan
  部分和（对一切 `s ≥ 0` 成立，无小参数限制）；
* `wt1e_matan_ub_big` / `wt1e_matan_lb_big`：大正参数双端 matan 括线
  （`arctan s = π/2 − arctan(1/s)` + P15/P13，覆盖 E00/E01/E11 的 D4 槽 t ≈ 4.1–8.3）；
* `wt1e_matan_ub_neg`：负参数 matan 上界（至 −0.36，覆盖 E11 D4 槽），artanh 尾；
* `wt1e_matan_ub_small/lb_small/br_small_neg`：`nb12w` 立方括线重导出；
* `wt1e_alpha_br`：`arctan(√2) ∈ [0.95531638, 0.95531671]`（tangent-addition：
  `arctan(√2) = π/4 + arctan(3−2√2)`，`wt1e_w_br`/`wt1e_alpha_split`/
  `wt1e_not_halfpi`/`wt1e_atan_add_inv`）；
* NOTE（kit §5bis）：锐化 K1/K2（`K1 ≤ 0.644330583`、`K2 ≥ 0.06471189038`，
  数值配方已验证）的收尾 nlinarith 有 2 处残余 tactic 问题——未完成即删，
  **文件零 sorry**。回退方案（nb20_k1/nb20_k2 + 近扭点件 2× 细化）已在 NOTE 与
  ASSEMBLY_SPEC §5-6 量化。

## 2. 证明方法（对齐原版与 §7.2）

* 原命题：`hE00/hE01/hE11`（Wt1TowerTower.lean:146-149，逐字核对）；
* 证书单位：每边按 y4 有理分件，逐件证 `w1aF ≥ L > 0`（L 为精确有理）；
* 终止参数：E00 37 件 / E01 7 件 / E11 7 件的有限覆盖（非扫描断言；
  E00 左支单调递减、右支单调递增，全局最小在扭点 y4 = 63/25，
  真值 4.5143e-5——前案 cell3-wt1-edges-w1 的单调性结论被 mpmath 独立复核）；
* 括线常量全部精确有理（Lean 侧整数比字面量；Python 侧 Fraction，
  方向逐个外推）。

## 3. 数值自检（任务 C，全绿；`out/selfcheck.json`）

| 检查 | 结果 |
|---|---|
| 数据车 E00 min_lo 4.0817e-6 ≤ 该件真值 5.189e-5 | ✅ |
| 数据车 E01 min_lo 7.871e-3 ≤ 真值 7.969e-3；E11 1.5557e-2 ≤ 1.5625e-2 | ✅ |
| 数据车 widest_hi ≥ 真值-max（三边） | ✅ |
| E00 全局最小在扭点（600 点扫描 min ≥ 扭点值） | ✅ |
| 前案 kink 界 4.5143316093e-5 ≤ 真值 4.5143350956e-5 | ✅ |
| 括线 soundness 扫描（BIG/NEG/LB15/U3pos/L3neg/U3neg 共 ~600 点） | 0 失败 |
| 分件余量：E00 37 件全正（最薄 +1.10e-5）、E01 7 件（+5.21e-3）、E11 7 件（+1.45e-2） | ✅ |
| kit 常数真值包含（alpha/sol0/tau0/K1/K2） | ✅ |

ERRATA 修证（沿袭前案勘误纪律）：复用括线时发现并修正两类方向性错误——
(a) `LBbig` 初版把 `p13(1/slo)` 误写为 `p13(1/shi)`（1/s 端用错）；数值扫描抓出；
(b) `UBbig` 初版把 arctan **下界**多项式误用为上界多项式（p13/p15 类型错）；
扫描抓出。两处均已在 `model.py`/`check_all.py` 修正并全量重扫。
（另：`wt1e_alpha_split` 初版 hle/absurd 残枝、ub_neg `rw [hv]` 方向、
E11 比值区间端点交换（负分子）等 5 处生成侧错误均由分件 soundness 断言抓出后修正。）

## 4. 未完成部分（后续车道按此发射）

* `scripts/gen_lean.py`：EA 助手（9 个）、explicit-kernel（3 个）模板已成；
  E00 aux 模板已成；分件发射器半成（E00 样板在 `e00_piece`）。
* 发射配方（ASSEMBLY_SPEC §4）：每件 = 角落 have 组 + aux 应用；顶层 = by_cases 派发；
  验收 = `#print axioms` 恰标准三。
* 若锐化 K1/K2 收尾仍卡：按 kit §5bis NOTE 回退（nb20 字面量 + 近扭点件
  宽 ≤ 0.0005），E00 件数 ~70，余量数值配方同 `model.py`。

## 5. 边界

* 主仓 tracked 零改动（patch.diff 待编排者 apply）；未接 Assembly；未动
  certtm/Mono*/D 证书层/585 信任基座；未跑农场/全树构建；未派 subagent；未设超时。
* 判词限定：本包不含 P1、不含顶层 bank、不含 `−1`；「三边已证」未声称。
* E10 仍走 `nb21_w1aF_symm` 镜像（无独立证书，与前案一致）。

## 6. 复跑

```bash
PYTHONHASHSEED=0 python3 scripts/check_all.py     # 数值自检（含上表全部断言）
bash scripts/compile_one.sh Kepler/Text/Wt1Edges.lean   # Lean RC=0 + axioms 原文
```
