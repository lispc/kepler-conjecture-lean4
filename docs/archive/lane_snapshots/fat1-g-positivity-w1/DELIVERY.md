# DELIVERY — fat1-g-positivity-w1（2026-11-19，草案，编译结果后补）

## 交付物（待编译验证后定稿）
- `patch.diff`：相对 HEAD `4f9e12cd`，两个新文件：
  1. `lean/Kepler/Text/NliQitnpea12ArctanSeries.lean` — 与 fat1-g3-exact-w1 快照逐字节相同
     （该 lane patch 尚未落库；若编排者先落 w1，本 patch 中此文件删除即可，内容一致）。
  2. `lean/Kepler/Text/NliQitnpea12GPos.lean` — 本车道新生成文件（生成器：快照 scripts/gen2.py + gen3.py）。
- `src/`：gen_*.txt 生成部件 + 完整 lean 源。
- `scripts/`：数值导航（explore*.py/enc*.py）+ 生成器（gen2.py/gen3.py/assemble.py）+ 编译协议（compile_lean.sh）。
- `logs/`：编译日志。

## 定理（主交付）
`Kepler.Text.Fat1GPos.fat1_main`：对小区
`y1∈[161/64, 10305/4096], y2∈[2, 4097/2048], y3∈[315/128, 5041/2048], y4∈[339/128, 5425/2048], y5,y6∈[2, 4097/2048]`
（bank_QITNPEA1_1_2 临界角 (2.52,2,2hminus,2hplus,2,2) 旁、bB− 侧），
`0.0057 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2`。

## 方法（真实消费链）
1. γ4 = √Δ/12 − 4mm1 + 4mm2·Σlmfun + Σ_g cs_g·arctan(t_g)（18 处 dihY 经 atn2 分支 + Cayley-Menger 对称性归为 6 组，`fat1_gamma4_eq`）。
2. γ4 ≥ G：cs_g<0，arctan(t_g) ≤ arctan(t̂_g) ≤ u_g（负组 S7/S11 交错界 m=1/2 逐组；正组 T5；
   t ≤ t̂ 由 slo ≤ √Δ ≤ shi 的有理括号），√Δ ≥ slo(Δ)。
3. G ≥ Ĝ：常数夹逼（mm1/mm2/π 从 g4v_pi_bounds + g4v_arccos_third_bounds 推出，1e-6/1e-7 级）。
4. 0.0114 < Ĝ：`checkPos fat1MainE fat1Box = true`（kernel decide）+ `checkPos_sound`。
   全部 certificate 为封闭 dyadic 区间求值（div 节点 2^-40 外舍入）。

## 接口结论（研究目标回答）
- IExpr/checkPos **可以**表达该 G 正性：关键技巧是 Δ 的**中心展开形式**（线性部分无区间依赖），
  朴素多项式求值的依赖 slack（±32）是第一道墙。
- 小区上直接证书可行：t̂ 逐组 bracket 证书 + 主式单证书，无需 B&B 树叶。
- 仍不能表达的：transcendental 常数（mm1/mm2/π）只能以有理夹逼进入（已有界引理兜底，不构成阻塞）。

## ESTIMATE 声明
包络数值（Fraction 精确，与 kernel decide 同算术）：
Ĝ − 0.0114 ∈ [0.0269, 0.0458]（小区上）；真值网格 G/2 − 0.0057 ≈ 0.0285（n=3 网格，ESTIMATE）。
y1-格子扫描 min G 等历史数字均为导航。
