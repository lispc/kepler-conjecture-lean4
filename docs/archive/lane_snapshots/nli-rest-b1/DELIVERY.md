# DELIVERY — lane `nli-rest-b1`（ZTGIJCF4×10 + QITNPEA1×4）

日期 2026-11-05；开工 HEAD `0c8e766e`（主仓 tracked 零改动）。
工作目录 `/tmp/nlib1/`；产物在本快照目录。

## 0. 一句话结论

**14/14 GAP，sorries 净变化 0，Assembly 无 patch。**
根因不是"某几条特别难"，而是整批共享同一个断层：14 条的 `rad2 > 2` 支在盒的
H-单调下角全部为假（`H = rhoX − 8·deltaX < 0`，见 Evidence 表），必须走
`gamma4fgcy` 支；而 `gamma4fgcy` 的下界是含 `sqrt/atan/π` 的超越不等式，
角点余量 7.8e-4–3.7e-2。纯 Lean 手证所需的两个前置资产（逐片凹性、角点区间
估值）都不在库内；仓库自身对这些条目的既定路线是 **MISSING 证书发射**
（AGENTS §4 明令证书农场挂起，本车道工单亦只允许单文件 lean）。

## 1. 逐条状态（Assembly 行号）

| # | 目标（Assembly） | 行 | 档 | 状态 |
|---|---|---:|---|---|
| 1 | `nliRestZTGIJCF4_1_1_0_0` | 1706 | A | GAP |
| 2 | `nliRestZTGIJCF4_0_1_1_0` | 1745 | A | GAP |
| 3 | `nliRestZTGIJCF4_0_1_0_1` | 1751 | A | GAP |
| 4 | `nliRestZTGIJCF4_0_1_0_0` | 1757 | A | GAP |
| 5 | `nliRestZTGIJCF4_0_0_1_1` | 1763 | A | GAP |
| 6 | `nliRestZTGIJCF4_1_0_0_1` | 1726 | B | GAP |
| 7 | `nliRestZTGIJCF4_1_0_0_0` | 1732 | B | GAP |
| 8 | `nliRestZTGIJCF4_0_0_1_0` | 1769 | B | GAP |
| 9 | `nliRestZTGIJCF4_0_0_0_1` | 1775 | B | GAP |
| 10 | `nliRestZTGIJCF4_0_0_0_0` | 1781 | B | GAP |
| 11 | `nliRestQITNPEA1_2_0` | 1570 | A | GAP |
| 12 | `nliRestQITNPEA1_1_2` | 1576 | A | GAP |
| 13 | `nliRestQITNPEA1_1_1` | 1582 | A | GAP |
| 14 | `nliRestQITNPEA1_1_0` | 1588 | B | GAP |

矩阵每格的 `:= sorry` 原样保留，陈述一字未动；无 import 改动。

## 2. 为什么 TMPL 路线在这 14 条上不成立（机器证据）

### 2.1 `rad2` 支不可能收口任一条

`rad2 > 2 ⟺ H := rhoX − 8·deltaX > 0`。NliBanks3/5 的 kit 证明 `H` 沿每条轴
单调不减（`x1 ≥ 6.0650528`，其余 `x ≥ 4`，`x ≤ 8`），所以盒上 `H` 的下确界
在有理下角点 `(6.0650528, 4, 4 或 6.0650528, …)`。对 14 条逐条实算：

`H_lower ∈ [−187.769, −11.774]`（全为负；见 `logs/evidence.tsv` 列
`H_lower`）。即每个盒的（单调归约后的）下角点都满足 `rad2 < 2`，
`rad2` 支不能像 NliBanks3/4/5 那样整盒收口。

### 2.2 gamma4 支的余量与超越性

kink 细化后角点最小余量（F = gamma4/w + mβ − (a5+b5·dihY)，或 gamma4/w − 0.0057）：

`0.0007799126`（`ZTGIJCF4_0_0_0_0`）… `0.0369813361`（三条 ZTGIJCF4 A 条）。
角点处含 `Real.sqrt (deltaX …)`、`atn2`（arctan 两支）与 `π`，
`norm_num` 不能判决（SCOUT §6.2 亦如此判定）。

### 2.3 角点归约需要"逐片凹性"，库内没有

数值检查（hint-only）表明 14 条的 F 在每条轴的每个 kink 片
（`[lo,2.52]` / `[2.52,hi]`）上二阶导 ≤ 0，最弱处
`−0.00381`（`ZTGIJCF4_0_1_0_0`，y2）。若该凹性成立，则逐轴迭代即可把盒上
最小值归约到 `{lo,2.52,hi}` 的乘积——这正是工单要的 TMPL。
但库内没有 `gamma4fgcy` 的二阶导/凹性资产：`Gamma4Deriv8` 只有一阶导闭式，
`Gamma4Feed` 的坐标单调性只覆盖窄盒 `[2,2.001]⁶`（RIBCYXU），不覆盖
`[2hmin,2hplus]×[2,√8]⁵`。要补的是一个新的分析 kit（二阶导 + 符号界），
不是 60–150 行/条的实例工作量。

### 2.4 仓库自身的既定结论与路线

- `docs/archive/lane-archives/nli-bank-triage/TMPL-LEVERAGE.md` §B2（HEAD
  `0abccb51`，2026-10-28）：∀-模板"不是杠杆"，并直接点名
  "ZTGIJCF4 其余 10 + QITNPEA1 (2,0)/(1,2)/(1,1)/(1,0) 不可（无 gamma4 资产）"
  ——与本批 14 条完全重合。
- `docs/priority-queue.md:107`（2026-10-28）：这 22 条（QITNPEA1×6 +
  ZTGIJCF4×16）是 **MISSING 证书**，"生成器式 case 发射，另立发射波"；
  "ZTGIJCF4 tmpl 簇 16 条最重（四重叠加）"。
- `docs/archive/scouts/EMISSION-RUNBOOK.md`：通路 A 直配
  (`ineqs_tmpl_ast.json` → `emit_rpn` → `bb_arb` 阶梯 → `exact_recheck` →
  gen-11 两段发射)，量级 QITNPEA1 ≈1h/案、ZTGIJCF4 校准 0.5–2h 后
  数小时–1 天/案；且必须用 9-20 之后修复的 bb_arb 重编二进制。

工单的 TMPL 估计（1,200–1,800 行、低/中风险）与上述机器证据/仓库账本冲突；
按 AGENTS §7"以机器证据为准"，本车道止损为 GAP，不在无凹性资产的情况下
写"64 角点 ⇒ 全盒"的伪证。

### 2.5 并行车道 `nli-rest-b2` 的旁证（只读，未触碰）

主仓工作树有 B2 车道的未跟踪文件 `lean/Kepler/Text/Gamma4Wide*.lean`
（本车道零改动、未 import、未 git add）。只读检查显示：

- `Gamma4Wide.lean` 是 `G4ENV-WIDE` 宽盒包络（`[4,7.02674064]⁶`）：
  `Δ ∈ [96,1928]`、`A = √(4x₁Δ) ∈ [39.19,232.9]`、`Δ₄..Δ₆ ∈ [−54.02,119.4]`；
  其头注明确记录 **WBL-1 finding：宽盒包络不能恢复导数符号**。
- `Gamma4WideKink.lean` 已把折点归约形式化：`g4w_fold_min`（左导 ≤0、右导 ≥0
  ⇒ min 在折点）与 `gamma4fgcy` 的 y₁ 槽实例 `g4w_gamma4_fold_min_y1`
  ——但导数符号前提原样作为 hypothesis 留下。

这与本车道结论一致：折点/凹性归约的**框架**可以做，**符号与角点数值**才是
14 条的真正缺口；B2 已在做纯 Lean 侧唯一可能的前置包络，但尚未（也不声称）
从中得到导数符号。建议编排者把本批与 B2 合并排程，而不是再开模板车道。

## 3. 本车道实际交付

### 3.1 `NliBanks9.lean`（265 行，已 `-o` 产 olean，标准三 axioms）

不含任何 bank 证明；把工单模板中**可形式化且健全**的部分固化：

1. `lmfun` 折点显式化：
   - `lmfun_div_two_of_le`：`y ≤ 2h0 → lmfun (y/2) = (2h0−y)/(2(h0−1))`；
   - `lmfun_div_two_of_gt`：`2h0 < y → lmfun (y/2) = 0`；
   - `lmfun_div_two_kink_left` / `_right`：字面 `(2.52 − y)/0.52` 与 `0`
     （含 `y = 2.52` 边界）。
2. 一维凹性归约：
   - `concaveOn_min_endpoints`：`ConcaveOn` 于 `[lo,hi]` ⇒ `min (f lo) (f hi) ≤ f t`；
   - `min_of_piecewise_concave`：两片凹、折点 `k` ⇒ `min (f lo) (min (f k) (f hi)) ≤ f t`。
3. n 维有限候选（kink 细化角点）归约：
   - `boxInf`：候选集乘积上的下确界；
   - `boxInf_le_of_slice_min`：逐轴"存在候选不增"⇒ `boxInf ≤ f x`（Finset 归纳）；
   - `boxInf_le_of_piecewise_concave`：候选集 `{lo,2.52,hi}` 的现成形态。

`#print axioms`（实测，`logs/NliBanks9.compile.log`）：5 条均为
`[propext, Classical.choice, Quot.sound]`。

**用途**：下一车道若先证出 `gamma4fgcy` 的逐片凹性（或直接给逐轴候选不增），
本 kit 可直接把 14 条降为"对 `{lo,2.52,hi}⁶` 的角点值不等式"，无需重写归约。

### 3.2 证据包（`logs/`）

- `evidence.tsv` / `evidence.json`：14 条逐条的 literal-64 min、kink 细化 min
  与 argmin、内点搜索 min、`H_lower/H_upper`、kink 轴清单、逐轴最大二阶导。
- `scripts/eval.py`：`deltaX/rhoX/atn2/dihY/solY/gamma4fgcy/lmfun` 的
  mpmath（40 位）镜像；锚点自检：`gamma4fgcy 2⁶ ≈ −2.3e−41`、
  `gamma4fgcy (√8,2⁵) ≈ +5.7e−41`（与 Gamma4Sharp 精确零点一致）、
  `H(6.0650528,6.0650528,6.0650528,4,6.0650528,6.0650528) = 226.056…`
  （与 NliBanks4 的 `hcorner : 226 ≤ …` 一致）。
- `scripts/evidence.py`：生成上述表。
- `NliBanks9.compile.log`：`lean -R … -o …` 编译与 axioms 输出。

## 4. 复现

```sh
# 数值证据（mpmath 40 dps，约 3–5 min）
cd logs/scripts && python3 evidence.py
# kit 编译（需主仓 olean 前缀；不写主仓）
cd <repo>/lean && nice -n 19 lake env lean -R /tmp/nlib1/work \
  -o /tmp/nlib1/work/out/Kepler/NliBanks9.olean /tmp/nlib1/work/Kepler/NliBanks9.lean
```

## 5. 下一批建议（按可解锁面排序）

1. **先开证书发射波（不是模板波）**：按 `EMISSION-RUNBOOK` 通路 A 先发
   QITNPEA1×6（含本批 4 条；~1h/案），校准后再铺 ZTGIJCF4×16（含本批 10 条）。
   这是仓库账本里对这 22 条的唯一既定路线，且能同时解锁 Assembly 的其余
   同族条目。
2. 若必须先做纯 Lean：新开 `g4env-wide` 车道，只做两件资产
   (a) `gamma4fgcy` 六轴二阶导闭式；
   (b) 本批 14 盒上的逐片 `ConcaveOn`（可用 `concaveOn_of_hasDerivWithinAt2_nonpos`
   + 有理区间界）。完成后本 `NliBanks9` kit 即可承接角点表。
3. 不建议再开"ZTGIJCF4/QITNPEA1 模板批"：`TMPL-LEVERAGE` §B2 已判无杠杆，
   本次数值/账本复核同结论；并行 B2 车道的 `G4ENV-WIDE` 亦记录"包络不能恢复
   导数符号"。与本批合并排程时，优先把 B2 的折点框架 + 本 kit 作为承载，
   缺口只剩导数符号/角点数值两类证书。
