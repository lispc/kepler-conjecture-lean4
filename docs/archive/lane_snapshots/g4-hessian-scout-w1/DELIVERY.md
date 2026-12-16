# DELIVERY.md — g4-hessian-scout-w1

日期：2026-11-18 · 起点 HEAD `4f9e12cd` · 纯侦察车道（零 Lean 编译、零主仓改动）

## Verdict: **GO（有条件）**

「分段仿射加权二面角函数的二阶导可完全 atan-free，并可用紧凑半代数证书证凹性」
——**公式层面已证且已机器复核；证书层面已在两条代表切片上端到端走通
（一条正证书、一条负证书）**。值得进 Lean 施工。条件与边界见下。

## 1. 最关键发现（按重要性）

1. **atan-free 二阶 Hessian 成立**（FORMULAS.md §1）：dihXf 的全部 36 个二阶
   偏导 = `A·Pᵢⱼ(x)/(4 x₁^a (u₁₂₆u₁₃₅)^b Δ²)`，P 多项式次数 ≤ 12。根源是
   `g4d_ups_delta`（arctan 分母有理化）+ 商公式归纳。**0 个 arctan。**
2. **切片二阶导是纯多项式符号问题**（FORMULAS.md §2-3）：
   `main''(t) = s·N(t)/D(t)`，s = √Δ（全部 22 个 dihY 项共用同一个 s——
   Δ 的置换不变性是机器已有资产），故 `sign(main'') = sign(N·D)`，
   N 对 (A1c, A2c) = (2mm1/π, 8mm2/π) 双线性。角点有理界已由
   Gamma4EnvNum 机器检验 ⟹ **4 个角点实例化 + 精确 Bernstein 即充分**。
3. **压力测试双通**（FORMULAS.md §3）：
   - B0 易切片（bank 0_0_0_0，y1 轴，基 (.,2,2,2,2,2)）：两片
     **VERIFIED 凹**（deg Q = 158/150 的精确有理 Bernstein 系数全负，
     余量 ~1e91–1e102）；
   - ZTG 0_1_0_0 失败切片（y2 轴，基 (2.6508,·,2,√8,2,2)）：
     **VERIFIED 正见证**（main'' > 0 在有理点精确成立）——公式精确识别了
     ztgmain-w1 CONCAVITY.tsv 记录的凹性破坏（+0.1963 行），没有硬凑。
4. **数值交叉验证闭合**（EST）：10 个切片的闭式/有限差分 worst-2nd-diff 与
   CONCAVITY.tsv 全部半定量一致（含 0_1_0_0 的 +0.2031 vs +0.1963、
   1_1_0_0 的 −0.0269 vs −0.0268）。
5. **36 个二阶偏导三段互验闭合**（EST@40 位）：商公式闭式 vs raw-diff-of-Lean
   闭式 3.1e-40；vs dihXf 中心差分 4.4e-10（h² 截断吻合）；对称性 1.0e-40。

## 2. 证据文件（本快照）

| 文件 | 内容 |
|---|---|
| `FORMULAS.md` | 全部推导：统一公式、定义域/正性前提、y-空间形式、atan-free 条件与 5 条反例边界、半代数义务清单 |
| `SIGN_OBLIGATIONS.tsv` | 两代表切片的义务、化简程度、数值/代数状态 |
| `LEAN_WBS.md` | W1-W7 最小引理签名；已有资产 vs 新增数学；排序与判停 |
| `out/second_partial_table.txt` | 36 对二阶偏导的分母指数表（机器因式分解） |
| `out/slices_result.json` | 压力测试结构化结果 |
| `out/ztg0100_*.pickle`、`out/second_partials.pickle` | N/D/Q 多项式与 36 闭式（sympy 对象） |
| `src/` | 全部脚本（g4hess/qsymm/rsring/derive_second/verify_t2/exact_check/assemble_slices/numcheck） |
| `logs/` | 运行日志（verify_t2 PASS、exact_check ALL VERIFIED、numcheck、assemble） |

可复现：`cd /tmp/g4-hessian-scout-w1 && for f in derive_second verify_t2 exact_check assemble_slices numcheck; do python3 src/$f.py; done`

## 3. 止损点与判停（已遵工单执行）

- 3 轮结构性尝试内修复了 2 个实现 bug（`Aᵢ/Aⱼ` 索引误植；`sqrt(8)` 自动简化
  污染符号环），均靠对称性/结构断言模式识别定位，未超预算。
- 未做（按工单明示或止损）：通用 CAD、6 维盒级 Bernstein 网格（(deg+1)⁶ 不可行，
  已判明必须走切片路线）、跨偏导 30 条的完整展开式文档化（机器 pickle 在，
  人读公式走商公式统一式即可）、γ3/taum 的单独切片压力测试（同一模板，
  形式未变——见 §5 接缝）。

## 4. 与相邻车道的接口

- **NliBanks9（已有）**：消费方就绪——`boxInf_le_of_piecewise_concave` 的
  `hconc` 由本产物（W5 桥 + W6 证书）供给。
- **B0 联合包络车道**：本车间的闭式 `main'' = s·N/D` 比 generic 区间/TM 包络
  紧得多（Gate-0 否的是通用包络，不排除本车间的精确符号证书——两者不冲突）；
  建议包络车道直接消费 `out/*.pickle` 的 N/D 多项式做 1-D 片证书。
- **Bernstein 后端**：义务形如「deg ≤ 362、系数精确有理、1-D、4 角点」；
  角点常数与机器界（Gamma4EnvNum）一一对应；失败处理 = 二分片长。
- **g4port-w1（若立项）**：HOL formal_ineqs 的二阶 Taylor + 局部单调路线可替换为
  本车间的精确二阶闭式 + 有理 Bernstein——估计把 76 CPU·h/556 叶的 ZTGIJCF4
  类成本压到内核可 replay 的显式有理不等式（量级待 pilot）。
- **0_1_0_0 失败切片**：凹性破坏是**真实数学事实**（本车道独立复现 + 精确见证）。
  收线该债需要 SF 通道处理 betaBumpLb 乘子（statement-fix-proposals.md §110
  已立案）——本车间的 W7 给出形式化确认引理的最小形状。

## 5. UNRESOLVED / 风险

1. **W5（C²→ConcaveOn 桥）的 Mathlib 匹配引理未核到**（考古题，非数学题；
   预计 `convexOn_of_deriv_*` 族可组装）。
2. **跨偏导 30 条的 Lean 编译成本**未实测（公式已推导+验证；编译是产能问题
   不是数学问题）。joint 债的 6×6 NSD Hessian 需要全 36 条 + SOS 后端——
   纯切片凹性路线（`main`）只需对角 6 条 + volY''（已有）。
3. **6 维全量化**（∀ base ∈ B₋ₖ 的片内凹性）：本车道方案是「基坐标角点实例化 +
   逐坐标凹性归纳」（NliBanks9 同款），但基坐标下的 N 多项式界性证明
   （逐坐标凹/凸分界）尚未推导——**这是从切片证书到盒定理的最后一公里**，
   建议下一车道先做 1 条轴的端到端（W1-W6 全链）再量产。
4. taum/γ3：本车道覆盖了统一形式（同一 s、同一权重结构），未单独跑数值
   压力测试；形式与 γ4 无区别，风险低但未验证。

## 6. 合规

零 Lean 编译（仅只读引用树内已证定理的语句）、零主仓改动、零子 agent、
零重型计算（全部 sympy/mpmath 单进程轻量任务）。未触碰 585 信任基座、
未新增任何 axiom/sorry 面。
