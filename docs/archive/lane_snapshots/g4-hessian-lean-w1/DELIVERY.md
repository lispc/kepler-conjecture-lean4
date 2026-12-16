# DELIVERY.md — g4-hessian-lean-w1（最终）

日期：2026-11-18 · 起点 HEAD `4f9e12cd` · 车道工作区 `/tmp/g4-hessian-lean-w1/`
· patch：`patch.diff`（2 个新文件，`git apply --check` PASS，双侧 a/ b/lean 合规）

## Verdict: **UNRESOLVED（整盒基坐标量化未闭合；W1/W5 与固定基点路线已落地）**

按工单判停规则执行：整盒量化三轮结构尝试（单调性 / 盒级凹性 / 张量直铺）
全部否证或不可行，立即止损交付，不再无交接超时。不宣称盒级成功。

## 1. 已落库级产物（patch.diff，全部 RC=0、0 error、`#print axioms` = 恰标准三）

| 文件 | 内容 | 实测 |
|---|---|---|
| `lean/Kepler/Text/Gamma4ConcaveBridge.lean` | W5 桥 `concaveOn_of_hasDerivAt2_nonpos`（点态 HasDerivAt 版 C²→ConcaveOn，退化区间含） | 2.2 s / 2.2 GB |
| `lean/Kepler/Text/Gamma4DerivSecond.lean` | W1 全部 6 条对角二阶偏导 `dihXf_hasDerivAt2_x{i}_x{i}`（atan-free 原始商形闭式，零大 def） | 4.9 s / ~5 GB |

辅助引理 `g4s_quad_deriv`（仿射/二次通用求导）同文件，标准三。
证明模式固化：quad helper + 商公式 + `change`-defeq + 单 `ring` 收口。

## 2. 重大勘误：g4-hessian-scout-w1 的 factor-2 错误（ERRATA）

Scout `assemble_slices.py` 的 lmfun 权重两处减半：
- `ell` 分母 `Rational(52,100)` → 应为 `Rational(26,100)`（真 `lmfun(y/2) = (2.52−y)/0.52`）；
- `lam` `-100/104` → 应为 `-100/52 = −25/13`。
本车道以 50 位有限差分逐项裁决（volY''、dihY 恒等链、(ℓ·dihY) 链，真权重下
闭式=FD 误差 0；Scout 版整体偏差 ~10%）。⇒ **Scout 全部 N/D 定量数据与
基于它的符号结论一律作废重验**；本车道全部数值结论用修正装配重跑。

## 3. 整盒基坐标量化：三轮结构尝试的判词

目标：∀ base ∈ [2,2hmin]⁵，∀ t ∈ 片：`Q(t,base) = N·D ≤ 0`（修正装配）。

- **数值底座（修正装配，精确有理）**：3^5 基点 × 9 t 点 × 2 片 = 4374 点
  全部 Q < 0（左 max −2.9e102，右 max −9.3e91），零正警报。命题数值上稳健。
- **轮 1 单调性归约：否证**。N(t,·) 在 y2 方向无序（逐点精确比较正负交替），
  不能归约到 all-2 角点。
- **轮 2 盒级逐坐标凹/凸 + 角点归约：否证**。电池3（修正版，精确）显示
  all-mid 基处 Q 对 y2/y3/y5/y6 凹、y4 凸（5/5）——但精确插值提取的
  Q(t,y2)（61 点装配 + 有理插值，精确）给出 deg_y2(Q)=60 且
  ∂²Q/∂y2² 在 4×4 符号网格上 12 负 **4 正**：盒级凹性不成立，
  角点归约（ztgG 式）无效。
- **轮 3 张量/递归直铺：不可行**。deg_y2 = 60 ⇒ 6 维张量 (159)(61⁵) 爆炸
  （工单明禁）；递归角点归约的逐层修正多项式次数不降（deg 58、8909 项实测），
  且 6 变元符号装配（together()）单坐标 >13 min 不可行。

**精确缺口**：一族 6 变元多项式不等式 `Q ≤ 0`（t 次 158、每基坐标次 ~60）
的盒级证书。可行情形仅剩：盒剖分沿 ∂²Q=0 超曲面（CAD-lite，超出工单范围）、
或消费者改吃分段凹性假设、或发现紧凑全局符号分解（未找到）。

## 4. 固定基点（all-2）W6 路线已验证可行（数据齐，待施工）

- 修正装配下 all-2 基点 **N = M·P₇**（左片 t⁵(t−4)¹⁸(t+4)¹⁸(t²−12)¹⁵·P₇，
  右片同结构 16 次幂），**两片 P₇ 在 4 个 A-角点全部 ≤ 0**（余量 e19，
  out/cert_all2.json）；D 完全显式符号因子化。
- Lean 成本实测：deg-78/80 一维大系数恒等式 `ring` **7.4 s 双恒等式通过**
  （lean/RingTest.lean，logs/ring_test.log）。⇒ 固定基点证书廉价。
- 施工要点：W1 用原始商形（已落地）避免 6 变元大 def（2013 项 def 的
  elaboration 实测 ~30k heartbeats/项，单 def >8M 超时——这是本轮最大
  工程陷阱，raw 形态完全绕开）；s=√Δ 折叠经 `Real.sqrt_mul`/`Real.sq_sqrt`
  + `change`/`ring` 管线。

## 5. 下一轮最小建议

1. 机械施工固定基点 W6（本 patch 的 W1 + 已有 cert_all2.json）：
   W2 槽位引理（设计已固化于 lean/G4HessW2.draft）+ W3 权重 + W4 正性
   （u126/u135 = Heron 积，盒算术可证）+ 总装 + 8 张 deg-7 证书。
2. 整盒：若继续，走盒剖分（CAD-lite）或消费端改分段假设；不要重试
   单调性/凹性/张量三条已否证路线。
3. 全库影响：凡消费 Scout out/*.pickle 的车道先应用本 lane 的
   factor-2 修正（src/assemble_slices.py 三行）。

## 合规
主仓 tracked 零改动（`git status` 中 docs 修改非本车道）；零 axiom/sorry/
admit/native_decide 新增；编译全程单 lean + /tmp/lean_global_lock.d 原子锁
+ guard_wait。未 commit、未改 priority-queue、未派子 agent。
