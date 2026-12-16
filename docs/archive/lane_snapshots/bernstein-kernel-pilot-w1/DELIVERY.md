# DELIVERY — bernstein-kernel-pilot-w1

- 日期 2026-11-18；起点 HEAD `4f9e12cd`；主仓 tracked **零改动**；不 commit；不派子 agent。
- 产物：`work/BernsteinKernel.lean`（641 行通用数学）、`work/Leaf36.lean`（133 行）、
  `work/Leaf64.lean`（397 行）、数据/生成器（`witness*.json`、`dump_witness.py`、
  `emit_lean.py`）、`work/CheckAxioms.lean`、`patch.diff`（新文件入库形态）。

## Verdict：**灰区偏 GO**（GO 条件：接受根张量叶 6–14 min/债 的内核重放成本）

C 车道 GO 的前置（“Lean 实测 by decide 成本”）**已补数字**：
- **q=36/25 剪枝叶（81 系数 × 36 单项式）：19.2 s 墙钟 / 6.3 GB 峰值 RSS，RC=0、0 error**——
  多项式义务的 Bernstein 数据路线在内核 `decide` 下**端到端打通**（基非负、单位分解、
  系数界⇒多项式界全部落地为定理）。
- **q=64/25 根叶（1215 系数 × 111 单项式）：819.6 s（13.7 min）墙钟 / 413.7 user + 354.8 sys
  / 28.0 GB 峰值 RSS，RC=0、0 error**（olean 重编 746.1 s，同量级；两编均 0 error）。
- **三检全过**：两叶 + 通用层 + `#print axioms`（12 项）全部 RC=0 / 0 error /
  axioms = 标准三（零 sorryAx，零 native_decide）。
- 成本模型：**线性**，~6.1–6.6 ms 每 (β, mono) 对（81×36=2916 对→19.2 s；
  1215×111=134865 对→819.6 s）。**张量尺寸由多元次数决定（∏(dᵢ+1)），与盒无关**——
  细分不减小张量，只有单调剪枝/glue 能降维。
- 4 个 ZTG 债总重放估计：19 s + 3×13.7 min ≈ **42 min**（q=36 一债 + q=64 三债）。

对照 C 车道及格线（≤30 s/叶 ⇒ 分钟级全量重放）：81-系数形态**达标**；
1215-系数的 q=64 根叶**超标 27×**。是否值得：数据路线整体仍成立——
bespoke 基线（32 角点+32 line 证书，已落库）的证明工程量 vs 本路线
19 s–14 min/债 的机器时间，**交换比明确有利**；且 28 GB 峰值 RSS 逼近本机 36 GB
物理上限是真实风险（sys 时间 355 s 显示内存压力）。

## 设计裁定（A vs B''）

| 设计 | 结果 | 证据 |
|---|---|---|
| A：`p = Σ c_β•B_β` 内核恒等式（C 车道原案） | **BLOCKED（结构性）** | `AddMonoidAlgebra.instDecidableEq` 链（`Equiv.decidableEq→Injective.decidableEq'→Multiset Quot`）tactic 污染，`decide` stuck on ▸（logs/probe2.log:33-45）。复活需自写 ~50 行内核友好 decEq，未做 |
| B'：Finsupp 支撑上 `∀ α ∈ p.support` 逐系数 decide | **BLOCKED** | 同 Quot 家族：`decidableDforallMultiset`/`Finsupp.instDecidableEq`/支撑构造全部 stuck（leaf36 系列 log） |
| 中间发现：pi-Fintype ∀-decide、Rat 内核 decEq（连 2/3） | **BLOCKED** | probe2 anchorNN（Multiset.Pi）；probe4（`Rat.mul 2 (Rat.inv 3)` 不规约） |
| **B''（终案）**：显式单项式 `List` + 纯函数键 + `coordProd`（Fin 递归，无 Finset）+ **整数标度证书**（D₀=lcm 分母；比值走 `C·α!·(d−α)!/d!`）+ `finPiFinEquiv.trans (finCongr hN)` 转 `Fin N` 后 `Nat.decidableForallFin` | **GO** | 两叶 RC=0，本文件全部数字 |

信任面：零 `native_decide`/`axiom`/`sorry`/`admit`；`#print axioms` 结果见
Evidence.md（全部 ⊆ 标准三；decide 检查项理论可更少）。

## 关键工程事实（本仓 Mathlib 905b958，2025-10-30 后）

- `∑ x ∈ s, f`（`in` 形式已删）；`LinearOrderedField` 弃用 → `[Field K][LinearOrder K][IsStrictOrderedRing K]`；
  `Finset.min'`/`max'` 不再吃函数；`Fin.castIso`→`finCongr`；单行 `variable` 两 binder 报错。
- `Mathlib.Algebra.BigOperators.Fin.lean:621` `finPiFinEquiv`（无 NeZero 要求）；其 `.symm`
  的混合进制解码内核可归约 ✓。
- 内核可归约族：Nat/Int 算术（GMP）、`List.foldr/getD/BAll`、`Nat.decidableForallFin`、
  Fin 字面量、`Finsupp.onFinset`（配合**自写** `DecidableEq (Fin n → ℕ)`，否则 Classical 回退死循环）。
- 内核**不可**归约族：一切 `Finset`/`Multiset` 商结构（支撑构造、bundled decEq、`∀ ∈` 有界量词）、
  Rat 规范化、MvPolynomial 的 Ring（noncomputable 但可 whnf——只在证明侧用）。

## 复现

```bash
cd /tmp/bernstein-kernel-pilot-w1/work
python3 dump_witness.py && python3 emit_lean.py     # 数据管线（自校验逐系数一致）
bash compile_module.sh BernsteinKernel.lean BernsteinKernel.olean   # 通用层
bash compile_leaf.sh Leaf36.lean                    # 81-系数叶（产出 olean）
bash compile_leaf.sh Leaf64.lean                    # 1215-系数根叶（~14 min）
bash compile_leaf.sh CheckAxioms.lean               # #print axioms 全家
```
（编译纪律：mkdir 原子锁 + `source ~/c17_backup/orch_guard.sh && GUARD_LEAN_MAX=0
GUARD_MEM_MAX_GB=20 guard_wait` + 单 `nice -n 19` lean；导入经由
`LEAN_PATH=/tmp/bernstein-kernel-pilot-w1/work:$(lake env printenv LEAN_PATH)`。）

## 未做 / 下一轮最小建议

1. **ℝ 桥**（把 ℚ 单位盒叶接成债务形 `∀ x ∈ box, 0 ≤ ztgG x`）：`peval_eq_eval`（List↔MvPolynomial）
   + `bconv_of_pOf` + `LeafReal.lean` 骨架已在 WIP，未编译。机械接续，~半天。
2. q=64 三债的剪枝探查（C 车道引擎在 q=36 上剪掉了 x1/x4；q=64 未剪——试差分符号
   定号坐标，可能把 1215 张量降维到 ≤81×4 级）。
3. 内核常数优化（6 ms/(β,mono) → 目标 ≤1 ms）：bconvInt 的每单项式因子表驱动化
   （预计算 `C(βᵢ,αᵢ)·αᵢ!·(dᵢ−αᵢ)!` 列表）、`Array` 代 `List`。
4. 守卫生成器版本戳（数据入 manifest 前的常规步骤）。
- **不宣称关闭任何 nli 债**——本车道只交付定标数字与最小真实单叶。
