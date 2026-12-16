# DELIVERY — ztgmain-w1（ZTGIJCF4 γ4/dihY 定量下界套件）

## 0. 一句话

**Kit A（通用 dihY 下界套件 `ZTGDihKit`）已编译冻结**（RC=0，9 声明全标准三，
compile 4 s / RSS 5.76 GB）；**四条解耦债（`1_1_0_0`/`0_1_1_0`/`0_1_0_1`/`0_0_1_1`）
的 `dihY ≥ 1.008/0.875` 端未闭**——卡在箱级角点归约引理（`ztgG_box5`）的 Lean
记账上，两条实现路线均 `isDefEq` 爆炸（详 §3）；γ4 侧（Kit B）未启动（按工单 gating）。

## 1. 交付物

| 文件 | 状态 | 内容 |
|---|---|---|
| `patch.diff` | ✅ 可落库 | 仅 `lean/Kepler/Text/ZTGDihKit.lean`（新文件，171 行 diff，`git apply --check` 对 HEAD 通过 ✓） |
| `ZTGDihKit.lean` | ✅ RC=0 冻结 | 9 声明全 `[propext, Classical.choice, Quot.sound]`（见 Evidence §1） |
| `NliBanksZTGIJCF4Dih_WIP.lean` | ⛔ 未编译 WIP | 4 箱 × dihY 下界（生成器产物，依赖未落的 `ztgG_box5`）——不在 patch 里 |
| `b/gen_dih.py` | 工具 | 模块 2 生成器（闭式系数 + Bernstein 可行性检查 + Lean 生成） |
| `b/g4iv.py` 等 | 工具 | Phase-0 区间/数值验证（mpmath 40–60 dps，已对树内 4 个已证值校准） |

## 2. Kit A 冻结内容（`ZTGDihKit`，全部标准三）

1. **通用 `atn2` 下界引理**：`ztg_atn2_ge`（分支分析，`0 < x → 0 < s → s·|y| ≤ x →
   arctan s − π/2 ≤ atn2 x y`）+ `ztg_dihXf_ge_arctan` / `ztg_dihY_ge_arctan`
   （`x_i = y_i²` 定义式包装）。**意义**：`s·|deltaX4| ≤ √(4x1Δ)`（一个纯多项式
   不等式）⟹ `dihY ≥ arctan s`——角度下界完全化归为多项式不等式，无三角常数。
2. **有理 arctan 下界**：`ztg_arctan_8_5_lb`（`1.008 ≤ arctan(8/5)`）、
   `ztg_arctan_6_5_lb`（`0.875 ≤ arctan(6/5)`）——经 `arctan` 加法公式在 1 处拆分
   （`arctan(8/5) = π/4 + arctan(3/13)`）+ `g4v_atan_pos_bounds`（order-32 交错
   Taylor 括号）+ `g4v_pi_bounds_d8`。
3. **逐线证书多项式**：`ztgG q x1 … x6 = 4·x1·deltaX − q·delta4²`（irreducible，
   防 defeq 爆炸）。

## 3. 未闭：`ztgG_box5`（箱级角点归约）——精确 blocker

**目标**：`(hcorner : 32 个角点界 r ≤ ztgG(…corner…)) ⟹ r ≤ ztgG(…x…)`（x2…x6
逐坐标从角点化归到箱内任意点）。数学内容（`ztgG` 逐坐标凹 + 五步 Jensen）已
数值验证 ✓（`b/lines2.py`：32/32 线全过、真线最小值 +1218/+684）。

**两条 Lean 实现路线均 `isDefEq` 爆炸（40M heartbeats）**：
1. Bool-∀ hcorner + `with_reducible exact hcorner ⟨bools⟩`：`with_reducible` 挡住
   ite 的 Decidable 实例归约 → 卡死；
2. 32-fold conjunction hcorner + 投影 `exact hcorner.1/.2.1/…`：错位叶上 `exact`
   的默认透明度 defeq 把 `ztgG → deltaX → deltaX4 → 多项式` 全展开 → 爆炸。

**根因**：`exact` 的默认透明度 defeq 会沿 `ztgG → deltaX → deltaX4` 链展开
（不可逆的幂级爆炸）。候选解法（下一车道）：(a) `attribute [irreducible]` 同时
作用于 `ztgG/deltaX/deltaX4`（触碰共享定义 ✗ 违规）；(b) 角点事实改用 32-fold
conjunction + 投影（本轮未试干净：attempt 28 的爆炸源于当时 concavity 证明体
的错误级联，非投影本身——下一车道值得一试）；(c) 生成器直接产出 32 条「已解
偶」的叶定理（`have hleafN : r ≤ ztgG … := hcorner ⟨bits⟩` 的逐叶 have 链）。

**注意**：attempt 25 曾出现「concavity 引理全标准三」的误报——该轮日志只打印了
错误点之前的 21 条 axiom，concavity 引理实际处于错误级联中（hj1/hj2 的
`mul_nonneg` 形状错误）。本轮（attempt 35）已用 `sub_nonneg.mpr (min_le_left …)`
修正并逐条确认 9/9 标准三。

## 4. 下一车道工作清单（按性价比）

1. `ztgG_box5` 的 (c) 路线：生成器逐叶产出 `have hleafN` 链（避开 defeq 爆炸），
   预计 32×4 = 128 叶 × ~8 行 ≈ 1k 行，一轮可编。
2. `NliBanksZTGIJCF4Dih` 的四条 `ztg_dihY_<bits>`：`hcorner`-conjunction 喂入 +
   `ztg_arctan_8_5_lb/6_5_lb` 收口 → `dihY ≥ 1.008/0.875` 编译落地。
3. γ4 侧（Kit B）：`0 ≤ gamma4fgcy` 型包络——独立大工程，另立车道。
4. Assembly 接线（等 γ4 侧就绪后）：`ztg_of_global_bounds` 消费
   `γ4 ≥ 0.05（trio）/0.065（0011）` + `dihY ≥ 1.008/0.875`。

## 5. 数值证书（Phase 0，区间验证 ✓）

| debt | s | D_lb | 角点数 | 32 线 Bernstein | 真线 min |
|---|---|---|---|---|---|
| `1_1_0_0`/`0_1_1_0`/`0_1_0_1` | 8/5 | arctan(8/5) ≥ 1.008 | 32 | +628.6 (全 32 线) | +1218.2 (逐线) |
| `0_0_1_1` | 6/5 | arctan(6/5) ≥ 0.875 | 32 | +684.5 (全 32 线) | +684.5 (逐线) |
| `1_0_0_1`/`1_0_0_0`/`0_0_1_0`/`0_0_0_1`/`0_1_0_0`/`0_0_0_0` | — | — | — | ❌ 多项式证书不成立 | — |

（`dihY` 下界的「直接形式」`4x1Δ − s²Δ4² ≥ 0` 在六条 joint 债的箱上**不成立**
（如 `1_0_0_1` 在 −3018），与其 `min dihY = 0.606/0.857/…` 一致——这些债本就
需要联合 trade-off，不在本 Kit 的四条解耦清单内 ✓ 与 Phase-0 分析一致。）

## 6. 合规声明

- 零 `sorry`/`axiom`/`admit`/`native_decide`（交付的 `ZTGDihKit` 9/9 标准三 ✓）；
- 陈述零改动；主仓 tracked 零改动（patch 只含新文件 ✓ `git apply --check` ✓）；
- 单 lean、`nice -n 19`、RSS ≤ 6 GB（实测 5.76–5.98 GB/轮）、不与 kernel 波抢锁
  （自锁 `/tmp/lean_lock_ztg` ✓，全局锁让给 kernel 波 ✓）；
- `gen_dih.py`/`g4iv.py` 等只在 `/tmp` 与快照 `b/`，未进主仓 ✓。
