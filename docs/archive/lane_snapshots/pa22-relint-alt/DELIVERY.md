# DELIVERY — `pa22-relint-alt`

## 状态: **DONE**

`RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT_ALT` 已落在
`lean/Kepler/Text/Polytope.lean`（**纯 addition**，63 insertions / 0 deletions）。
未触碰任何已有定理，未产生新 `sorry`/`axiom`/`admit`/`native_decide`。

## 最终签名（逐字，Polytope.lean:1846）

```lean
theorem RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT_ALT {V : Set V3} {P : Set V3}
    (h : V3 → Set V3) (a : V3 → V3) (b : V3 → ℝ) (p v0 : V3)
    (hV : V.Finite)
    (hh : ∀ v ∈ V, h v = {x : V3 | a v ⬝ᵥ x ≤ b v})
    (hP : P = ⋂ v ∈ V, h v)
    (hv0 : v0 ∈ V)
    (hpv : a v0 ⬝ᵥ p = b v0)
    (hrest : ∀ w ∈ V, w ≠ v0 → a w ⬝ᵥ p < b w) :
    p ∈ intrinsicInterior ℝ (P ∩ {x : V3 | a v0 ⬝ᵥ x = b v0})
```

## 为什么是这个签名（#10 消费形状）

- HOL 真陈述 `counting_spheres.hl:5518-5526`：
  `FINITE V ∧ (∀v∈V. h v = {p | a v dot p ≤ b v}) ∧ P = INTERS (IMAGE h V) ∧
   v0∈V ∧ a v0 dot p = b v0 ∧ (∀w∈V. w≠v0 ⇒ a w dot p < b w) ⇒
   p ∈ relative_interior (P ∩ {p | a v0 dot p = b v0})`。
  本签名逐项照搬；编码按本文件头部约定：`INTERS (IMAGE h V)` → `⋂ v ∈ V, h v`，
  `relative_interior` → `intrinsicInterior ℝ`。
- #10 的 HOL 用法（`counting_spheres.hl:6124`）以
  `MATCH_MP_TAC RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT_ALT` 消费，实例化 `a := I`；
  #10 目标里约束是 `h v = {p | v · p ≤ b v}`、facet 是 `P ∩ {p | v · p = b v}`。
  所以这里 `a : V3 → V3` 保留为**显式参数**（`a := id` 即 #10 形状，已逐字编译验证，
  见 `logs/consumer_probe_tail.lean`）；若把 `a` 去掉会失去 HOL 逐句移植的对应性。
- `P` 与 `V` 取 implicit，与同文件 `RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT`
  （`{s} {F}` implicit）风格一致；调用处可 `(P := ...)` 显式给。
- 不需要 irredundant / `hmin`（HOL `_ALT` 特意去掉）；也不需要 `a v0 ≠ 0`
  （HOL 同样不需要）。

## 位置

- `Polytope.lean:1834`（`RELATIVE_INTERIOR_OF_POLYHEDRON` 之后、`#18` 之前）。
- 放在 :874 之后 63 行位置的原因是**纯 addition + 零复制**：这里可直接复用 #14 kit
  已有的 private `affineSpan_subset_hyperplane`（`:1496`）。若紧贴 :874，则必须复制
  该 17 行 private lemma（或把已有 lemma 前移，属非纯 addition，本车道不做）。

## 行数

- 新增 63 行（section/doc 注释 11 行 + 定理 50 行 + 空行 2 行）＝ `git diff --numstat` 的 `63 0`。

## 验证

| 项 | 结果 |
|---|---|
| `nice -n 19 lake env lean Kepler/Text/Polytope.lean` | **RC=0**，real **6.85s**（两次 final：6.85s / 7.58s；baseline 8.79s） |
| `#print axioms …RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT_ALT` | `[propext, Classical.choice, Quot.sound]`（标准三） |
| 新增 warning | 无（baseline/final 输出均 115 行，归一化行号后 `diff` 为空） |
| 禁用词 | 新增块内 0 处 `axiom`/`sorry`/`admit`/`native_decide` |
| 主仓 tracked 面 | 仅 `lean/Kepler/Text/Polytope.lean`，`63 0` |
| 消费者形状 | `a := id` 的 #10 式实例化 example 编译 RC=0（7.68s） |

## #10 现在还剩哪几件

1. **DEF-FIX（N9）**：`weaklySaturatedP22 := True`（PA22:357）→ 真 `weakly_saturated`
   （PA3:35）。当前 #10 陈述为假（六边形反例已数值验证），不修定义不可证。
2. **真 weak_saturation（N11）**：PA22:6883 现证明靠 `True` 桩，定义修好后须改回
   最大基数扩张（~120–250 行）。
3. **#10 装配本体（N12）**：`b/f/h/P` 构造 + 11 conjuncts（~300–450 行），
   届时直接消费本 ALT（`a := id`）。
   （N8 `TARJJUW` 在树但吃 `weakly_saturated`，随 DEF-FIX 解锁；N6/N10 已证。）

## 产物

- `patch.diff`（`git diff`，74 行；`git apply --check --reverse` 通过）
- `DELIVERY.md`、`Evidence.md`
- `logs/`：`baseline.out/.time`、`final1.out/.time`、`final2.out/.time`、
  `axioms.out/.time`、`consumer3.out/.time`、`AltDev.lean`、
  `consumer_probe_tail.lean`、`axioms_probe_tail.lean`、`git_status.txt`
