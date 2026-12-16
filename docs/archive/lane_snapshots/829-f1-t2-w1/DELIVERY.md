# DELIVERY — lane `829-f1-t2-w1`（2026-12-04）

**件**：f1 分支的 **合并多项式 + Taylor-2** 叶检查器（对齐引擎 `f1_hi`）。
10 个新文件、896 行，纯新增（零既有文件改动）。

## 1. 交付物

| 文件 | 行 | 内容 |
|---|---|---|
| `lean/Kepler/Text/TaylorSecond/Hess829/F1PolyT.lean` | 93 | 生成表 `f1PolyT`（46 monomials）+ `f1PolyT_eval : Poly6.eval f1PolyT x = 1000 * f1F x`（ring） |
| `lean/Kepler/Text/TaylorSecond/Hess829/CheckF1T2.lean` | 168 | `g1T2`/`h1T2`/`checkF1T2` + `h1T2_sym` + `checkF1T2_sound` |
| `.../LeafT2_0.lean` … `LeafT2_6.lean` | 66×7 | 7 张真实引擎 f1 闭叶（含 sub 3 `LLLLLFFF` raw 叶），逐叶 `decide +kernel` + end-to-end `f1F < 0` |
| `.../NegCtlT2.lean` | 173 | 3 个负控（f2 叶盒 / f1 正区盒 / 扰动盒）+ 4 个内核变号见证 |

`patch.diff`：相对 `HEAD`（`0c3201b89`），10 个 `new file mode`，头双侧
`a/lean/... b/lean/...`。

## 2. 检查器形态（`CheckF1T2.lean`）

```
f1PolyT              -- 1000·f1 = 4000·x₁·Δ − 833·Δ₄² 精确展开（46 monomials, maxdeg 4）
v   = pevPoint bx f1PolyT                     -- 中心点值
g j = pevPoint bx (f1PolyT.pdiff j)           -- 中心梯度
H   = pevT1D 1 bx (∂ᵢ∂ⱼ f1PolyT)              -- 整盒 Hessian（Taylor-1 收紧，对称化 by construction）
ub  = v.hi + Σⱼ wⱼ|gⱼ| + ½ Σⱼ wⱼ(wⱼ|H_jj| + Σ_{k<j} 2w_k|H_jk|)
checkF1T2 bx = if ub < 0 then some ub else none
```

- 与引擎 `f1_hi`（`jet6_v2` 的 `VB(J) = J.v ± (sum2q + errq/2)`）同形：
  `NLI6.taylorN_upper`（`Checker.lean:974` 证 f2 用的同一条）+ `s1Of`/`s2Of`
  （`Checker.lean:740/762`，**零重复实现**）+ `s1Cast`/`s2Cast`/`double_sum_eq`。
- `checkF1T2_sound : checkF1T2 bx = some ub → ∀ x ∈ bx.set, f1F x < 0`
  （`pevPoint` 的 `mem`、`pevT1D_sound 1`、`partial1_eval`/`partial2_eval`/
  `partial2_comm`、`QBox.width_bound`/`convex_seg`/`centre_mem`、`contDiff_eval 2`；
  末步 `1000·f1 < 0 ⟹ f1 < 0`）。
- **不改** `CheckF1.lean` / `LeafF1_0.lean` / `NegCtlF1.lean`；只用既有引理。

## 3. 验收原文（`#print axioms`，逐条来自编译日志）

```
'...f1PolyT_eval'        depends on axioms: [propext, Classical.choice, Quot.sound]
'...h1T2_sym'            depends on axioms: [propext, Classical.choice, Quot.sound]
'...checkF1T2_sound'     depends on axioms: [propext, Classical.choice, Quot.sound]

'...leafT2_check_0..6'   depends on axioms: [propext, Quot.sound]
'...leafT2_sound_0..6'   depends on axioms: [propext, Classical.choice, Quot.sound]

'...negctlT2_f2leaf'        depends on axioms: [propext, Quot.sound]
'...negctlT2_positive'      depends on axioms: [propext, Quot.sound]
'...negctlT2_perturbed'     depends on axioms: [propext, Quot.sound]
'...negctlT2_f2leaf_pt' / _witness / _positive_pt / _positive_witness /
   _perturbed_pos_pt / _perturbed_neg_pt / _perturbed_pos / _perturbed_neg
                          depends on axioms: [propext, Classical.choice, Quot.sound]
```

**零 `sorryAx`**，全部为 `[propext, Classical.choice, Quot.sound]` 的子集。

## 4. 真实叶（7 张，逐叶 wall/RSS，nice -n 19，单槽）

| 叶 | 来源 | depth | 引擎 `f1_hi` | 镜像 `ub` | wall | peak RSS |
|---|---|---|---|---|---|---|
| `LeafT2_0` | sub 3 leaf 0（`LLLLLFFF` raw 叶；**v1 `checkF1` 拒绝的同一盒**） | 13 | -1.954e+02 | -1.968e+05 | 22.3 s | 7.21 GB |
| `LeafT2_1` | sub 3 leaf 1 | 12 | -6.418e+01 | -6.617e+04 | 22.2 s | 7.21 GB |
| `LeafT2_2` | sub 278 leaf 0 | 9 | -9.307e+02 | -9.737e+05 | 20.5 s | 7.21 GB |
| `LeafT2_3` | sub 278 leaf 4 | 6 | -1.906e+02 | -2.764e+05 | 23.9 s | 7.21 GB |
| `LeafT2_4` | sub 278 leaf 11 | 12 | -1.787e+01 | -2.966e+04 | 24.1 s | 7.21 GB |
| `LeafT2_5` | sub 278 leaf 18（引擎余量最小 -4.95） | 15 | -4.951e+00 | -1.054e+04 | 21.9 s | 7.21 GB |
| `LeafT2_6` | sub 278 leaf 2 | 8 | -1.162e+03 | -1.212e+06 | 20.4 s | 7.21 GB |

单 check 边际成本（`ProbeCheckT2`：仅 `decide +kernel`，叶文件已 import）：
**22.0 s wall / 19.7 s user / 7.20 GB**。对照：v1 `checkF1` 7.5 s/check；
f2 `checkLeaf` 29.89 s。

## 5. 负控（3 个，全部 `checkF1T2 = none` + 内核变号见证）

| 控 | 盒 | 引擎 `f1_hi` | 镜像 `ub` | 见证点 f1 |
|---|---|---|---|---|
| (a) f2 叶盒 | sub 0 f2 闭叶（`Leaf0.leafBox` 字面复制） | +7.615e+03 | +7.574e+06 | **+5.175e+03 > 0** |
| (b) f1 正区盒 | sub 3 raw 叶 +1（沿 x4 平移） | +1.632e+03 | +1.630e+06 | **+7.533e+02 > 0** |
| (c) 扰动盒 | sub 278 leaf 18 的 x4 上端 +3/4 | +1.962e+03 | +1.953e+06 | **+3.586e+02 > 0** 且 **-1.891e+03 < 0** |

(c) 是**同一盒内真实变号**（`negctlT2_perturbed_pos` / `negctlT2_perturbed_neg`
都在内核里证），所以拒绝是必要的，不是检查器弱。

## 6. 成本与舰队可行性（回答工单 §6）

- **单叶 22 s / 7.2 GB**（>v1 的 7.5 s，< f2 的 29.89 s），未超 60 s 闸门。
- **raw 闭率 100%**（524/524，镜像；7/7 内核），远超 ≥95% 目标 —— 不需要切分。
- 87,483 张 f1 叶的投影：**1 check/叶 × 22.0 s = 534.6 CPU·h**（100% 覆盖）。
  对照 v1：5.67 checks/叶 × 7.5 s ≈ 43 s/叶、覆盖 7.3%。
- 可选工程优化（未实装）：Hessian 用 mono（`dH=0`）实测 **10.8 s / 6.36 GB**，
  覆盖 454/524 = 86.6%；两段式（先 dH=0，失败再 dH=1）均值
  ≈ 0.866×10.8 + 0.134×32.8 = **13.8 s/叶 → 335 CPU·h**，同样 100% 覆盖。
- 内存护栏：单进程 7.2 GB，3 并发 ≈ 21.6 GB ≤ 24 GB，可跑 3 槽（建议 2–3）。

## 7. 证据（详见 `Evidence.md`）

- 表溯源：Lean `deltaT`(22)/`d4T0`(10) 与引擎 `DELTA`/`D4I[0]` **逐项相等**（support + 系数）。
- `P = 1000·f1` 精确恒等：**2624 点**（2100 随机有理点 + 524 叶盒中心）**0 不符**；
  与引擎 AST `f829.F1AST` 的**精确**（非浮点）求值同点比较 **0 不符**。
- Lean 侧恒等 `f1PolyT_eval` 为内核事实（ring）。
- 闭率/符号：524/524 与引擎 `f1_hi` 同号。

## 8. 偏差与未覆盖

- 无已实现陈述/定义改动；无新增 axiom/sorry/admit/native_decide。
- 数字签名 pin（`checkF1T2 box = some ⟨n,d⟩`）**未做**：QR 是未约分对，需要逐 op
  镜像 QR 的 (n,d) 表示；本车道用「镜像 ub 数值 + 内核 isSome 判定 + 声音性」代替。
- 7 张叶只是代表（sub 3 两张全取 + sub 278 五张）；全量 87k 叶未跑（工单只要求 ≥6）。
- `set_option maxRecDepth 64000` 用于重建大数项（elaborator 资源旋钮，零信任内容；
  kernel 重新检查证明项）。
