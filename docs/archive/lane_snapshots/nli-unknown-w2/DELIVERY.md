# DELIVERY — `nli-unknown-w2` (W2-0 `hminus` 松绑 + W2-1 模板铺开)

仓库 `kepler-conjecture-lean4`（开工 `de5ac4c6`，期间他道提交推进到 `a97790a1`）。
**主仓 tracked 零改动**；新增 3 个 untracked 模块（`git status --porcelain` 仅 3 行 `??`）：

| 模块 | 行数 | 内容 |
|---|---:|---|
| `lean/Kepler/NliHminus.lean` | 287 | W2-0 `hminus ≥ 1.2313664` + 消费形 `6.0650528 ≤ 4·hminus²` + `deltaX` 凹性角点 kit（`dX_concave_1..6`、`dX_box_ge`） |
| `lean/Kepler/NliBanks3.lean` | 442 | 标量盒换算 helpers + `H` 六轴单调 kit（`H_mono_1..6`）+ 3 条 bank |
| `lean/Kepler/NliBanks4.lean` | 338 | 5 条 `ZTGIJCF4` bank |

```
$ cd lean
$ nice -n 19 lake env lean Kepler/NliHminus.lean -o .lake/build/lib/lean/Kepler/NliHminus.olean   RC=0
$ nice -n 19 lake env lean Kepler/NliBanks3.lean -o .lake/build/lib/lean/Kepler/NliBanks3.olean   RC=0
$ nice -n 19 lake env lean Kepler/NliBanks4.lean -o .lake/build/lib/lean/Kepler/NliBanks4.olean   RC=0
$ nice -n 19 lake env lean /tmp/nliunk2/probes/probe_import.lean                                  RC=0
```

## 1. W2-0 — `hminus ≥ 1.2313664`：**DONE**

`NliHminus.hminus_ge_12313664 : (1.2313664 : ℝ) ≤ hminus`，
`NliHminus.four_hminus_sq_ge : (6.0650528 : ℝ) ≤ 4 * hminus ^ 2`（下游消费形）。
axioms `[propext, Classical.choice, Quot.sound]`。

真根 `hminus = 1.23175442209…` ⇒ 本条余量 **3.9e-4**（不是卡的 1e-6 级）。
证法：`marchalQuartic h − lmfun h < 0` 于 `[1.2, 1.2313664]`（清分母后是四次多项式，
`√2` 用 `1.41421356 < √2 < 1.41421357` 夹逼，代 `h = 1.2313664 − t`、`t^k ≤ T^(k-1)t`，
`nlinarith` 收口）⇒ 根不可能落该区间 ⇒ 配合 `1.2 ≤ hminus` 得下界。

## 2. W2-1 — 8 条逐条判决

| # | 定理 | 判决 | 角点 `H`（证明用常数） |
|---:|---|---|---|
| 1 | `nliRestQITNPEA1_2_2` | **DONE** | `H(C,4,7.0267,7.0267,4,4) = 66.32` → 用 `66` |
| 2 | `nliRestMKFKQWU` | **DONE** | `H(C,C,C,4,C,C) = 226.06` → 用 `226` |
| 3 | `nliRestZTGIJCF4_1_1_1_1` | **DONE** | `226.06` → 用 `226` |
| 4 | `nliRestZTGIJCF4_1_1_1_0` | **DONE** | `69.19` → 用 `69` |
| 5 | `nliRestZTGIJCF4_1_1_0_1` | **DONE** | `69.19` → 用 `69` |
| 6 | `nliRestZTGIJCF4_1_0_1_1` | **DONE** | `69.19` → 用 `69` |
| 7 | `nliRestZTGIJCF4_1_0_1_0` | **DONE** | `19.14` → 用 `19` |
| 8 | `nliRestZTGIJCF4_0_1_1_1` | **REJECTED-PURELEAN** | 陈述**真**（`H` 角点 `69.19 > 0`，`probe_reject.lean` 已 `norm_num` 实测），卡在**证书分支**：`H_mono_*` 的 `x3 ≥ 5.76` 前提；该盒 `y3 ∈ [2,2·hmin] ⇒ x3 ∈ [4, …]` |

**额外 1 条（W2-0 直接松绑）**：`nliRestQITNPEA1_2_1` **DONE**（角点 `8.855` → 用 `8`）。
**额外未闭 1 条**：`nliRestMKFKQWUhalfwt` 同 #8（陈述真，角点 `8.855 > 0`；卡 `x3 ≥ 5.76` 分支）。

八条 DONE 的 `#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`；
三文件 `grep -nE "\bsorry\b|\badmit\b|\bnative_decide\b|^axiom "` 仅命中注释文字。

## 3. 关键发现（与 W1 口径的偏差）

1. **W1 §5/§6 的 `min H` 数字不可复现**。本车道用 Lean 定义逐字重算
   （TADIAMB 角点 `37.157084858` 与 W1 完全吻合，故公式无误），W1 的
   `ZTG* 243–763` 一组数字高估 3–10 倍。判据以本次实测为准。
2. **真正的松绑来源**：临界槽 `y ∈ [2·hmin, √8]` 的 `x` 下界是 `4·hmin²`。
   只用 `hmin ≥ 1.2` 时是 `5.76`（8 条里 5 条角点 `H < 0`，rad2 分支为**假**）；
   用 W2-0 的 `hmin ≥ 1.2313664` 后是 `6.0650528`，**8 条角点全部转正**。
   即 W2-0 的实际杠杆是 8 条，不是 3 条。
3. `x3 ∈ [4, 2·hmin]` 的 2 条（`ZTGIJCF4_0_1_1_1`、`MKFKQWUhalfwt`）需要的不是新常数，
   而是一套 `(x3−4)` 因子的第二证书分支（约 +200 行），超出 450 行/文件预算，止损交班。

## 4. Assembly 接线（编排者执行，本车道未触碰）

```
+import Kepler.NliBanks3
+import Kepler.NliBanks4
-lean/Kepler/Assembly.lean:1544  theorem nliRestQITNPEA1_2_2 : bank_QITNPEA1_2_2 := sorry
+lean/Kepler/Assembly.lean:1544  theorem nliRestQITNPEA1_2_2 : bank_QITNPEA1_2_2 := Kepler.NliBanks3.nliRestQITNPEA1_2_2
-lean/Kepler/Assembly.lean:1663  theorem nliRestMKFKQWU : bank_MKFKQWU := sorry
+lean/Kepler/Assembly.lean:1663  theorem nliRestMKFKQWU : bank_MKFKQWU := Kepler.NliBanks3.nliRestMKFKQWU
-lean/Kepler/Assembly.lean:1669  theorem nliRestZTGIJCF4_1_1_1_1 : bank_ZTGIJCF4_1_1_1_1 := sorry
+  ... := Kepler.NliBanks4.nliRestZTGIJCF4_1_1_1_1
其余 4 条 ZTGIJCF4（_1_1_1_0 / _1_1_0_1 / _1_0_1_1 / _1_0_1_0）同型接线（NliBanks4）。
+nliRestQITNPEA1_2_1 → Kepler.NliBanks3.nliRestQITNPEA1_2_1（若该行仍是 sorry）
```
共 **2 行 import + 8 行定理改写 = 10 行**。

## 5. 余量与下一波

本次后仍开着的 UNKNOWN：`nliRestZTGIJCF4_0_1_1_1`、`nliRestMKFKQWUhalfwt`、
`nliRestGCKBQEA`、`nliRestRQWUDDU`（4 条）。
**最值得下一波**：前两条 —— 陈述已实测为真（角点 `H = 69.19 / 8.855`），只需补
`x3 ≥ 4` 的 `H_mono` 证书分支（约 200 行，本车道已把 `G_i` 的 x3 因子重排规律摸清：
`8(x3−4)(x5−4) + 2(x3−4)(x4−4)(x6−4)` 形式可直接由 `G_1` 版本替换得到，`G_2` 起需另造）。
`GCKBQEA` 仍受 W1 §2 的四次障碍约束（`hminus` 已就位，仅剩一元四次证书）。
`RQWUDDU` 维持 NEEDS-CERT（曲面分割）。

## 6. 产物

```
~/c17_backup/lane_snapshots/nli-unknown-w2/
  NliHminus.lean / NliBanks3.lean / NliBanks4.lean
  patch.diff
  logs/compile_NliHminus.log / compile_NliBanks3.log / compile_NliBanks4.log / probe_import.log
  probes/probe_import.lean / probe_reject.lean / gen_*.py（模板生成器）/ algebra.py / polykit.py
```
