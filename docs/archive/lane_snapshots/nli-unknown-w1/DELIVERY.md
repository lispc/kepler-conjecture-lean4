# DELIVERY — `nli-unknown-w1` (W1: 5 条 UNKNOWN)

仓库 `kepler-conjecture-lean4` @ `286eafe8`。新模块 **`lean/Kepler/NliBanks2.lean`**
（`namespace Kepler.NliBanks2`，唯一 import `Kepler.Text.PackingAuto21`，**1165 行**）。
主仓 **tracked 零改动**（新文件为 untracked；`git diff --stat` 里的其它改动来自并行车道）。
Assembly 未触碰；接线由编排者执行（见 §3）。

```
$ cd lean
$ nice -n 19 lake env lean Kepler/NliBanks2.lean \
    -o .lake/build/lib/lean/Kepler/NliBanks2.olean
RC=0     # wall 1:06，olean 12,570,160 bytes
$ # import 探针（probes/probe_import.lean）
$ nice -n 19 lake env lean /tmp/nliunk/probe_import.lean
RC=0
```

## 1. 五条判决

| # | 定理 | 判决 | `#print axioms` | 关键常数（实测 vs 证明用） |
|---:|---|---|---|---|
| 1 | `nliRestBIXPCGW6652007036a2`（`dihY < 2.8`） | **DONE** — `nliBIXPCGW6652007036a2` | `[propext, Classical.choice, Quot.sound]` | `deltaX ≥ 54`（真 min 54.71）；`deltaX4 ≥ -49.4`（真 -49.375）；`a = 1/2`：`0.25·49.4² = 610.1 < 4·5.76·54 = 1244.2`（2.0×） |
| 2 | `nliRestGCKBQEA`（`dihY > 0.606`） | **REJECTED-PURELEAN**（见 §2） | —（未证明） | 真 min `dihY = 0.6064255597`（阈值 0.606，余量 0.07%）；需要的 `4x1δ/δ4² = 0.4810970` vs `tan²(0.606) = 0.4802233`（余量 0.18%） |
| 3 | `nliRestBIXPCGW7080972881a2`（`dihY < 2.3`） | **DONE** — `nliBIXPCGW7080972881a2` | `[propext, Classical.choice, Quot.sound]` | `deltaX ≥ 100`（真 100.2496）；`deltaX4 ≥ -37.1`（真 -37.008）；`a = 5/4`：`1.5625·37.1² = 2150.6 < 4·5.76·100 = 2304`（7.1%） |
| 4 | `nliTskTADIAMB`（`2 < yOfX rad2X`） | **DONE** — `nliTSKAJXYTADIAMB` | `[propext, Classical.choice, Quot.sound]` | `rhoX − 8·deltaX ≥ 37`（真 min 37.157，在盒下角）；`deltaX ≥ 157`（真 157.067）；`rad2X = rho/(4δ) > 2` |
| 5 | `nliRestBIXPCGW1738910218a2`（`dihY < 2.3`） | **DONE** — `nliBIXPCGW1738910218a2` | `[propext, Classical.choice, Quot.sound]` | `deltaX ≥ 96`（真 96.1095）；`deltaX4 ≥ -35.7`（真 -35.6974）；`a = 5/4`：`1.5625·35.7² = 1991.4 < 4·5.76·96 = 2211.8`（11%） |

四条 DONE 的 `#print axioms` 均为标准三（子集不缺）；无 `sorry`/`axiom`/`admit`/`native_decide`
（`grep -nE "\bsorry\b|\badmit\b|\bnative_decide\b|^axiom "` 仅命中文件头注释里的 "no `sorry`" 字样）。

## 2. #2 `GCKBQEA` — REJECTED-PURELEAN 的卡点（带量级证据）

**陈述为真但不是"值域不够"而是"余量 < 0.2% + 需要新 hminus 5 位包络"**：

1. **真误差极小**（mpmath 40 位）：
   盒 `[2hmin,2hplus]×[2,√8]⁵` 上
   `min dihY = 0.6064255597429212600575323`，取在角点
   `(2hminus, 2, √8, 2, 2, √8)`（`x = (6.068875825, 4, 8, 4, 4, 8)`），阈值 0.606，
   相对余量 **0.07%**。
   *（TRIAGE 写的 "采样 min 0.7269，余量 20%" 是**内点采样伪影**：三角函数的极值在盒角点上，
   随机内点永远采不到。本车道逐角点 + 高精度复核后修正为 0.606426。）*
2. **纯 Lean 需要的核心不等式**：`δ4 > 0` 支 `dihY = arctan(√(4x1δ)/δ4)`，要证
   `> 0.606` ⟺ `4x1δ/δ4² > tan²(0.606) = 0.48022333`。该比值在盒上的**真最小值**
   `= 0.48109704`（同一角点）——余量 **0.18%**；且必须用 `a = tan(0.606) = 0.6929815`
   与 `√ratio = 0.6936116` 之间的 **6.3e-4** 间隙。
3. **现有 hminus 包络不够**：仓库只有 `mi_hminus_prop : 1.2 ≤ hminus < 1.3`。
   只用到 `hminus ≥ 1.2`（即 `x1 ≥ 5.76`）时，同一角点比值降到
   **0.41081515 < 0.48022333** ⇒ 结论**反而为假**；要把比值抬到 0.48022 以上必须证明
   **`hminus ≥ 1.2313664`**（5 位有效数字；`x1` 阈值 6.0650528）。这个包络目前**仓库里没有**。
4. **即使补了 hminus，形式化仍难过**：`F_c = 4x1δ − c²δ4²`（`c ≈ 0.693`）对 `x1` 是**四次**，
   在盒上二阶导变号（数值验证 `∂²F/∂x1²` 有正有负）⇒ NliBanks 的"逐变量凹 + 角点归约"
   **不能用于 x1**；需要在 32 个 `(x2..x6)` 角点上逐条证一元四次不等式（每条余量 <0.2%）。
   加上 `tan(0.606)` 的 4 位有理界（Taylor 需 sin 3 项 + cos 4 项）。
   合起来远超工单 450 行止损线（粗估 +300~400 行且需先造 hminus 引理 ~100 行）。

**结论**：`GCKBQEA` 保持 `sorry`；任何未来重开此条必须先落 `hminus ≥ 1.23137`（或等价
`marchalQuartic` 根的区间包络），并改用一元四次证书路线。

## 3. Assembly 接线（编排者执行，本车道未触碰）

```
+import Kepler.NliBanks2
...
-lean/Kepler/Assembly.lean:935  theorem nliTskTADIAMB : bank_TSKAJXYTADIAMB := sorry
+lean/Kepler/Assembly.lean:935  theorem nliTskTADIAMB : bank_TSKAJXYTADIAMB := Kepler.NliBanks2.nliTSKAJXYTADIAMB
-lean/Kepler/Assembly.lean:1600 theorem nliRestBIXPCGW1738910218a2 : bank_BIXPCGW1738910218a2 := sorry
+lean/Kepler/Assembly.lean:1600 theorem nliRestBIXPCGW1738910218a2 : bank_BIXPCGW1738910218a2 := Kepler.NliBanks2.nliBIXPCGW1738910218a2
-lean/Kepler/Assembly.lean:1606 theorem nliRestBIXPCGW7080972881a2 : bank_BIXPCGW7080972881a2 := sorry
+lean/Kepler/Assembly.lean:1606 theorem nliRestBIXPCGW7080972881a2 : bank_BIXPCGW7080972881a2 := Kepler.NliBanks2.nliBIXPCGW7080972881a2
-lean/Kepler/Assembly.lean:1612 theorem nliRestBIXPCGW6652007036a2 : bank_BIXPCGW6652007036a2 := sorry
+lean/Kepler/Assembly.lean:1612 theorem nliRestBIXPCGW6652007036a2 : bank_BIXPCGW6652007036a2 := Kepler.NliBanks2.nliBIXPCGW6652007036a2
```
（`nliRestGCKBQEA`（:1774）保持 `sorry`。）

## 4. 证明方法（可复用件）

1. `deltaX` 对每个变量单独凹（6 枚 `dX_concave_i`，二次系数 = −配对变量），
   盒上最小值在有理角点 ⇒ `dX_box_ge_b1/b3/b5/bT`（64 角点 `norm_num`）。
2. `deltaX4` 对 `x1` 凹（系数 −1）、对 `x2..x6` 线性 ⇒ 最小值也在角点
   （6 枚 `d4_min_i`，`key` 分别为 `(t−a)(b−t)` / `0`）⇒ `d4_box_ge_b1/b3/b5`。
3. `mi_lindihpi_lt_y`（PA21 现成）把 `δ4<0` 支的 `dihY < π − arctan a` 化成
   `a²·δ4² < 4·x1·δ`；再用 `poly_step`（角点常数比较）闭合。`δ4 ≥ 0` 支用
   `atn2 a b ≤ 0`（`a>0, b≤0`）⇒ `dihY ≤ π/2 < 2.3/2.8`。
4. **TADIAMB 新模板**：`H = rhoX − 8·deltaX` 对每个变量**凸**（系数 `x_pair(8−x_pair) ≥ 0`），
   但逐轴**单调递增**。用 6 枚 `H_mono_i` 做**望远镜**：
   `H(x) − H(x_i:=lo_i) = (x_i−lo_i)·G_i + x_pair(8−x_pair)(x_i−lo_i)²`，
   `G_i` 的 `u = x−lo` 展开**系数全非负**（`G_1,G_2` 用 `(2·lo−8)(16−(x4−4)²)` 配平），
   一次闭合 `H ≥ H(下角) = 37.157`。**这是 rad2 族的通用模板**（§5）。

## 5. 余下 11 条 UNKNOWN 的起手点建议

本车道把 16 条 UNKNOWN 中除 W1 外的 11 条按"是否同一技术类"实测分了级：

**A. 可直接复用 TADIAMB 模板、且不需要更紧 hminus 包络（8 条，优先做）**
`nliRestQITNPEA1_2_2`、`nliRestMKFKQWU`、`nliRestZTGIJCF4_1_1_1_1`、
`..._1_1_1_0`、`..._1_1_0_1`、`..._1_0_1_1`、`..._1_0_1_0`、`..._0_1_1_1`。
实测：`H = rhoX − 8δX` 在这 8 个盒上**逐轴单调递增**（随机 2000 点 ∂H/∂x_i 全 > 0），
且**只用 `hminus ≥ 1.2`（有理超盒）** 时角点 `min H > 0`
（最小是 `QITNPEA1_2_2` 的 58.3，其余 218.6–716.0）。
首条约 250–350 行（模板已在 `NliBanks2.lean` §TADIAMB），后续每条约 60–120 行。

**B. 同模板但需要 5 位 `hminus` 包络（2 条，等 A 或 #2 的 hminus 引理）**
`nliRestQITNPEA1_2_1`、`nliRestMKFKQWUhalfwt`：真角点 `min H = 9.23`（rad2X = 2.0106），
但有理超盒（`x1 ≥ 5.76`）上 **min H = −4.63** ⇒ 与 #2 同一卡点（`hminus ≥ 1.23137`）。

**C. 改判 NEEDS-CERT（1 条）**
`nliRestRQWUDDU`（`dihY > 0.76 ∨ eta² > 2 ∨ eta² > 2`）：`dihY` 真 min 0.7269 < 0.76，
分割面是曲面（`dihY` 与 `eta` 联合定号），两分支各自的余量只有 3% 量级且互相咬合；
纯 Lean 需要曲面分割证书，建议直接并入证书农场，不要再用 W 车道。

**D. #2 `GCKBQEA`**：已判 REJECTED-PURELEAN（§2）；重开前置 = `hminus ≥ 1.23137` 引理。

## 6. 产物

```
~/c17_backup/lane_snapshots/nli-unknown-w1/
  NliBanks2.lean        # 1165 行，RC=0
  patch.diff            # 新文件 diff（tracked 零改动）
  DELIVERY.md
  Evidence.md
  logs/{compile_module,compile_olean,probe_import}.log
  probes/{probe_import.lean,probe_tadiamb_mono.lean,gck_evidence.py,rad2boxes.py}
```
