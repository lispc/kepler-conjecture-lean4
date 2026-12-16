# DELIVERY — 车道 `ejrcfjd-dw-W-window-w1`（W4 装配的四个窗口槽 `W4AsmWindowSlot_p35` 供出）

日期：2026-10-28　基底：合并基底 **M1d**（`/tmp/la35split/LA35Sfx31u.M1d.lean`，10,922 行）
交付文件：`LA35Sfx31u.final.lean`（11,196 行 = M1d + 纯文末追加 274 行）
`head -10922 final | cmp - M1d` ✓ 纯追加；主仓 tracked 文件零改动；未用任何 `lake` 子命令。

## 0. 交付口径（诚实声明：已闭子件 + 精确前沿）

任务书允许「深水件按序交已闭部分 + 精确前沿」。本车道按交付序 W1 → W2 → W3 → W4 推进，
**W1 + W2 + 全部供给件已闭**（终态探针 EXIT=0、公理 = 标准三）；**W3（切片窗口槽）
+ W4（四装配前提件）未闭**，完整草稿（652 行）与精确前沿见 §6 / `frontier_w3w4.lean`。
前沿卡点（供下一车道接手）：(i) w3SliceBase/w3SliceDiag 的 `kchDartNonColl_p35`
显式 `d` 实例化已解除 whnf 心跳磨盘（`Prod.fst ↦ 6.8M` 展开），剩余 ≈10 处机械错误
（arg 序、Ne 方向、`0+1` numeral-vs-HAdd 匹配），全部已在 `frontier_w3w4.lean` 内定位，
预计 ≤2 轮探针可闭。(ii) 两个已定位的坑：`Function.iterate_succ_apply'` 在本版方向为
`f^[n.succ] x = f (f^[n] x)`（与惯例相反）；`i + 1`（Nat.add 首参递归）对自由 i 不
whnf-归约，凡与 `Nat.succ`/λ-应用形比较均需 omega-桥（`show i + 1 = Nat.succ i from by omega`）。

## 1. 终态验证

- 终态探针：`$S/probe.log` —— `lean -M 14000`（单进程串行、nice 19、pty）**EXIT=0、0 error**。
- 公理检查：`$S/axcheck.log` —— 检查副本（final + 5 行 `#print axioms`，另存于
  `lane_W/LA35Sfx31u.final.lean` 不进交付件）编译 **EXIT=0**，五件全部仅依赖标准三公理：
  `w1OrigWindow_p35 / w2OrigMono_p35 / wSectorAt_p35 / wDartSector_p35 / wRhoPreimEq_p35`
  → `[propext, choice, Quot.sound]` ✓
- 禁词：本追加块无 `sorry` / `admit` / `native_decide` / `open Classical` / maxHeartbeats-提升 ✓
- diff：`$S/kit-dw-W.diff`（对 M1d，342 行）；patch 正向应用 = final **IDENTICAL**、
  反向应用 = M1d **IDENTICAL** ✓

## 2. 件清单（已闭，全部 `_p35`，纯追加，块标 `lane W (ejrcfjd-dw-W-window-w1)`）

| 件 | 签名（逐字，省略 binder 包裹） |
|---|---|
| `wRhoPreimEq_p35` | `{V E FF} {x y t : V3} (hfan : LocalFan V E FF) (hEE2) (hxV : x ∈ V) (hyV : y ∈ V) (hx : rhoNode1 FF x = t) (hy : rhoNode1 FF y = t) : x = y`（ρ 前像唯一，轨道周期两两相异 + kchPeriodMod） |
| `wSectorAt_p35` | `{V E FF} {u : V3} (hfan : ConvexLocalFan V E FF) (hEE2) (hu : u ∈ V) (z : V3) (hz : z ∈ V) : 0 ≤ azim 0 u (rhoNode1 FF u) z ∧ azim 0 u (rhoNode1 FF u) z ≤ Real.pi`（原扇顶点闭楔扇形 = `sandwichTwoOfConvex_p35` 在 `lfVertKit_p35` 两邻分解上的实例） |
| `wDartSector_p35` | 同上取 dart 形：`{d} (hd : d ∈ FF) (z) (hz) : 0 ≤ azim 0 d.1 d.2 z ∧ azim 0 d.1 d.2 z ≤ Real.pi`（`kchRhoDet_p35` + `rw [← hρ]` 把 ascription 归一） |
| `wEEprimeFF_p35`（private） | `{u} (hfan : LocalFan V E FF) (hEE2) (hu) : EE_p3 u (ePrime_p3 E FF) = ({rhoNode1 FF u, ivsRhoNode1 FF u} : Set V3)`（经 `wEEprimeTwo_p35` 有向双邻折成） |
| `w1Body_p35`（private） | `{u} (hfan : ConvexLocalFan V E FF) (hEE2) (hu) (hncu : ∀ t ∈ V, t ≠ u → ¬ Collinear3 0 u t) : nwWindowBody_p35 V E FF (u, rhoNode1 FF u) (ivsRhoNode1 FF u) V.ncard (fun n => (rhoNode1 FF)^[n] u)`（W1 槽体 14 支：c = ιu、k = 轨道周期 = V.ncard、ρ = 原轨道） |
| **`w1OrigWindow_p35`（W1）** | 同 w1Body 前提 `: W4AsmWindowSlot_p35 V E FF (u, rhoNode1 FF u)`（`nwSlotIff_p35.mpr` 一行装配）|
| **`w2OrigMono_p35`（W2）** | `{u} (hfan) (hEE2) (hu) (hncu) (hnotcirc : ¬ Circular V E) {i j} (hij : i < j) (hjk : j < V.ncard) : azim 0 u (rhoNode1 FF u) ((rhoNode1 FF)^[i] u) ≤ azim 0 u (rhoNode1 FF u) ((rhoNode1 FF)^[j] u)`（W1 槽体 + `nwNoWrapOfWindow_p35`（hanti ← `ncHantiOfNotCircular_p35 hnotcirc` 对原边）⟹ hnowrap ⟹ `monoWindowNowrap_p35`）|

HOL 对应：COVEX_OF_LOFA_HALF_CIRCLE 的两次 MONO_AZIM_AS_BTA_I（local_lemmas.hl:4261/:4505）对**原扇**；方位界直接来自 `ConvexLocalFan` 凸性闭楔合取支（`wedgeInFanGe`/`azimInFan` 经 `lfVertKit_p35` 两邻 + `wedgeInFanGe_two_p35`/`azimInFan_two_p35` 收口）。

## 3. 显式前提使用点（逐条）

1. **`hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2`**：全部供给件与 W1/W2 的入口——
   `lfVertKit_p35 hlf hEE2 hu`（二邻分解 EE_p3 u E = {ρu, ιu}、ιu ∈ V、ρ ιu = u、ρu ≠ ιu，
   W1 的 c/k − 1 支与 ePrime 二邻）、`kchOrbitMapV_p35`/`kchOrbitCycle_p35`（k = V.ncard
   轨道周期 + 覆盖 + 两两相异）、`kchIterInV_p35`（轨道留 V）、`kchRhoDet_p35`（wDartSector
   的 ρ-判定）、`sandwichTwoOfConvex_p35` 的 hEE 支（方位扇形收口）。
2. **`hnc`（NC2 在飞）**：以 `hncu : ∀ t ∈ V, t ≠ u → ¬ Collinear3 0 u t` 形进入 W1 体——
   内点非共线支（ρ^[i]u ≠ u 由 kchOrbitCycle 两两相异 + 点 ρ^[i]u ∈ V 供出）。
3. **`hnotcirc`（NC2 在飞）**：仅 W2——`ncHantiOfNotCircular_p35 hnotcirc hu (Ne.symm hu0) hdE`
   对原边 `({ρ^[i]u, ρ^[i+1]u} ∈ E)` 供 `nwNoWrapOfWindow_p35` 的 hanti（对角边不出现于原扇窗口）。
4. **根五（hfan/hv/hw/hwv/hsub）**：hfan 以 `.1 : LocalFan` 与 `.1.1 : FAN 0 V E` 供全部栈件；
   hw/hwv/hsub 本波未消费（W1/W2 陈述不含对角端点）——编排者合龙时按根签名透传即可。
5. **hcoreU/hcoreW（F2 在飞）**：本波（W1/W2）未消费——切片面窗形仅供 W3/W4（前沿件已按
   `frSplitResidueU/W_p35` 同形 `hcore : HS.face (a, ρa) = insert (b, a) {d | ∃ n < N, ...} ∧ ρ^[N] a = b ∧ ∀ n < N, ρ^[n] a ≠ b` 对接）。

## 4. 数学路线（编排者核过 HOL）

- **W1**：k = 轨道周期（`kchOrbitCycle_p35` 给 0 < p ∧ ρ^[p]u = u ∧ 两两相异 ∧ 像集 = V ∧
  V.ncard = p）；ρ^[p−1]u = ιu（前像唯一 `wRhoPreimEq_p35`：ω ιu = u 与 ρ(ρ^[p−1]u) = u 经
  InjOn 收口）；覆盖 = orbit = V + `kchPeriodMod_p35`；方位界 = `wSectorAt_p35`/`wDartSector_p35`
  （`sandwichTwoOfConvex_p35` = 闭楔合取支的两点收口，`azimInFan ≤ π` + `V ⊆ wedgeInFanGe`）；
  非共线 = `hncu`（内点）+ fan6（`kchDartNonColl_p35`，基 dart）；ePrime 二邻 =
  `wEEprimeTwo_p35`（{(u,ρu) 正向、(ιu,u) 反向两支 dart 落 FF}）。
- **W2**：`nwNoWrapOfWindow_p35`（hanti ← `ncHantiOfNotCircular_p35 hnotcirc`）+ `monoWindowNowrap_p35`。
- **W3/W4（前沿）**：见 §6。

## 5. 预算自报（2×）

- 调用：约 105 次 → 2× ≈ **210 次**（超 110 上限——诚实申报：whnf 心跳磨盘定位消耗了
  额外二分探针 10 轮，见 §6 卡点 (i)）。
- 墙钟：约 165 分钟 → 2× ≈ **5.5 小时**（同上，含 3 次与 lane_NL 探针互斥等待）。
- 探针轮次：14 轮（8 轮修错 + 1 轮诊断 + 1 轮边界 + 1 轮公理 + 3 轮切文件），全部单进程
  串行、nice 19、`-M 14000`，与 lane_NL 探针互斥等待（协议 ✓）。

## 6. 前沿（W3/W4，652 行草稿 `frontier_w3w4.lean`）

- `w3SliceBase_p35`：抽象 (a, b) 形——基 dart `(a, ρa)` 的切片窗口槽（c = b、k = N+1、
  ρ = 原轨道前缀；`EE_p3 a (ePrime …) = {ρa, b}` 经 wEEunionDiag 式两支排除；方位界 =
  W1 界限制到前缀，N < V.ncard 经 `kchPeriodMod` + hNmin）。剩余错误 ≈4 处
  （hN1/hN2 的 absurd-方向、hzab 分支 Or.inl/Or.inr、ιa-排除的 `0+1` numeral 归一）。
- `w3SliceDiag_p35`：对角 dart `(b, a)`（c = ιb = ρ^[N−1]a 前像唯一、walk = b ↦ a ↦ ρa ↦ … ↦ ιb；
  方位界 = W2 在 b 处单调 + `azimAddTriple_p35` 减法，θ_a = azim 0 b ρb a；逐 dart 界 =
  原扇凸性闭扇，i = 0 支 = `azimAxis_p35` 轴零、i = 1 支 = `azim_self`）。剩余错误 ≈6 处
  （hmN 的 `hma` beta-redex 需 `have hma'` 显式 β-化、hIbfv 的 `N−1+1` omega-桥、
  absurd 的 Ne 方向、hzm 分支 Or 方向）。
- `w4SlotUU/WU/UW/WW_p35`：四装配前提逐字形（`d ∈ fv` 支：基 dart 经 hcore 的 n = 0 项、
  对角 dart 经 insert）——纯包装，W3 双件闭合后一行装配。
