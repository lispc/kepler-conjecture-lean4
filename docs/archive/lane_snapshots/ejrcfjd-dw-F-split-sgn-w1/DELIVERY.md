# DELIVERY — lane `ejrcfjd-dw-F-split-sgn-w1`（Kepler Lean4，LA35 EJRCFJD，2026-10-28）

## 路线一句话

两件全闭（零 sorry、标准三）：
**hsgn** = 装配定理四支取向前提 `hsgnUU/hsgnWU/hsgnUW/hsgnWW` 经 KCHMAMG
产出面（`W4AsmKchSlot_p35`，轴显式）+ 窗口槽 + 面 `fst` 单射**真实导出**，
并在装配签名去 `hsgn`×4 的 `EJRCFJD_W4_ASSEMBLY_SGNFREE_p35` 处四处实例化
收口；**F** = split 槽 `W4RootSplitSlot_p35` 归约为逐 dart 的 sector-placement
残差 `hres`（全部面循环簿记闭掉），装配级消费形 =
`EJRCFJD_W4_ASSEMBLY_OF_RESIDUE_p35`（装配签名去 `hsgn`×4 去 `hsplitU/hsplitW`、
换双残差）。与 s0mirror 反例不冲突：反例的翻转 dart 第二坐标在环向「后方」，
不是面 dart；面 dart 处 succ 由面成员 + `fst` 单射锁定（`rhoNode1 = ε`-选择
落在既有 fv-succ 上）。

## 件清单（追加块 = 终态文件 6396–6775 行，纯追加 382 行）

| 件 | 行 | 可视性 | 状态 | 内容 |
|---|---|---|---|---|
| `W4_SGN_OF_KCH_p35` | :6425 | public | 闭 | **hsgn 槽导出件（参数化形）**：`(hkch : W4AsmKchSlot_p35 V E' fv e) (hVE : ⋃₀ E' ⊆ V) (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hvisit : InjOn Prod.fst fv) (hd : d ∈ fv) (hwin : W4AsmWindowSlot_p35 V E' fv d) : 0 < (e × d.1) ⬝ d.2`。链：`hq` 给 `azim 0 e d.1 (rhoNode1 fv d.1) < π`；ε-选择 + `hvisit` 定值 `rhoNode1 fv d.1 = d.2`；窗口轨道首步 `(d.1, ρ 1) ∈ fv`（`hr0`+`hstep`）+ `hvisit` 给 `d.2 = ρ 1 ∈ vPrime`（`hrV`）；`kchS0NeZeroOfPlane_p35` 排除 s0 = 0；`kchCrossDotSmulSin_p35` 渲染 s0 = c₁•sin(azim)（c₁ ≥ 0，由 hne0 排除 c₁ = 0）；sin ≠ 0 + azim ∈ [0, π) ⟹ azim ∈ (0, π) ⟹ sin > 0 ⟹ 三重积 > 0。 |
| `EJRCFJD_W4_ASSEMBLY_SGNFREE_p35` | :6503 | public | 闭 | **hsgn 四支实例化收口**：`EJRCFJD_W4_ASSEMBLY_p35` 签名逐字去 `hsgnUU/hsgnWU/hsgnUW/hsgnWW`，其余 9 参 + 槽位与结论面逐字；体内四支 `have hsgnXX : 0 < (eX × dXX.1) ⬝ dXX.2 := W4_SGN_OF_KCH_p35 …`（U 面两只对 `eU`，W 面两只对 `eW`；`hsubU/hsubW` 由 `fvSubsetDarts_p35` 现场供出，`hVE/hVEW` 由 `hfanAug.1`），再拼 `EJRCFJD_W4_ASSEMBLY_p35`。 |
| `w4fFacePred_p35` | :6567 | private | 闭 | **面 ff-前驱存在**：`ff` 面上单射（`hHS.2.2.2` + `HS.faceMap.injective`）+ 面有限（`fvFinite_p35`）+ `fvStep_p35` MapsTo ⟹ 面上满射（`InjOn.ncard_image` + `Set.eq_of_subset_of_ncard_le` 计数惯用语）。 |
| `w4fEESliceTwo_p35` | :6590 | private | 闭 | **切片面 dart 首端两元邻居形**：`∀ p ∈ face, ∃ c ≠ p.2, EE_p3 p.1 (ePrime) = {p.2, c}`。前驱 dart（上件）经 `faceCycleParam` 步进/两元合取（`hparam.2.2.1/2.2.2`），出边唯一由 `hvisit`、入边唯一由 ff 单射（`FACE_CYCLE_PARAM_p35` 合取 3 的转置）；`sliceEE_char_p35` 展开。 |
| `W4_SPLIT_RED_p35` | :6636 | public | 闭 | **F 槽归约件**：`(hparam : faceCycleParam_p35 V E' (HS.face d)) (hvisit) (hres) : W4RootSplitSlot_p35 V E E' FF (HS.face d) dU dW`。闭掉：上件两元形 + 原/增广载体在非对角点的邻居一致 `EE_p3 p.1 (E∪{{v,w}}) = EE_p3 p.1 E`（`{p.1,z} = {v, w}` 需 `p.1 ∈ {v,w}`，纯集合计算）。**残差 `hres`** = `∀ p ∈ face, p = dU ∨ p = dW ∨ p ∈ FF ∧ p.1 ∉ {v, w} ∧ EE_p3 p.1 (ePrime_p3 E' face) = EE_p3 p.1 (E ∪ {{v, w}})`——每支非对角 dart 是原扇真 dart、首端避开对角端点、切片邻居集 = 增广载体邻居集，即 W3a sector-placement 的根级供出（逐 dart 形，照实承入，不得伪闭）。 |
| `EJRCFJD_W4_ASSEMBLY_OF_RESIDUE_p35` | :6681 | public | 闭 | **F 槽装配级消费形**：装配签名去 `hsgn`×4（内部供出）去 `hsplitU/hsplitW`，换双残差 `hresU/hresW`（`{w,v}` 换序对称形）；体内 `hparamU/hparamW := FACE_CYCLE_PARAM_p35 …`（`hgraph := hfanAug.2.1`、`hdWw` 换序桥）⟹ `W4_SPLIT_RED_p35` 重建双 split 槽 ⟹ 拼 `EJRCFJD_W4_ASSEMBLY_p35`。 |

## axioms 实测（最终探针 `probe.log` 末尾，EXIT=0）

```
'Kepler.Text.W4_SGN_OF_KCH_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.EJRCFJD_W4_ASSEMBLY_SGNFREE_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35Sfx31u.0.Kepler.Text.w4fFacePred_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35Sfx31u.0.Kepler.Text.w4fEESliceTwo_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.W4_SPLIT_RED_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.EJRCFJD_W4_ASSEMBLY_OF_RESIDUE_p35' depends on axioms: [propext, choice, Quot.sound]
```

零 sorryAx、零新 sorry（文件 `^\s*sorry\s*$` 计数 = 0，基底本就 0）。

## 各件实际消费的接口前提（诚实口径）

- **hsgn 件**（`W4_SGN_OF_KCH_p35`）：
  - `hkch`（缺口 D 槽的去 ∃e 形）：用 `hsubA`（vPrime ⊆ A）、`heperpA`
    （∀ x ∈ A, e ⬝ x = 0）、`hcy`（cyclicSet）、`hq`（azimCycle = rhoNode1 ∧
    azim < π）四个合取支；`hint`/A 的三点非退化支未用。
  - `hwin`（窗口束去 hnowrap 槽）：用 `hk2`（2 ≤ k）、`hr0`（ρ 0 = p.1）、
    `hv0`（p.1 ≠ 0）、`hb`（¬ Collinear3 0 p.1 p.2）、`hrV`（ρ j ∈ vPrime）、
    `hstep`（步 dart 落面）六个合取支。
  - `hvisit`（缺口 B 槽 `hvisitU/hvisitW`）：**必需**——`rhoNode1` 是
    ε-选择，无单射不定值；`d.2 ∈ vPrime` 同经它从轨道首步送入。
  - `hVE`（= 装配体内 `hfanAug.1`）+ `hsub`（= 装配体内
    `fvSubsetDarts_p35 HS hHS hdV`，非新缺口）。
  - 栈内消费件：`kchS0NeZeroOfPlane_p35`、`kchCyclicDotSelfPos_p35`、
    `kchNotCollinear3_of_cyclicSet_p35`、`kchCrossDotSmulSin_p35`、
    `kchCoeZero_p35`、`dartsOfHyp_ends_V_p35`、`azim_nonneg`、
    `Classical.epsilon_spec`、`rhoNode1`（ε-定义）。任务简报提示的
    `kchSinAzimCrossSign_p35`（负向桥）未直接消费——改用更强的
    `kchCrossDotSmulSin_p35` 正向渲染 + `kchS0NeZeroOfPlane_p35` 排零。
- **F 件**（`W4_SPLIT_RED_p35`）：`HS/hHS/hd`（面轨道 kit：`fvStep_p35`/
  `fvSubsetDarts_p35`/`fvFinite_p35`/`HS.faceMap.injective`，全部同文件
  private 在栈）、`hparam`（装配体内 `FACE_CYCLE_PARAM_p35 hgraph HS hHS
  hdV hstepU hvisitU`，`hgraph := hfanAug.2.1`——即缺口 B 双槽 + 增广
  FAN 分量的现场组合，非新缺口）、`hvisit`（缺口 B 槽）、`sliceEE_char_p35`、
  `InjOn.ncard_image`、`Set.eq_of_subset_of_ncard_le`。`SLICE_DARTS_COVER_p35`
  未直接消费（其轨道覆盖内容经前驱满射件更直接拿到）。

## 实测

- 全文件 error：**0**（`grep -c error` = 0）；新块（行 ≥ 6396）零新
  warning（全部 warning 位于基底线 ≤ 6152）。
- 墙钟：终态探针 **10.02 s**（单进程，`-M 12000`，nice 19）。
- 探针调用：全文件串行探针 **5 次**（10 s 量级/次；r1 初版 9 错、r2 修
  `lt_or_eq_of_le` 方向/投影深度/多余实参、r3 修 `hpq` 传递方向 +
  `Set.mem_insert_self` 名、r4 清零、r5 终态留档）。系统口径自报按 2×
  估算：10 次探针 / 约 2 分钟编译墙钟，远低于 110 调用 / 2h 硬上限。
- 纯追加：`diff -u ORIG lane` = **382 增 / 0 删**；`head -6393` 与基底
  逐字节相同（PREFIX-IDENTICAL）；基底本体零触碰。
- kit 四连自验：`patch -p0` 应用后与终态 `cmp` IDENTICAL、reverse 后与
  基底 `cmp` IDENTICAL。

## 诚实剩余（F 槽的唯一残差，逐字）

`W4_SPLIT_RED_p35` 的 `hres`（双面，w 面以 `{w, v}` 换序）：

```lean
∀ p ∈ HS.face (v, rhoNode1 FF v), p = dU ∨ p = dW ∨
  p ∈ FF ∧ p.1 ∉ ({v, w} : Set V3) ∧
    EE_p3 p.1 (ePrime_p3 (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)))
      = EE_p3 p.1 (E ∪ {{v, w}})
```

即 w4splice §5 缺口 F 的「sector-placement 根级供出」的最小逐 dart 形：
非对角 dart 是原扇真 dart、首端避开对角端点、切片/增广载体邻居一致。
残差为真时的消费即 `EJRCFJD_W4_ASSEMBLY_OF_RESIDUE_p35`；split 槽逐字形
的消费即 `EJRCFJD_W4_ASSEMBLY_SGNFREE_p35`（或原装配 + `hsgn`×4）。
hsgn 无剩余：四支已从 KCHMAMG 产出面真实导出并收口。

## 硬约束自检

- 主仓 tracked 零改动 ✓（只写 `$S` 与 `/tmp/la35split/lane_F/`；未触
  `lean/.lake/`、`LA35Pre.*`、`LA35Sfx31u.ORIG.lean`、其他 `lane_*`）。
- 零 `lake` 子命令 ✓；探针单进程串行 ✓（5 次）。
- 既有件一字不改 ✓（diff 0 删 + 前缀逐字节相同）；新件零 sorry/admit/
  native_decide ✓；禁 `open Classical` ✓（未新增 open；文件头既有
  `open Classical` 为基底原样）；未新增 `set_option`（文件头既有
  `maxHeartbeats 5000000` 为基底原样，本块未触发心跳上限）。
- ascription 纪律 ✓：四支 `hsgnXX` 的 `have` 类型逐字照抄装配槽形；
  隐参 dart 由窗口槽定位，装配拼合未需 `(dU := …)` 钉死。

## 文件

- `kit-dw-F.diff` — 纯追加 diff（388 行；单 hunk，382 增 / 0 删）。
- `LA35Sfx31u.lean` — 终态副本（6,775 行 = 基底 6,393 + 追加 382）。
- `probe.log` — 最终探针日志（0 error，6 条 axioms 实测行，`10.02 real`）。
