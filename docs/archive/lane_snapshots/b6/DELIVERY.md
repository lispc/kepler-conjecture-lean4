# B6 DDZUPHJ 支撑链 — 交付报告

日期: 2026-10-22 (热克隆 /tmp/p4b6, 源 = 主仓 HEAD 43ff7e91)
车道: AJRIPQN B6 | 只改 PA5/PA9/PA12 (+快照); 零新增 sorry / 零新 axiom / 无 native_decide。

## 0. 结论

四件全部填实（陈述逐字冻结，diff 中仅 `:= sorry` → `:= by` 与证明体/文档注释变化）。
Probe: 全部 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`。
构建链 PA5 → PA9 → PA12 → PA17 → PackingConcl 全绿。

最终 md5（主仓 lean/Kepler/Text/）:
- PackingAuto5.lean   690b8030b34bf285fae3bcc8425da7c4  (2305 → 2489 行)
- PackingAuto9.lean   c324a809df9cf2ad12b8bfc638e2e6df  (397 → 996 行)
- PackingAuto12.lean  29dded8a2f33dfab6f9d34102a1293a9  (2947 → 2960 行)

## 1. 逐件陈述对照（文件内实际签名，均已 #check 复核）

1) PackingAuto5.lean:318
```
theorem CONVEX_HULL_EQ_EQ_SET_EQ (s t : Set V3) (hs : ¬ affineDependent s)
    (ht : ¬ affineDependent t) : (convexHull ℝ s = convexHull ℝ t ↔ s = t)
```
2) PackingAuto9.lean:592
```
theorem NJIUTIU (V : Set V3) (ul vl : List V3) (hs : saturated V) (hP : Packing V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl) (hrogers : rogers V ul = rogers V vl)
    (hdim : affDim (rogers V ul) = 3) :
    ∀ i : ℕ, i ≤ 3 → omegaListN V ul i = omegaListN V vl i
```
3) PackingAuto9.lean:755
```
theorem TEZFFSK (V : Set V3) (ul vl : List V3) (k : ℕ) (hs : saturated V)
    (hP : Packing V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hrogers : rogers V ul = rogers V vl) (hdim : affDim (rogers V ul) = 3)
    (hk : k ≤ 3) (hlt : hl (truncateSimplex k ul) < Real.sqrt 2) :
    truncateSimplex k ul = truncateSimplex k vl
```
4) PackingAuto12.lean:879
```
theorem ROGERS_INTER_V_LEMMA (V : Set V3) (ul : List V3) (v : V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul)
    (_hv : v ∈ V) (_hr : rogers V ul v) : v = hdV ul
```
（binder 名保持原样 `_hs/_hp/_hb/_hv/_hr`，证明体内部可用这些名字。）

## 2. 证明路线

### CONVEX_HULL_EQ_EQ_SET_EQ (PA5)
HOL 用 `EXTREME_POINT_OF_CONVEX_HULL_AFFINE_INDEPENDENT`。Mathlib 的
`AffineIndependent.convexIndependent` 桥仍是 TODO（Analysis/Convex/Independent.lean:36），
故自建私件：
- `p5_mem_convexHull_set_iff`: conv 的凸组合按子类型 `↥s` 重索引；
- `p5_convex_coeff_unique`: 仿射独立集合的凸坐标唯一（`Finset.affineCombination` +
  `AffineIndependent.affineCombination_eq_iff_eq`）；
- `p5_convex_convexHull_sdiff_singleton`: `x ∈ s` 时 `convexHull s \ {x}` 凸
  （线段若过 x 则 x 的坐标为 1，推出端点 = x）；
- `p5_mem_extremePoints_of_affineIndependent`: `x` 是 `conv s` 的极点。
主证：`conv s = conv t` 时 `x ∈ s` 是 `conv t` 的极点，而
`extremePoints_convexHull_subset` 给极点属于 `t`；双向包含即得 `s = t`。

### ROGERS_INTER_V_LEMMA (PA12)
`BARV_3_EXPLICIT` 得 `ul = [u0,u1,u2,u3]`，`u0 = hdV ul`；
`BARV_IMP_u0_IN_V` 给 `u0 ∈ V`；`GLTVHUM_concl` 的 `→` 方向以 `ul` 自身为见证
（`truncateSimplex 0 ul = [u0]`）把 `rogers V ul ⊆ voronoiClosed V u0`；
`v ∈ V` 代入 Voronoi 不等式得 `dist v u0 ≤ dist v v = 0`，故 `v = u0`。

### NJIUTIU (PA9)
PA9 不能 import PA12（PA12 imports PA10/PA11，且 PA13 才需要 PA9；反向成环），
因此 `ROGERS_EXPLICIT` / `ROGERS_INTER_V_LEMMA` 在 PA9 内私件复刻（`p9_` 前缀）：
- `p9_rogers_explicit`（~30 行集合重写）；`p9_rogersInV_of_gltvhum`（GLTVHUM 路线）；
- `p9_vertex_set_eq`: 两个 4 点顶点集 `W = {HD, ω1, ω2, ω3}` 相等
  （`p9_rogers_aff_ind` 给仿射独立 + `CONVEX_HULL_EQ_EQ_SET_EQ`）；
- `p9_hd_eq`: `HD ul = HD vl`（`HD ul ∈ rogers V ul` 且 `HD ul ∈ V`，用 ROGERS_INTER 路线）；
- `p9_omega_descent_step`: 一般步。给定 `W` 与 `ω_0..ω_i` 相等，
  令 `P_u = conv (W \ {ω_j ul | j ≤ i})`、`P_v` 同理，prefix 集合相等 ⇒ `P_u = P_v`；
  `P_u ⊆ voronoiList V (truncateSimplex (i+1) ul)`（`ω_{i+1..3}` 的胞套嵌 + 凸性），
  `ω_{i+1} ∈ P_u` 且 `∈` 胞；`CLOSEST_POINT_SUBSET_lemma` 把胞上的最近点提升为
  `P_u` 上的最近点，再用 `omegaListN` 的定义 `rfl` + `ω_i` 相等收口。
  `p9_voronoiList_truncate_mono` 提供胞套嵌。
- i=0 由 `p9_hd_eq`；i=1,2,3 依次调用一般步。

### TEZFFSK (PA9)
- `hl (truncateSimplex k vl) < √2`：对 `zl = truncateSimplex k vl` 用 `WAUFCHE1`
  得 `hl zl ≤ dist (ω_k vl) (HD vl)`；由 `NJIUTIU` 与 `HD` 相等换成 ul 侧，
  再用 `WAUFCHE2`（在 `wl = truncateSimplex k ul` 上，需 `hlt`）把
  `dist (ω_k ul) (HD ul)` 换成 `hl wl`；`linarith`。
- 小性下传：`HL_DECREASE` + `TRUNCATE_TRUNCATE_SIMPLEX`（ul/vl 各一份）。
- 顶点识别 `u_{i+1} = v_{i+1}`：`XYOFCGX` 严格间隙 + 显式外心
  （`p9_omega1/2_circumcenter`，k=3 用 PA8 `OMEGA_LIST_3_EXPLICIT`）+
  `OAPVION2` 把两侧距离同时写成 `radV`；反设不等则 `radV > radV`。
  `vl` 点两两互异由 `BARV_IMP_LENGTH_EQ_CARD` + ncard 坍缩私件
  (`p9_ncard2_ne/3_ne/4_ne`)。
- `interval_cases k` (0..3) 用 `TRUNCATE_SIMPLEX_EXPLICIT_0..3` 收口。

## 3. Build（单发串行，无 -j/-K）

| 模块 | jobs | 墙钟 | 结果 |
|---|---|---|---|
| Kepler.Text.PackingAuto5 | 8689 | 32.1s | green |
| Kepler.Text.PackingAuto9 | 8693 | 30.2s (首次；修 1 处调用名后增量 7.4s) | green |
| Kepler.Text.PackingAuto12 | 8695 | 41.0s | green |
| Kepler.Text.PackingAuto17 | 8698 | 13.6s | green |
| Kepler.Text.PackingConcl | 8715 | 168.5s (2:48.5) | green |

日志: `~/c17_backup/lane_snapshots/b6/build/build.log`（最终复跑，全 up-to-date）。
内存始终低于 50%（未触发停止条件）。

## 4. 探针（最终态）

```
'Kepler.Text.CONVEX_HULL_EQ_EQ_SET_EQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.NJIUTIU' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TEZFFSK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ROGERS_INTER_V_LEMMA' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 5. 新雷区 #280–#295

- **#280** PA9 不能 import PA12（PA12 不 import PA9，但 PA13 依赖两者；B7 才在 PA13 加
  `import Kepler.Text.PackingAuto9`）。故 PA9 内必须私件复刻 `ROGERS_EXPLICIT` /
  `ROGERS_INTER_V_LEMMA`（`p9_rogers_explicit`/`p9_rogersInV_of_gltvhum`）。
- **#281** NJIUTIU 的 closest-point descent 必须用共享顶点集 `W`（`W \ prefix`），
  不能分别写 `{ω1,ω2,ω3} ul` / `{ω1,ω2,ω3} vl`；后者在 i=1 步需要 ω2/ω3 的相等（尚未证）。
- **#282** `TRUNCATE_SIMPLEX_EXPLICIT_0` 是 4 重合取：[u0] / [u0,u1] / [u0,u1,u2] /
  [u0,u1,u2,u3]；4 点列表取 `.2.2.2`（不是 `.1`）。
- **#283** NJIUTIU 的 i=0 不能 `rfl`：`omegaListN _ ul 0 = omegaListN _ vl 0` 需要
  `HD ul = HD vl`（`p9_hd_eq`），`rfl` 只在同一个 list 上成立。
- **#284** `convexHull ℝ s \ {x}` 的凸性没有现成 Mathlib 引理；需要凸坐标唯一性。
  `AffineIndependent.convexIndependent` 仍是 Mathlib TODO（Convex/Independent.lean:36）。
- **#285** `↥s` 没有自动 `Fintype`；`p5_mem_convexHull_set_iff`/唯一性引理必须带
  `[Fintype ↥s]`，在主定理里由 `finite_set_of_fin_dim_affineIndependent` + `.fintype` 提供。
- **#286** `Nat.card ↥s` 与 `s.ncard` 是 defeq，但 `norm_num`/`simp` 会把它改写为
  `s.card`（不再 defeq）→ ncard 目标上不要用 norm_num，直接 `exact h`。
- **#287** 由 `AffineIndependent.injective` 不能得到列表点两两互异（单点集仿射独立）；
  必须用 `BARV_IMP_LENGTH_EQ_CARD` 的基数 2/3/4 + ncard 坍缩。
- **#288** `TRUNCATE_SIMPLEX_BARV V r k zl hbar hr` 的第 6 参数是 `r ≤ k`（这里 `k=3`），
  不是 `r ≤ 清单目标级别`；传错会报 "expected 1 ≤ 3" 一类错误。
- **#289** TEZFFSK 只有 `hl (truncateSimplex k ul) < √2`；`WAUFCHE2` 不能直接用在全表上。
  正确转移：`WAUFCHE1` on trunc k vl → 换 ω_k/HD → `WAUFCHE2` on trunc k ul。
- **#290** `HL_DECREASE` 的 `hb : barV V k ul` 与 `hik : i ≤ k` 必须配对；对 vl 的
  下传需 `TRUNCATE_TRUNCATE_SIMPLEX vl i k hik (hvl.1)`，长度从完整列表取。
- **#291** 对 `BARV_3_EXPLICIT` 的等式做 `subst` 会消去列表变量，后续所有
  `ul`/`vl` 引用都必须换成字面列表（`[u0,u1,u2,u3]`），不能再 `rw [hul4]`。
- **#292** `Set.ncard_eq_three/four.mp` 给出的互异元组不直接对应原变量顺序；
  用“相等则集合坍缩为 3 元集 ⇒ ncard ≤ 3”的坍缩引理更稳。
- **#293** `GLTVHUM_concl` 已在 PA2 真证；ROGERS_INTER 只需 `.2` 方向并以本 list 为见证，
  不必先证 `rogers ⊆ voronoiClosed` 的独立包含。
- **#294** 保持 `ROGERS_INTER_V_LEMMA` 的 `_hs/_hp/...` binder 名可逐字冻结语句；
  Lean 允许在证明体内引用下划线开头的 binder。
- **#295** PA5 的 `trunc_init_len` 是 private，PA9 拿不到；用公开的
  `TRUNCATE_SIMPLEX_INITIAL_SUBLIST` + `LENGTH_TRUNCATE_SIMPLEX`。

## 6. B7 DDZUPHJ 交接

现状: `Kepler/Text/PackingAuto13.lean:849` `theorem DDZUPHJ ... := sorry`（k ≤ 4，
`mcell k V ul = mcell k V vl`，`hne : mcell k V ul ≠ ∅`）。PA17:851
`p17_ajripqn_of_tailfix` 直接消费它，填实后移除该簇的一个 sorryAx。

起步:
1. PA13 顶部（import PA8 之后）加 `import Kepler.Text.PackingAuto9`；PA13 已 import PA12，
   故 B6 四件全部在册（ROGERS_INTER_V_LEMMA 用 PA12 真件，不必私件）。
2. 可用载体：TEZFFSK/NJIUTIU/ROGERS_INTER_V_LEMMA（本车道）、`MCELL_EXPLICIT` PA12:623、
   `WAUFCHE1/2` PA7:2431/2460、`HD_TRUNCATE_SIMPLEX` PA5、`OMEGA_LIST_LEMMA` PA5、
   `BARV_IMP_LENGTH_EQ_CARD` PA7、`TRUNCATE_SIMPLEX_EXPLICIT_1/2/3`、
   `RCONE_GT_EQ_EMPTY_LEMMA` PA13:387（已证）。
3. 案例计划（见 scout §B7）：
   - k=4：非空给 `hl ul < √2`；TEZFFSK k=3 得 `trunc 3 ul = trunc 3 vl`，
     `TRUNCATE_SIMPLEX_REFL 3`（需 `ul.length = 4`，来自 `hb1.1`）得 `ul = vl`，
     两边 mcell4 相同。
   - k=3/2/1：非空给 `hl (trunc (k-1)) < √2` 与 `√2 ≤ hl ul` 一侧；NJIUTIU 给 ω 链相等，
     TEZFFSK 给 `trunc (k-1)` 相等，WAUFCHE1/2 给 `mxi` 相等；k=1 另需
     `ROGERS_INTER_V_LEMMA` 的 `HD ul = HD vl` + `RCONE_GT_EQ_EMPTY_LEMMA` 收 rcone 因子；
     k=2 用 `BARV_IMP_LENGTH_EQ_CARD` 从共享 truncation 得 `{u0,u1} = {v0,v1}`。
   - k=0：`mcell0 = rogers \ ball HD (hl ul)`；rogers 相同 + `HD` 相同 + `hl` 相同
     （`hl` 相等由 rogers 相同 + `ROGERS_EXPLICIT` 的顶点集相等推出）。
   - `interval_cases k` 覆盖 0..4，注意 k≥4 的 dispatch（`mcell k = mcell4`）。
4. 建议私件：`ddzuphj_k4/k3/k2/k1/k0`（scout 建议），子批 B7a(k4+k0)、B7b(k3+k2)、B7c(k1)。

## 7. 快照

`~/c17_backup/lane_snapshots/b6/`:
- PROGRESS.md, DELIVERY.md
- PackingAuto5.lean.b6a1, PackingAuto9.lean.b6ab, PackingAuto12.lean.b6c
- build/build.log

## 8. 残余风险

- 主仓当前 HEAD = `28bc7bb9`（热克隆源为 `43ff7e91`）。三个目标文件的起始 md5 与任务给定
  基线完全一致（8049…/885c…/4674…），故内容对齐；但主仓其它模块可能已被并行车道推进。
  本次遵守“只改三个文件/不在主仓构建”，**合入前需在主仓重跑
  PA5 → PA9 → PA12 → PA17 → PackingConcl**。
- PA9 内 NJIUTIU/TEZFFSK 之外仍有若干预存 sorry（EMNWUUS 之外的其它模块），本车道未触碰。
- PackingConcl 中其它 `*_discharged` 的 sorryAx 为预存债务，非本车道引入。
- B7 DDZUPHJ（PA13:849）仍 sorry；PA17:851 `p17_ajripqn_of_tailfix` 仍经它引入 sorryAx，
  待 B7 填实后消除。
