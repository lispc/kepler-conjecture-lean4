# DELIVERY — wave C-W4（B 支第一波，W4a）：u 侧 flat-run 与 telescope

- 车道：`nkezbfc-scout`（stepB 指定车道，W4 批）；主仓 HEAD `05dceacf`；
  **主仓零改动**（`git status --porcelain` 空），只交 patch。
- 产物（本目录）：
  - 源文件：`LocalFanStepBW4.lean`（lane 工作副本 `/tmp/nkezbfc-w4/Kepler/Text/`）
  - Patch：`patch_w4.diff`（新增 `lean/Kepler/Text/LocalFanStepBW4.lean`；
    `git apply --check` OK；空树应用与 lane 源文件逐字节相同）
  - 日志：`logs/w4_final.log`（最终岛编译 + 内嵌 `#check`/`#print axioms`）

## 1. 件数 / 行数 / axioms

| 项 | 值 |
|---|---|
| 文件 | 1 个（新文件；未写入主仓） |
| 行数 | **137**（≤450；W4a 边界，见 §4） |
| 公开定理 | **2** |
| 探针 | 内嵌 `#check` + `#print axioms` 各 2 条 |

```
'Kepler.Text.pW4_flat_run'    depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pW4_telescope_u' depends on axioms: [propext, Classical.choice, Quot.sound]
```

两件均**标准三**。

## 2. 逐字陈述

```
@Kepler.Text.pW4_flat_run :
  convexLocalFan_p2 V E FF → generic_p2 V E → v ∈ V →
  V.ncard = k → (∀ i, (rhoNode1_p2 FF)^[i] v = vv i) →
  (∀ i, azim 0 v (vv 1) (vv i) = bta i) →
  i < k → 0 < i → bta i = 0 →
    vv i ∈ affGt {0, v} {rhoNode1_p2 FF v} ∧
      ∀ n, 0 < n → n ≤ i → vv n ∈ affGt {0, v} {rhoNode1_p2 FF v}

@Kepler.Text.pW4_telescope_u :
  convexLocalFan_p2 V E FF → v ∈ V →
  (∀ n, (rhoNode1_p2 FF)^[n] v = vv n) →
  (hstep : ∀ n, 0 < n → n + 1 ≤ i → vv n ∈ affGt {0} {v, vv (n + 1)}) →
    ∀ j < i, ∀ z,
      z ∈ affGe {0} {v, vv (j + 1)} ↔ ∃ j1 ≤ j, z ∈ affGe {0} {vv j1, vv (j1 + 1)}
```

## 3. 路线

1. `pW4_flat_run`：`EGHNAVX`（LA14:6965，标准三）第 4 合取在 `i` 处的前件
   `bta i = 0 ∧ i < k` ⇒ 集合包含 `{z | ∃n, 0<n ∧ n≤i ∧ vv n = z} ⊆ affGt {0,v}{vv 1}`
   （HOL:2063-2079）；`vv 1 = ρv`（`hiter`）⇒ `u = vv i ∈ affGt {0,v}{ρv}`。
2. `pW4_telescope_u`：对 `j` 归纳。基 `j=0`：`affGe{0}{v,vv1} ↔ (j1=0)`。
   步：`affGe{0}{v,vv(j+2)} = affGe{0}{v,vv(j+1)} ∪ affGe{0}{vv(j+1),vv(j+2)}`
   用 `AFF_GE_EQ_AFF_GE_UNION_p9`（LA9:3001，标准三；`h4` 是**锥形**
   `vv(j+1) ∈ affGt {0}{v, vv(j+2)}`，不是半平面形——这是本波的一个接口要点），
   再用 IH 与 `j1 ≤ j+1 ⇔ j1 ≤ j ∨ j1 = j+1` 的 omega 拆分。
   **`hstep` 作为显式几何前提接收**（锥形 flat 平面推理，HOL:2184-2242）。
3. 两件都不依赖 W7；`hstep` 的推导与 dart 级包含留 W4b。

## 4. W4a / W4b 边界

- **本件（W4a）**：flat-run 集合包含 + `u ∈ affGt{0,v}{ρv}` + telescope 归纳
  （HOL 2049-2163 的可复部分）。
- **W4b（下一步）**：
  (a) **`hstep` 的推导**（HOL 2184-2242）：flat 平面内的 `ρg ∈ affGe{0,v}{g}` +
      `decomposition_planar_by_angle_fan` + `AZIM_EQ` ⇒ `vv n ∈ affGt {0}{v, vv(n+1)}`；
      估 60-100。
  (b) **dart 级包含**（HOL 2194-2270）：u 侧 dart `g` 的
      `affGt {0,v}{g} ⊆ affGe {0}{v, vv(j+1)}` 与 `ρg` 的包含；估 80-140。
- 若 W4b 合计 >450，拆 W4b-i（hstep）/ W4b-ii（dart 级）。

## 5. W6 预检（按指示先核再写；本波顺手核了）

| 件 | 结论 |
|---|---|
| `MEASURABLE_BALL_AFF_GT` | **无公开同名件**；`Geom/SolidAngle.lean:55` 有 **private** `nullMeasurableSet_ball_inter_affGt`（3 行：`(convex_ball).inter (convex_affGt)` 的 `nullMeasurableSet`）。W6 现场重证即可（≤5 行，无阻塞）。 |
| `NOT_COPLANAR_NOT_COLLINEAR` | **无公开同名件**；`PackingAuto22.lean:11489` 有 **private** `p22_notCollinear3_of_notCoplanar`（~25 行，`Collinear3` 消去 + `Coplanar.subset`）。W6 本地重证（~25 行）。 |
| `VOLUME_SOLID_TRIANGLE` | **公开** `Kepler.Geom.volume_solid_triangle`（SolidAngle:870，标准三，W3 预检已核）。 |

⇒ **W6 的两个「缺口」都是 5-25 行的本地重证，不是阻断项**；W6 开工不需要新上游件。

## 6. 闸门自查

- 禁词（code lines，块注释/行注释已剥）：`sorry`/`admit`/`native_decide` **NONE**；
  `axiom` 声明 **NONE**。
- comment depth：**max=1 final=0**。
- 主仓 tracked 零改动；新文件未写入主仓（只交 patch）。
- 池并发：编译前 `ps` 显示 **3** 个 `bin/lean`（其它车道在编译；本车道单文件、AGENTS §3
  全池上限 3 未超）；最终编译 RC=0、0 error / 0 warning。
- import 面：`import Kepler.Text.LocalFanStepBW3c`（传递 BW3bII/…/LA14），无直接 LA7 import。
- patch：`git apply --check` OK；空树应用后与 lane 源文件逐字节相同。

## 7. 账本与后续

- B 支进度：W4a 已交（flat-run + telescope 归纳）；**W4b** = hstep 推导 + dart 级
  （180-240，见 §4）；**W5a** = HOL H 段 2271-2405（w 侧前半，165-275）；
  **W5b** = I 段 2406-2498（120-220）；**W6** = J+K 2499-2614（150-250，含
  上面两条本地重证）。
- W5a 可直接消费本件的 `pW4_telescope_u` 形（u/w 对称，w 侧 telescope 只需把
  `vv j1` 换成 `vv (k-j1-1)` 的镜像归纳；`AFF_GE_EQ_AFF_GE_UNION_p9` 同一件）。
