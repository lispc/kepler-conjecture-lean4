# la14-zlz-scout-w1 交付（只读侦察）

基：`~/repos/kepler-conjecture-lean4/lean`。侦察期间 SF-99 已由并发车道落库（`fe6ec9c2`，2026-11-05，`LocalAuto1.lean:129` / `LocalAuto2.lean:300` 已是 `Ioo`；LA14 `zlz_azim_p14:3914` 已一行转调 `w9_zlz_azim_strict`；LA14 own-sorry 6→5）。落库后已复核：本交付引用的 LA14 行号（3914/4322/4756/5456/5482/5497/6622 等）**未漂移**。主仓零写入；XIV 车道后续落库仍会漂移，施工时一律重新 grep。

---

## 一句话结论

LA14 当前 own-sorry 实测 **5**（`XIV_DEFORMATION_p14:4322`、`XIV_ECAU_p14:4756`、`XIV_ECAU_BACK_p14:5456`、`zlz_wedge_boundary_p14:5482`、`ZLZTHIC_p14:5497`；另有 3 处 `sorry` 字样在注释：`:18`、`:53`、`:2597`，不计）。`ZLZTHIC_p14` 是 **10–18 行纯装配**（低风险），其三个喂点 `zlz_generic_p14` / `zlz_wedge_skolem_p14` / `zlz_azim_p14` 与总装件 `zlz_reduction_p14` **全部已闭**，窗口 min 完全封在 `zlz_reduction` 内部，capstone 无需改字。`zlz_wedge_boundary_p14` 预计 **600–850 行（中枢约 700）**，风险 **HIGH**：它的三个巨人依赖里 `EGHNAVX`（LA14:6622）、`zlz_wedge_refl/open`（:4165/:4210）已闭，但 **`XIV_ECAU_p14` 与 `XIV_ECAU_BACK_p14` 仍是 own-sorry，且是 boundary 的直接消费件**（HOL `ZLZTHIC.hl:3370` / `:3582`）——历史交付“XIV_* 不在 boundary 直接依赖里”的说法需要修正。因此**硬装配序**必须是：SF-99 → XIV_DEFORMATION（1 行）→ XIV_ECAU → XIV_ECAU_BACK → boundary → ZLZTHIC。boundary 另缺 **`WEDGE_GE_WEDGE`**：它已移植为 `PackingAuto24.wedgeGeWedge`（PA24:196，标准三），但 **不在 LA14 现有 import 面**；建议本地私证 15–20 行，不新增 import。

---

## 0. 目标与 HOL 锚

| Lean | 当前行 | HOL | HOL 行数 |
|---|---|---|---|
| `zlz_wedge_boundary_p14` | 5482（`sorry` 5491） | `scripts/local/ZLZTHIC.hl:3130–3739` | 610（历史称 612，含 docket 3130–3741） |
| `ZLZTHIC_p14` | 5497（`sorry` 5508） | `scripts/local/ZLZTHIC.hl:3742–3776` | 35 |

`zlz_wedge_boundary_p14` 冻结陈述（逐字）：`h1 ConvexLocalFan` / `h2 Generic` / `h3 Deformation` / `h4`（π 顶点处变形内角 ≤ π）⇒ `∀ x v, ∃ e3, (x ∈ FF ∧ v ∈ V) → 0 < e3 ∧ ∀ t, -e3 < t ∧ t < e3 → f v t ∈ wedgeInFanGe (f x.1 t, f x.2 t) ((fun s => (fun v => f v t) '' s) '' E)`。
`ZLZTHIC_p14` 同前四前提 ⇒ `∃ ε > 0, ∀ |t| < ε, ConvexLocalFan (f '' V) ((f '' ·) '' E) ((f·,f·) '' FF) ∧ Generic (f '' V) ((f '' ·) '' E)`；与 `LocalConcl.ZLZTHIC_discharged`（LocalConcl:2196–2212）逐字同型。

---

## 1. 依赖图（含硬时序）

```
w17_xiv_deformation_strict (LA14:4628, 已闭, std3)
        │ 1 行转调（ha/hb = h3.1.1 / h3.1.2, SF-99 后）
        ▼
XIV_DEFORMATION_p14 (4322, sorry) ──► XIV_ECAU_p14 (4756, sorry) ─┐
        │                       └──► XIV_ECAU_BACK_p14 (5456, sorry) ─┤
        │                                                              │
EGHNAVX (6622, 已闭) ─────────────────────────────┐                    │
zlz_wedge_refl_p14 (4165) / zlz_wedge_open_p14 (4210, 已闭) ─┤          │
zlz_azim_p14 (3914, 已闭 via w9:3811 + SF-99) ─────┤          │          │
KOMWBWC (LA5:3054) + XRECQNS_UPDATE_p37 (LA37:3372) ┤          │          │
w5cA7 kit (LA14:804–960) / WEDGE_IN_FAN_RHOND_IVS_RHOND (LA6:3479)       │
        │                                                        │          │
        └────────────────► zlz_wedge_boundary_p14 (5482, sorry) ◄─┴──────────┘
                                   │
                                   ▼
                          ZLZTHIC_p14 (5497, sorry)
                                   │
                    ┌──────────────┴───────────────┐
                    ▼                              ▼
   LocalConcl.ZLZTHIC_discharged        LA28/LA34 以 ZLZTHIC_prop_p28/p34
   (LocalConcl:2198, 别名, 自动变实)     （def 前提，调用侧可传 ZLZTHIC_p14）
```

要点：
- **boundary 直接消费 `XIV_ECAU_p14` 与 `XIV_ECAU_BACK_p14`**（HOL 3370 / 3582，`MATCH_MP_TAC XIV_ECAU(_BACK)`），二者又都由 `XIV_DEFORMATION_p14` 组装（HOL 2579 / 2964）。XIV 车道不落，boundary 不可施工。
- `ZLZTHIC_p14` 不直接碰 XIV；它只碰 `zlz_reduction_p14` 及其喂点，因此 **XIV 一旦闭，ZLZTHIC 与 boundary 可并行**（但 ZLZTHIC 需要 boundary 作为 `zlz_wedge_skolem` 的 h2）。
- `LocalConcl.ZLZTHIC_discharged` 是 `@ZLZTHIC_p14` 的直接别名，**无需改任何 capstone 文件**；`ZLZTHIC_prop_p28/p34` 是 `def`，调用侧把 `ZLZTHIC_p14` 当证明传入即可（defeq，逐字同型）。

---

## 2. boundary 按段拆解（摘要；线级细节见 workorder.md）

| 段 | HOL 行 | 内容 | 当前弹药 | Lean 预计 |
|---|---|---|---|---|
| S0 | 3130–3177 | 取 `LocalFan`、`XRECQNS` 窗口、`x=(w,ρw)`、`w∈V` | `h1.1`、`XRECQNS_UPDATE_p37`、`w5cA7_deter_rho`、`LOCAL_FAN_IMP_IN_V2` | 30–45 |
| S1 | 3177–3184 | `v∈{w,ρw,ivsw}` → refl | `zlz_wedge_refl_p14` | 5–10 |
| S2 | 3185–3194 | `v∈wedge` → open | `zlz_wedge_open_p14` | 5–10 |
| S3 | 3195–3205 | `v∈wedgeGe` + 二歧 `azim=0 ∨ azim=azim(ivs)` + 轨道下标 `r` | `h1.2`、`WEDGE_IN_FAN_RHOND_IVS_RHOND`、`w5cA7_wedgeInFanGe_p2_eq`、`LOFA_IMP_LT_CARD_SET_V`、**新私件 `wedgeGeWedge`** | 30–45 |
| S4 | 3206–3217 | `1<r<V.ncard-1` | `ITER_CARD_MINUS1_EQ_IVS_RN1`、算术 | 30–45 |
| S5 | 3218–3225 | `EGHNAVX` 实例化 | `EGHNAVX`（:6622）、`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14` | 10–15 |
| S6 | 3226–3306 | `wedgeInFanGe→wedgeGe` 桥 + `zlz_azim` 逐点 ≤π + 内角正性 + `uu` 索引恒等式 | `zlz_azim_p14`、`AZIM_IN_FAN_RHOND_IVS_RHOND`、`INTERIOR_ANGLE1_POS`、`CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS_p37`、`LOCAL_FAN_RHO_NODE_IVS` | 90–140 |
| S7 | 3308–3461 | 正向支：`KOMWBWC`(w,U={ρ^n w|n≤r}) + 8 个 XIV_ECAU 前提 + 结论第二合取 + 变形扇回译 | `KOMWBWC`、`XIV_ECAU_p14`、`AFF_GT_SUBSET_AFFINE_HULL`、`deformation_*_equivariant1_p14` | 130–190 |
| S8 | 3462–3739 | 反向支：`r'=V.ncard-r`、`w'=ρ^r w`、`KOMWBWC`(w') + 12 个 XIV_ECAU_BACK 前提 + 结论第一合取 + 回译 | 同上 + `LOFA_IMP_ITER_RHO_NODE_ID2`、`LOFA_IMP_NOT_COLL_IVS`、`AZIM_LAST_POINT_IN_RHO_SET2` | 180–270 |
| S9 | 全段收尾 | 窗口 `min e0 eX`、`abs_lt`、`wedgeGe_p2↔wedgeGe` defeq | `w5cA7_wedgeInFanGe_p2_eq`、`WEDGE_IN_FAN_RHOND_IVS_RHOND` | 30–50 |
| S10 | — | 本地 `wedgeGeWedge` 私证（替代 PA24 import） | `azim_nonneg` + `wedgeGe/wedge` 定义 | 15–20 |

**合计 600–850 行，中枢约 700；风险 HIGH。** 最大不确定性不是数学，而是 S3/S7/S8 的 `Set.Icc`/轨道下标/Nat 减法算术，以及 KOMWBWC 的 `cyclicSet_p3`/`azimCycle_p2` 与 XIV 陈述的 `cyclicSet`/`azimCycle_p14` 的 defeq 搬运。

---

## 3. ZLZTHIC 装配图

`zlz_reduction_p14`（:3663，已闭）的 6 个前提逐一对位：

| 前提 | 供给 | 状态 |
|---|---|---|
| `h1 ConvexLocalFan` / `h2 Generic` / `h3 Deformation` / `h4` | 入参 | 直接 |
| `h5`（`affGe∩affLt=∅`，逐 `(u,v,w)`） | `zlz_generic_p14 a b V E FF f h1 h2 h3`（:3985） | 已闭 |
| `h6`（`x∈FF → f''V ⊆ wedgeInFanGe`） | `zlz_wedge_skolem_p14 V E FF f h1 (zlz_wedge_boundary_p14 a b V E FF f h1 h2 h3 h4)`（:4117） | skolem 已闭；boundary 待闭 |
| `h7`（`azimInFan ≤ π`） | `zlz_azim_p14 a b V E FF f h1 h2 h3 h4`（:3914） | 已闭 |

装配骨架（约 10–18 行，低风险）：

```lean
theorem ZLZTHIC_p14 ... := by
  exact zlz_reduction_p14 a b V E FF f h1 h2 h3 h4
    (zlz_generic_p14 a b V E FF f h1 h2 h3)
    (zlz_wedge_skolem_p14 V E FF f h1
      (zlz_wedge_boundary_p14 a b V E FF f h1 h2 h3 h4))
    (zlz_azim_p14 a b V E FF f h1 h2 h3 h4)
```

- **窗口 min**：`zlz_reduction` 内部对 `e1..e4` 取 `min (min e1 e2) (min e3 e4)` 并给出 `ε`；`zlz_wedge_skolem` 内部对有限 `V` 取点态 `e3` 的最小值。ZLZTHIC 不做任何窗口算术。
- **`_discharged`/capstone**：`LocalConcl:2198 ZLZTHIC_discharged := @ZLZTHIC_p14` 自动变实，不增删行；LA28 `NUXCOEA_p28`、LA34 `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1(_TWO_CASES)_p34` 只把 `ZLZTHIC_prop_p28/p34` 当**前提**，不受影响（其自身 sorry 另属他车道）。
- **import 面**：LA14 已有 `import Kepler.Text.LocalAuto37`（:77）。LA37 的 import 为 LocalAuto1/4/AzimBridge/5/17/6/PlanarityAngle，**不含 LA14/LocalConcl**，无环。`AzimBridge`（:69）**必要**（`localFan_p2.of_LocalFan_noIso` 是 `w5cA7_localFan_p2` 的唯一来源）；`Kepler.Text.Planarity` **不必要**——LA14/AzimBridge 均无引用，平面性只用 `plane_p2`（LA2:379）与 `Coplanar`。

---

## 4. own-sorry 拓扑（LA14，实测 5）

| # | 声明 | 行（body） | 由谁闭合 | 下游影响 |
|---|---|---|---|---|
| 1 | `XIV_DEFORMATION_p14` | 4322（4343） | XIV 车道：SF-99 后 1 行转调 `w17_xiv_deformation_strict`（:4628，已闭） | 是 2/3 的前置；非 boundary 直接依赖 |
| 2 | `XIV_ECAU_p14` | 4756（4773） | XIV 车道：HOL 2579 纯组装（~120–200 行） | **boundary S7 直接依赖** |
| 3 | `XIV_ECAU_BACK_p14` | 5456（5478） | XIV 车道：HOL 2964 纯组装（~150–250 行） | **boundary S8 直接依赖** |
| 4 | `zlz_wedge_boundary_p14` | 5482（5491） | 本波工单 | 是 5 的 h6 喂点 |
| 5 | `ZLZTHIC_p14` | 5497（5508） | 本波工单（装配） | 自动闭合 `LocalConcl.ZLZTHIC_discharged` |

结论：boundary/ZLZTHIC 波**顺带闭合 #4/#5**；#1 由 XIV 车道一行闭合；#2/#3 由 XIV 车道装配闭合（**不是**本波顺带，必须先行）。5 件之外无新增 sorry。

---

## 5. 风险清单

1. **时序（最高）**：boundary 的两个硬前提 `XIV_ECAU_p14`/`XIV_ECAU_BACK_p14` 仍 sorry；先于 XIV 车道施工只能得到“相对 XIV_ECAU 的骨架”，不能收口。
2. **import 面**：`wedgeGeWedge` 在 PA24:196，LA14 不 import PA24（PA24 也不被 LA14 的任何上游 import）。两条路：本地私证（推荐，15–20 行，零 import）或 `import Kepler.Text.PackingAuto24`（无环，但 +大模块编译面，且与本地同名会冲突——二选一）。
3. **Icc/Ioo**：SF-99 后 `Deformation` 携带 `0∈Ioo a b`（`h3.1.1 : a<0`、`h3.1.2 : 0<b`）；boundary 的 `h4` 仍是 `t∈Icc a b`（冻结陈述），`0∈Icc a b` 由 `Ioo⊆Icc` 可得。新写 helper 若需连续性窗口，必须用 `Ioo`，不要再用 `Icc` 陈述（否则要额外桥）。
4. **隐参推断**：`EGHNAVX`、`KOMWBWC`、`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`、`WEDGE_IN_FAN_RHOND_IVS_RHOND` 全是隐参大头；施工时用命名参数（`(v0 := w)`、`(V := V)`、`(E_ := E)` 等），避免 `maxHeartbeats` 之外的 elaboration 漂移。LA14 已 `set_option maxHeartbeats 5000000`。
5. **defeq 搬运**：`cyclicSet`(PolyAuto1:40) ≡ `cyclicSet_p3`(LA3:223)（逐字同体）；`azimCycle_p14`(LA14:244) ≡ `_p2`(LA2:106) ≡ `_p3`(LA3:107)（逐字同体）；`rhoNode1 ≡ rhoNode1_p2`、`ivs ≡ ivs_p2` 有 rfl 桥（`w5cA7_rhoNode1_eq:825` / `w5cA7_ivsRhoNode1_eq:829`）；`wedgeGe`(PA2:271) ≡ `wedgeGe_p2`(LA2:242)。这些可直接 `exact`/`rfl`，但**不要**对巨型 Set 表达式 `simp`，会 whnf 爆。
6. **下标算术**：正向 `r<N-1`、反向 `r'=N-r`、`uu i = ρ^[i](ivs w)` 的 `uu0/uu1/uu2/uu(r+1)` 恒等式，以及 pairwise 的 mod-`N` 归约（`vv k = vv 0`）。HOL 用 `PRE`/`ITER_ADD`/`LT_CARD_MONO_LOFA`；Lean 用 `omega` + `LOFA_IMP_ITER_RHO_NODE_ID2`(LA6:1122) + `LT_CARD_MONO_LOFA`(LA6:4750)，**避开 LA2 `PERIODIC_RHO_NODE1`（LA2:1477 是 `sorry`）**。
7. **上游 sorryAx**：LA2 有 31 处、LA6 14 处、LA37 12 处、LA35 47 处 `sorry` 字样（含注释）。boundary 的收尾验收必须跑 `#print axioms zlz_wedge_boundary_p14` / `ZLZTHIC_p14`，要求恰 `[propext, Classical.choice, Quot.sound]`；若 `KOMWBWC` 的传递闭包带 `sorryAx`，需换路线或先补上游（本侦察无法在 olean 重建期实测）。
8. **命名双胞胎**：LA14 内已有 `w5cA7_*`、`w15_*`、`w16_*`、`w17_*`、`w8_*`、`w13_*` 私件。新私件建议统一 `w18_boundary_*`（或 `w18_bd_*`），避开 `w5cA7_wedge_persist`、`w5cA7_wedge_compl`、`wedgeGeWedge` 等既有名。
9. **行号漂移**：XIV 车道在 4343/4773/5478 落库会插入约 300–600 行，boundary/ZLZTHIC 将整体后移；一切以 grep 为准。

---

## 6. 产物

- `DELIVERY.md`（本文件）
- `workorder.md`：boundary S0–S10 + ZLZTHIC 的线级工单
- `inventory.tsv`：helper / file:line / signature 要点 / axioms / reuse verdict
- `logs/`：目标定位、HOL 分段、import 面、弹药 grep、阅读记录
