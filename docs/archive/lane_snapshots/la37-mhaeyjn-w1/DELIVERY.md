# la37-mhaeyjn-w1 — 重型施工车道交付（**PARTIAL：两件未闭，0/2**）

基线：主仓 `main` @ `090ecc59`（SF-99 `fe6ec9c2` 已落库）。
施工副本：`/tmp/la37-mhaeyjn-w1/Work.lean`；快照：本目录。
纪律遵守：**未**改主仓任何文件（`git status` 的 `M LocalAuto14.lean` 是并发车道的改动，
mtime 08:18，非本车产物，未触碰）；**未**执行 `lake build` / `auto_gate.sh` / 地图仪器；
只跑 `nice -n 19 lake env lean`（单进程，无并发）。

---

## 0. 一段话结论

两件**未闭**（LA37 own-sorry **2→2**），但交付了 **6 件经 RC=0 验证、公理面恰
`[propext, Classical.choice, Quot.sound]` 的私有地基**（A2 像映射 2 件、A3c registry 桥 2 件、
K1 lunar 对径性、K2 内点 dart 法向正交性），并把整个目标精确归约到 **3 个剩余缺口**
（B-1 系数窗、B-2 azim 连续性、B-3 共面 0/π），外加机械的装配（模板已在 LA14 内）。
关键发现：HOL `MHAEYJN_CONVEX_LOCAL_FAN` 实为 **3644–~4950（≈1300 行）**，不是侦察报告
写的 490 行；但其 **490 行弧索引簿记块（3644–4130）可用 K1+K2 完全绕过**（已在下文给出
显式论证），所以剩余真实工作量约 **450–650 行 Lean + 3 个地基件**，而非原估 560–820 全量。

---

## 1. 两件状态

| 目标 | 位置（Work.lean） | 状态 | 备注 |
|---|---|---|---|
| `MHAEYJN_CONVEX_LOCAL_FAN_p37` | `Work.lean:4265`（stmt）、`sorry`@`4269` | **OPEN** | 依赖 B-1/B-2/B-3 + 装配 |
| `MHAEYJN_p37` | `Work.lean:4303`（stmt）、`sorry`@`4307` | **OPEN（被前件阻塞）** | 25 行装配已定型，见 §5 |

全文件 `lake env lean`：**RC=0，0 error**，仅剩上述 2 条 `declaration uses 'sorry'`。

## 2. 已交付（全部净证、标准三）

| # | 件 | Work.lean 行 | 内容 |
|---|---|---|---|
| 1 | `w_b13_rho_image` | 4143 | A2/G1a：`f (ρ_FF v) t = ρ_{FF_t}(f v t)`（LA14 孪生私有重证；`LOCAL_FAN_RHO_NODE_PROS2_p37` + `DETER_RHO_NODE`） |
| 2 | `w_b13_ivs_image` | 4157 | A2/G1b：`f (ι_FF v) t = ι_{FF_t}(f v t)`（`IVS_RHO_NODE_V_IN_FF_p37` + `IVS_RHO_NODE1_DETE`） |
| 3 | `w_b13_azimInFan_eq_azim` | 4171 | A3c：face dart 上 registry `azimInFan (v,ρv) E = azim 0 v ρv ιv`（`azimInFan_eq_azimInFan_p3` + `_p3≡_p2` rfl + LA6 `AZIM_IN_FAN_RHOND_IVS_RHOND`） |
| 4 | `w_b13_wedgeInFanGe_eq_wedgeGe` | 4185 | A3c：face dart 上 `wedgeInFanGe (v,ρv) E = wedgeGe 0 v ρv ιv`（**sigmaFan 消去**；`wedgeInFanGe_eq_wedgeInFanGe_p3` + LA6 `WEDGE_IN_FAN_RHOND_IVS_RHOND`） |
| 5 | `w_b13_w_eq_neg_smul` | 4199 | **K1**：`∃ c<0, w = c • v`（`LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI` 的 `0 ∈ conv0{v,w}` + Affsign 系数） |
| 6 | `w_b13_cross_rho_v_eq_zero` | 4233 | **K2**：内点 `p`（`interiorAngle1=π`）⇒ `(p ×₃ ρp) ⬝ v = 0`（HKIRPEP + `AZIM_PI_WEDGE_GE_CROSS_DOT` + K1） |

公理面实测（`logs/compile_final.log` 尾部）：
```
w_b13_rho_image                      : [propext, choice, Quot.sound]
w_b13_ivs_image                      : [propext, choice, Quot.sound]
w_b13_azimInFan_eq_azim              : [propext, choice, Quot.sound]
w_b13_wedgeInFanGe_eq_wedgeGe        : [propext, choice, Quot.sound]
w_b13_w_eq_neg_smul                  : [propext, choice, Quot.sound]
w_b13_cross_rho_v_eq_zero            : [propext, choice, Quot.sound]
```

## 3. 精确归约（已成立，尚未写成定理）

用 §2 的 3/4 + A2 + `XRECQNS_UPDATE_p37`（LocalFan 转移）+ `SUB_LUNAR_DEFORM_LEMMA_p37`
（Lunar 转移），目标第二合取逐字等价于：对每个 `p ∈ V`（dart `(p,ρp)`）、`q=ρp`、`r=ιp`、
`p_t=f p t`：

```
(A) azim 0 p_t q_t r_t ≤ π
(W) ∀ z ∈ V_t, azim 0 p_t q_t z ≤ azim 0 p_t q_t r_t
```

（`FF_t` 的 dart 满射由 `LOCAL_FAN_RHO_NODE_PROS2_p37` 首合取 `x = (x.1, ρ x.1)` 给出。）

**按谁在动分五支，逐支走向（全部已手工验证）**：

- **C1 `u ∉ {p,q,r}`**：wedge 三参数全固定。
  - `z=s` 固定：`hconvex`（t=0 第二合取）直给，0 行。
  - `z=u_t`、`p` 内点：`cross(p,q)·v = 0`（K2）⇒ `cross(p,q)·u_t = c·(cross(p,q)·u) ≥ 0`
    （`u_t = c•v + h•u`, `c>0`；`cross(p,q)·u ≥ 0` 由 hconvex），
    再用 `wedgeGe = {0 ≤ cross(p,q)·z}`（`AZIM_PI_WEDGE_GE_CROSS_DOT`）+ `WEDGE_GE_AZIM_LE`。
  - `z=u_t`、`p=v`：`u_t ∈ affGt{0,v}{u}` ⇒ **`IN_AFF_GT_IMP_AZIMEQ2_p37` 端点替换**直接给
    `azim 0 v ρv u_t = azim 0 v ρv u ≤ A_0`。
  - `z=u_t`、`p=w`：由 K1 `v = (1/c)w` 把 `u_t=c'•v+h•u` 改写成 `u_t=(c'/c)•w+h•u`
    （u 系数 `c'>0`）⇒ `u_t ∈ affGt{0,w}{u}` ⇒ 同上。
- **C2 `q=u`（p 内点）**：需 `A_t = π` 与「reference 由 `u_t` 换回 `u`」。
  后者可由 `azim_compl` + `IN_AFF_GT_IMP_AZIMEQ2_p37` 组合（~20 行，已手工验证），
  前提取 **B-1**：`u_t ∈ affGt{0,p}{u}`。
- **C3 `r=u`**：`A_t = azim 0 p q u_t = azim 0 p q u`（端点替换，需 **B-1**）；
  `azim 0 p q s ≤ π` 由 hconvex（t=0 该 dart 角度 π）直接给出。**C3 只欠 B-1**。
- **C4 `p=u`（轴在动）**：需 **B-2（azim 连续性）+ B-3（共面 0/π）** 证 `A_t=π`；
  `z=s` 的 `cross(u_t,q)·s ≥ 0` 与 C1 同法（s 在平面内为 0；平面外靠连续性窗）。
- **C5 `p∈{v,w}` 的相邻移动支**：`p=v,q=u` 归 C2 的 reference 版；`p=v,r=u` / `p=w,*`
  用端点替换（`u_t∈affGt{0,p}{u}`，p=v 直接得，p=w 由 K1）。

**(A) 支**：C1/C5 = `A_0 ≤ π` 常数；C2/C3/C4 需要同一 `A_t=π` 结论（即 B-1 或 B-2+B-3）。

## 4. 三个真实缺口（按依赖序；最小重试配方）

**B-1（最便宜、收益最大）系数窗 / `u_t ∈ affGt{0,p}{u}`**
- 输入：`¬Collinear{0,p,u}`、`v ∈ span{p,u}`（C2/C3 由 K2 + 共面得；C4 由 K2 得）、
  `u_t = u + t↦…` 连续、`u_t = c•v + h•u` with `c>0`（`affGt_pair_iff` 从
  `w5cB3_affGt_window` 的 `u_t ∈ affGt{0,v}{u}` 逐 t 取）。
- 配方：取 `L(x) := ((x ×₃ p) ⬝ (u ×₃ p)) / ‖u ×₃ p‖²`（`×₃ = cross3_p37`）。对 `x∈span{p,u}`，
  `L(x)` 就是 `{p,u}` 基下 `u` 的系数，故 `L(u)=1`、`L(u_t)=c·L(v)+h`。`t ↦ L(f u t)` 在 0 连续、
  值 1>0 ⇒ `∃e>0 ∀|t|<e, L(u_t)>0` ⇒ `u_t ∈ affGt{0,p}{u}`（`affGt_pair_iff`）。
- 需要的 API：`cross3_p37`/`⬝ᵥ` 的 `ContinuousAt`（Mathlib：`ContinuousAt.crossProduct` /
  `ContinuousAt.inner`；先用 `#check` 确认，必要时用 `w5cB6_cross3_dot`（rfl）桥到 `crossProduct`）。
  行数 ~70–100。

**B-2 `azim` 在 `t₀` 的连续性（仅 C4 需要）**
- 复制 LA14:2971 `w5cA3_continuousAt_azim`（private，不可 import）及其私有依赖链：
  `w5cA2_continuousAt_dot` / `w5cA2_continuousAt_cross3` / `w5cA3_perp_ne_zero` /
  `w5cA3_azim_cos_sin` / `w5cA2_eventually_ne` / `cross3_ne_p14` / `collinear2_p14`
  （LA14 内 ~250 行）。**更省的替代**：只证 C4 需要的特例「三参数在 0 处非退化 + A_0=π ⇒
  `A_t→π`」，可用 `azim` 的 `cos/sin` 公式 + `Real.continuousAt_cos` 等，~80 行。

**B-3 共面 ⇒ `azim ∈ {0,π}`（C4 需要；C2/C3 用 B-1 可绕开）**
- 不要抄 Planarity:2272（private，且依赖 `zOf`/`azim_frame_spec` 私有链）。
  用公开件拼：设 `z ∈ span{p,u}`，写 `z = α•p + β•u`（`Submodule.mem_span_pair`）。
  - `β ≥ 0`：构造 `Affsign` 见证（`f p = α`, `f u = β`, `f 0 = 1-α-β`）⇒
    `z ∈ affGe{0,p}{u}` ⇒ `AZIM_EQ_0_GE_ALT2`（LA5:1951，public）给 `azim = 0`；
  - `β < 0`：同一见证给 `z ∈ affLt{0,p}{u}` ⇒ 本文件 private `w5cB_azim_eq_pi_of_affLt`
    （LA37:528，同文件可用）给 `azim = π`。
  行数 ~35。

**B-4 装配（模板已有，不需重推）**
- 对 `FF` 与 `FF ×ˢ V` 用公开 `MINIMIZE_OVER_MEMBERS_p17`（LA17:2291）取统一窗
  （`abs_lt` 桥 2 行）；`FF.Finite` 用 `localFan_data`（AzimBridge:924，返回 `FF.Finite`）。
- 总装模板：LA14:3700–3790 `zlz_reduction_p14` 的已编译体（**抄结构、不 import**）：
  LocalFan 转移 → 逐 dart (A) 窗 → 逐 (dart,vertex) (W) 窗 → `min` 合成 → 逐
  `x = (f p t, f q t)` 拆 `hdex` → 桥 → `he2/he3`。删掉 `Generic` 相关 h5/e4（MHAEYJN 不需要）。
  行数 ~110–140。

**B-5 `MHAEYJN_p37`（前件闭后 25 行）**
按侦察 B 节：`obtain ⟨ha, hb⟩ := hd.1`（SF-99 后 `Deformation = 0∈Ioo a b ∧ …`）、
`min e1 e2`、`SUB_LUNAR_DEFORM_LEMMA_p37` 的六个管线前提
（`hfan.2.2.1.1`/`hEsub`/`hd.2.2 u hu`/`hd.2.1 u hu 0 hd.1`/`ha`/`hb`）。

## 5. 与侦察报告的勘误（重要）

1. **HOL 证明长度**：`MHAEYJN_CONVEX_LOCAL_FAN` = lunar_deform.hl **3644–≈4950（≈1300 行）**，
   不是 490 行（3644–4130 只是其中的弧索引簿记块）。`MHAEYJN`（4985）才是两步 min。
2. **该 490 行块可整体绕过**：K1+K2 直接给「所有固定 dart 的 `u_t ∈ wedge`」与
   `p∈{v,w}` 支，无需 `DIJ_AFF_GE_PARTITION` / `th3a` / `COLL_IN_AFF_GT_AFF_GT_EQ` /
   `LOFA_IMP_ITER_RHO_NODE_ID` 的索引分类。**G2 确认不需要**。
3. **HOL 的 `x'=u` 支用 `AZIM_PI_ITER_LOCAL_FAN`**（HOL 侧），Lean 侧无对应件；
   B-2+B-3 是替代路线。
4. **`LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`（LA5:6766，public）** 比侦察预期更有用：它直接给
   `0 ∈ conv0{v,w}`（⇒ K1）、`interiorAngle1 u = π`（内点）、以及
   `ρu, ιu ∈ affineSpan{u,v,w}`。
5. **`IN_AFF_GT_IMP_AZIMEQ2_p37`（LA37:3699）替换的是第 4 参（端点）**，不是 reference；
   reference 版需 `azim_compl` 组合（C2 用）。

## 6. kit 与验收

- `kit.diff`：**PARTIAL**，仅含 §2 的 6 件（+153 行，删 0 行）。
  `git apply --check` 在 HEAD `090ecc59` 上 **PASS**（已实测）。
- 删除面：**0 条 sorry**（两件仍开）。完整 kit 应收敛为：删 2 条 `sorry` 行
  + 两处过时 docstring（`GIANT (sorry)` 与 `GIANT (sorry): needs …`），净增 ~450–650 行。
- `#print axioms` 两件：本波无法给（仍 sorry）；6 件地基已过标准三。
- 主仓：本车 **0 tracked/untracked 改动**（`kit.diff` 只用 `--check`，未 `git apply`）。
  注意 `git status` 现有 `M lean/Kepler/Text/LocalAuto14.lean`（并发车道，08:18），非本车产物。

## 7. 产物

- `Work.lean` — 施工副本（RC=0，含 6 件地基 + 2 target sorry + 证据块）
- `kit.diff` — PARTIAL 补丁（git apply --check PASS）
- `Evidence.md` — 编译/公理面/git 复验证据
- `logs/compile_baseline.log` / `logs/compile_final.log`

## 附记（施工期间仓库前进）

本车开工基线 `090ecc59`；施工期间编排者落库了 `00651d07`（发车）与
`a30fcd2b`（LA14 XIV 三件闭）。已核验
`git diff --stat 090ecc59..HEAD -- lean/Kepler/Text/LocalAuto37.lean` **为空**
（目标文件逐字未变），故 `kit.diff` 在 `a30fcd2b` 工作树上
`git apply --check` 仍 **PASS**。当前 `git status` 的 `M LocalAuto6.lean`
属并发车道（la6-covex-w4），非本车产物。
