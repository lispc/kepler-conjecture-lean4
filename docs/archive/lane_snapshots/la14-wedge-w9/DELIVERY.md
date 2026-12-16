# la14-wedge-w9 — DELIVERY

一句话结论：LA14 own-sorry **13 → 11**，本轮闭 `zlz_wedge_refl_p14` + `zlz_wedge_open_p14`（均 `#print axioms` 恰 `[propext, Classical.choice, Quot.sound]`）；w8 交班的 `w5cA7_wedgeInFanGe_p2_eq` 卡点**已解除**（HEAD 已有 w7 私助件 `w5cA7_mem_dart_of_face` 直接给 `FF ⊆ Fan.dart1OfFan`，不需任何 `DecidableEq` 重写，也不需新私助件）；余下 11 件逐条侦察后全部有明确阻塞定位，其中新发现一条**编码级阻塞**：LocalAuto1 `Deformation` 的 `0 ∈ Set.Icc a b` 弱于 HOL 的开区间 `real_interval (a,b)`，`zlz_azim` / `XIV_DEFORMATION` / `zlz_wedge_boundary` / `ZLZTHIC` 的“负半窗”无法取到（已机检 a=0 模型，并机检给出加 `a < 0 < b` 后 `zlz_azim` 的完整证明 `w9_zlz_azim_strict`）。

- 开工 HEAD：`b4bf214d`（LocalAuto14 最后改动即该提交）
- 施工期 HEAD 推进：`3d3c617b` → `b8e64e18` → `68a306ec`（他车道改 LocalConcl/Assembly；LocalAuto14 零改动）
- 收工 apply-check：在 `68a306ec` 上 `git apply --check -p1` **RC=0**
- kit base：`b4bf214d:lean/Kepler/Text/LocalAuto14.lean`，sha256 `4d02f144…3769`（= w8 Work.lean，逐字同一）
- work sha256：`b69bdfbe84048bcd7278da2ce0d21b967a00b078583155791d83d66a764f3769`
- kit.diff sha256：`d11b03d7f2826f1d747b4f028fdb20fb4cb9f8e58e9e23445c7bacdcd9ee9657`

## 闭件表

| # | 件名 | 证明一句 | axioms |
|---|------|----------|--------|
| 1 | `zlz_wedge_refl_p14` (:3346) | `XRECQNS_UPDATE_p37` 给形变扇窗；`w5cA7_rho_mem_FF` + `Set.mem_image_of_mem` 得 `(f w t, f (rho w) t) ∈ FF_t`，`w5cA7_mem_dart_of_face`（`localFan_data` 第 5 合取 `FF ⊆ dart1OfFan`）给 dart 资格，`w5cA7_wedgeInFanGe_p2_eq` 转到 p2；`deformation_{rho,ivs}_equivariant1_p14` + `WEDGE_IN_FAN_RHOND_IVS_RHOND` 把目标化归为 `wedgeGe_p2 0 (f w t) (rho_p2) (ivs_p2)`；三支 `v=w / rho / ivs` 分别用 `wedge_ge_refl_p14` 与 `FST_LST_IN_WEDGE_GE`（`wedgeGe ≡ wedgeGe_p2`，rfl）。 | `[propext, Classical.choice, Quot.sound]` |
| 2 | `zlz_wedge_open_p14` (:3359) | `v = w` 支直接归约到 `zlz_wedge_refl_p14`；否则在四点集 `{ivs w, w, rho w, v} ⊆ V` 上取 `deformation_subset`，`NHCXLRV_ALT_p14`（三非共线前提 = `LOCAL_FAN_CHARACTER_OF_RHO_NODE2` / `LOFA_IMP_NOT_COLL_IVS` / `PROPERTIES_GENERIC_LOCAL_FAN_p9`，另需 `INTERIOR_ANGLE1_POS`）给开楔持久窗，与 XRECQNS 窗取 min；仍在 p2 侧用 `AZIM_IN_FAN_RHOND_IVS_RHOND` + rho/ivs equivariance，最后 `WEDGE_SUBSET_WEDGE_GE` 从 `wedge` 落到 `wedgeGe ≡ wedgeGe_p2`。 | `[propext, Classical.choice, Quot.sound]` |

## own-sorry base → work 逐条点名（13 → 11）

已闭（2）：
- `zlz_wedge_refl_p14`
- `zlz_wedge_open_p14`

仍 sorry（11，均未搬移、未新增；逐条定位见下节）：
`YBTASCZ1_p14` / `YBTASCZ2_p14` / `YBTASCZ3_p14` / `KCZXLLE_p14` / `KCZXLLE_SYM_p14` /
`zlz_azim_p14` / `XIV_DEFORMATION_p14` / `XIV_ECAU_p14` / `XIV_ECAU_BACK_p14` /
`zlz_wedge_boundary_p14` / `ZLZTHIC_p14`.

## kit 删除面逐行核对

`grep '^-' kit.diff`（去掉 `---` 头）**恰 4 行**，逐字如下：

```
-/-- HOL `zlz_wedge_refl` (hl:2085).  NEEDS: terminal deformation theory. -/
-  sorry
-/-- HOL `zlz_wedge_open` (hl:2133).  NEEDS: terminal deformation theory. -/
-  sorry
```

= 2 条被闭件的 `sorry` + 2 条被闭件已过时的 `NEEDS` docstring，**无任何陈述改动、无任何既有声明删除**。
新增面（204 行）：两件证明体 + 两条新 docstring + 1 条 private 侦察件 `w9_zlz_azim_strict`（见下）。
`git apply --check -p1` 在收工 HEAD `68a306ec` 上 RC=0（日志 `logs/applycheck.txt` 为空输出 + Evidence.md 原文）。

## blocked 件的新侦察结论

### 1. `w5cA7_wedgeInFanGe_p2_eq` 卡点 —— 已解决（不是阻塞）

w8 的失败路线是「从 `LocalFan` 取 `FF' ⊆ dart1OfFan` 时对 `H.face x` 做 `rw [← hFFeq]`」，触发 hypermap 自定义 `dartDecEq3` 与 `instDecidableEqProd` 不同一。**HEAD（w7, `7077facb`）已经有现成绕法**：

```
private theorem w5cA7_mem_dart_of_face {V E FF} (h : LocalFan V E FF) {x} (hx : x ∈ FF) :
    x ∈ Fan.dart1OfFan V E := by
  obtain ⟨-, d, hd, -, -, hsub, -⟩ := localFan_data h
  exact hsub hx
```

`localFan_data` 的第 5 个合取就是 `FF ⊆ Fan.dart1OfFan V E`，**完全绕开 `H.face x` 与 `DecidableEq` 实例同一性问题**。两件证明都只用这一条 + `w5cA7_wedgeInFanGe_p2_eq`，无需新增 `w9_ff_subset_dart1OfFan`；整文件 standalone `lake env lean` **RC=0、0 error**。另外两点供后续参考：
- `wedge_open` 里不能调用写在文件更后方的 `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`（Lean 前向引用），直接用它的来源 `PROPERTIES_GENERIC_LOCAL_FAN_p9 hlf2 (fun _ _ => True.intro) h2 ...`；
- `wedgeGe` 与 `wedgeGe_p2` 是 rfl 同一（已机检 `example : @wedgeGe = @wedgeGe_p2 := rfl`），`Kepler.Geom.wedge` 与 `Kepler.Text.wedge` 亦然。

### 2. `zlz_azim_p14` —— 编码级阻塞（新发现，建议 SF）

- HOL `zlz_azim` 的 `interior_angle1 = pi` 分支要把 `h4` 用在**对称窗** `t ∈ real_interval (a,b)` 上；HOL 的 `real_interval (a,b)`（圆括号）是**开**区间 ⟹ 前提自带 `a < 0 < b`。
- Lean 的 `Deformation`（LocalAuto1:129）是 `(0:ℝ) ∈ Set.Icc a b`，**严格更弱**：允许 `a = 0`。已机检模型（`logs/ProbeDeformation.lean`，RC=0）：
  `example (V : Set V3) : Deformation (fun v (_:ℝ) => v) V 0 1`。
- `a = 0` 时形变对 `t < 0` 无任何约束（连续性只要求在 `Icc a b` 上；只有 `r = 0` 给出双侧连续），π 分支无法把 `h4` 用到负半窗，故冻结形**至多不可证、极可能为假**（对 `t<0` 令顶点绕轴旋转越过 π 即可破坏结论；与 SF-95 的病灶同源）。
- **建设性结果**：已私有证明 `w9_zlz_azim_strict`（本 kit 新增，标准三）= 冻结陈述逐字 + `(ha : a < 0) (hb : 0 < b)`，证明完整（XRECQNS 窗 + `real_interval_contains_0_ball_p14` + π 支吃 `h4`、<π 支走 `WNWSHJT_p14`，两侧都用 `AZIM_IN_FAN_RHOND_IVS_RHOND` + equivariance + p1/p2 桥）。
- **建议**：SF-98（§97 已被 LA27 `SCS_M_EQ_1_p27` 占用）：把 LA14 链（`zlz_azim`/`XIV_DEFORMATION`/`zlz_wedge_boundary`/`ZLZTHIC`）补 `ha : a < 0`、`hb : 0 < b`，或把 `Deformation` 的 `Icc` 升为 `Ioo`（与 HOL 逐字）。SF 落地后 `zlz_azim_p14` 即 `exact w9_zlz_azim_strict … ha hb` 一行。

### 3. `XIV_DEFORMATION_p14` —— 双重阻塞

1. HOL 证明的收口正是 `Xivphks.XIVPHKS_SHIFT`（143 HOL 行：对 `k` 归纳、`AZIM_DIHV_SAME_STRONG` / `FSQKWKK` / `sum3_azim_fan` / `sum4_azim_fan` 的 azim 代数）。Lean 侧 `LocalAuto16` 的 `XIVPHKS_p16`(:538) 与 `XIVPHKS_SHIFT_p16`(:561) **都还是 sorry**，消费即 sorryAx；要在 LA14 内自证需新增 ~200–300 行，本轮未动（2-strike 纪律 + 预算）。
2. 与 `zlz_azim` 同一区间病：`h5`（azim ≤ π）被在负半窗上消费，依赖开区间。

### 4. `XIV_ECAU_p14` / `XIV_ECAU_BACK_p14` —— 清单外依赖

两件的 HOL 证明都是 `MATCH_MP_TAC XIV_DEFORMATION` 包装，并 `INTRO_TAC KCZXLLE_SYM`（ZLZTHIC.hl:2579 / :2964）。`KCZXLLE_SYM_p14` 是本轮 11 条剩余之一，且**明确在本轮边界外**（需 `AZIM_COND_FOR_COPLANAR` + `LDURDPN`）。即使 XIV_DEFORMATION 闭了，这两件仍不可闭。

### 5. `zlz_wedge_boundary_p14` —— 612 行巨人的新拆解（比 w8 记录更细）

HOL ZLZTHIC.hl:3130–3742 的结构：
1. `x = (w, rho_node1 FF w)`（`DETER_RHO_NODE`，Lean 已有 `w5cA7_deter_rho`），`w ∈ V`。
2. `v ∈ {w, rho, ivs}` → **`zlz_wedge_refl`（本轮已闭）**。
3. `v ∈ wedge 0 w rho ivs` → **`zlz_wedge_open`（本轮已闭）**。
4. 剩余 `v ∈ wedge_ge` 边界支：用 `LOFA_IMP_LT_CARD_SET_V`（LA5 已闭）写成 `v = ITER r (rho w)` 且 `1 < r < CARD V - 1`；然后 **`Local_lemmas.EGHNAVX`（深度单调性）——Lean 未移植**（LocalAuto38:2634 原文 “BLOCKED: needs Local_lemmas.EGHNAVX (deep monotonicity, unported)”）；同支还需 `KOMWBWC`（LA5 已闭）、`IN_AFFINE_KY_LEMMA1`、`CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS`；窗的组装来自 `zlz_azim`（阻塞）+ 两个 equivariance。
5. 结论：boundary **同时**被 `zlz_azim`（区间编码）与 `EGHNAVX`（未移植巨人）双重阻塞，本轮只在行号/依赖级侦察，未尝试证明；预算 >30% 也未投入（结构上无望）。

### 6. `ZLZTHIC_p14` 总装剩余清单（供终波）

HOL 总装（ZLZTHIC.hl:3768–3782）= `MATCH_MP_TAC zlz_reduction` + 三喂点：
1. `h5 ← zlz_generic_p14`（**已闭**）；
2. `h6 ← zlz_wedge_skolem_p14`（**已闭**），其 `h2` 喂点 = **`zlz_wedge_boundary_p14`（阻塞）**；
3. `h7 ← zlz_azim_p14`（阻塞，需 SF 区间修复）。

即：**w8 TOWER-STATE 的“只差 `zlz_azim`”不完整** —— `zlz_wedge_skolem` 的 h2 前提正是 boundary 的逐字陈述（`∀ x v, ∃ e3, (x∈FF ∧ v∈V) → 0<e3 ∧ ∀t, -e3<t∧t<e3 → f v t ∈ wedgeInFanGe …`），所以终波至少还差 `zlz_wedge_boundary_p14`（进而差 `EGHNAVX` 移植）。扣除这两件后，`zlz_reduction/generic/skolem` 三件已闭且形状逐字对得上。

## 预算自报

- 工具调用约 62 次（上限 ~120）；墙钟约 40 分钟（上限 3h）。
- 并发 ≤ 2，全部 `nice -n 19 lake env lean` 单文件 standalone；无 `lake build`、无 `auto_gate.sh`；主仓 tracked/untracked 零写入（仅 `git show` / `git apply --check` 只读操作）。

## 风险

1. 主仓 HEAD 在施工期内从 `b4bf214d` 推进到 `68a306ec`（他车道改 LocalConcl/Assembly/LA37 等）；LocalAuto14 自 `b4bf214d` 零改动，kit 在 `68a306ec` 上 apply-check RC=0；若落库前 LocalAuto14 被他人触碰需重放。
2. `w9_zlz_azim_strict` 是 private 侦察件，不闭合任何冻结件；若编排者不批 SF-98，它只是证据、不改变 own-sorry 计数。
3. 区间结论（frozen zlz_azim“极可能为假”）是基于 HOL 原文 + SF-95 同型病灶的论证 + a=0 模型机检，未构造完整 `ConvexLocalFan` 反例（构造 hypermap 实例成本过高）；若编排者需要，可在终波用一个小扇实例机检反驳。
4. `zlz_wedge_open` 的 `NHCXLRV_ALT_p14` 是非 ALT 版本的改写形（已闭）；若后续有人改动 `NHCXLRV_ALT` 的陈述需同步。
