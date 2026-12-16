# la14-boundary-w18 交付

## 一句话结论

LA14 两件全闭：`zlz_wedge_boundary_p14`（HOL `ZLZTHIC.hl:3130–3739`，冻结陈述逐字未动）与 `ZLZTHIC_p14`（HOL `:3742–3776`，5 行纯装配）均已证明，`#print axioms` 两者**恰 `[propext, choice, Quot.sound]`**；LA14 own-sorry **2 → 0**；全文件 `nice -n 19 lake env lean Kepler/Text/LocalAuto14.lean` **RC=0 / 0 error / 0 "declaration uses sorry"**（22.4 s，7895 行）；`kit.diff` 在开工基线 `412e373a`（与收工时 HEAD `c2354ecc` 的 LA14 逐字相同，sha1 `107d0cb6…`）上 `git apply --check` **PASS**；主仓零 tracked/untracked 改动。**未新增 import、未新增 `sorry`、未改任何陈述**（两陈述程序化比对 IDENTICAL，9/11 行）。

## §1 两件状态

| 声明 | 基线行 | 交付后（theorem / body） | 证明体行 | 状态 | `#print axioms` |
|---|---|---|---|---|---|
| `zlz_wedge_boundary_p14` | 5855（sorry 5864） | 7223 / 7232–7842 | 601 行 | **闭** | `[propext, choice, Quot.sound]` |
| `ZLZTHIC_p14` | 5870（sorry 5881） | 7848 / 7859–7863 | 5 行 | **闭** | 同上 |

- 文件行数：7187 → 7895（净 +708）；`kit.diff`：**+738 / −30**。
- LA14 own-sorry：`grep -c '^\s*sorry\s*$'` = **0**（注释里 3 处 `sorry` 字样 :18/:53/:2597 不计）。
- 三个新 helper（92 行）全部 `private`、前缀 `w19_`：`w19_wedgeGeWedge`（HOL `WEDGE_GE_WEDGE` 本地私证，20 行）、`w19_azim_rhond`（`azimInFan → azim` 桥）、`w19_wedge_back`（`wedgeGe → wedgeInFanGe` 回译）。施工前全库 grep `w19_`/`w5cA19_` 零命中（无撞名）。

## §2 关键工程决定：两件陈述块的位置迁移

`zlz_wedge_boundary_p14` 的直接弹药 **`EGHNAVX` 在基线 LA14:6995**，位于原 boundary（5855）**之后**；EGHNAVX 的合取 4/5 正是 HOL 的 `affGt` 锥面两半（本波 S7 h2 / S8 h3+h6 的唯一来源），且其依赖 `MONO_AZIM_AS_BTA_I`(6556)、`w16_noWrap`(6278) 也在其后。Lean 无前向引用，故：

- 把两件**冻结陈述块原样搬到 `EGHNAVX` 之后**（新位：w19 kit 7130、boundary 7223、ZLZTHIC 7848），body 改为真实证明；
- 脚本比对：搬移前后陈述 **9/11 行 IDENTICAL**（`Evidence.md` §E6）；`_discharged`/capstone 按名字引用，位置无关。
- 这是本 diff 中唯一的块移动（删除面 30 行 = 2 条 sorry + 6 行过时 docstring + 20 行陈述（逐字重出）+ 2 个空行）；与 XIV 车道搬 `XIV_DEFORMATION` 同例，DELIVERY 记录在案。

## §3 证明路线（boundary，S0–S9）

**S0** `set w := x.1`（goal 变为 `f w t`），`x.2 = ρ w`（`w5cA7_deter_rho` 反向），`(w,ρw) ∈ FF`，`XRECQNS_UPDATE_p37` 给统一扇窗口 `e0`。
**S1/S2** `v ∈ {w,ρw,ivsw}` → `zlz_wedge_refl_p14`；`v ∈ wedge` → `zlz_wedge_open_p14`（均内部自带窗口）。
**S3** 其余 → `V ⊆ wedgeInFanGe (w,ρw)`（`h1.2`）经 `w5cA7_wedgeInFanGe_p2_eq` + `WEDGE_IN_FAN_RHOND_IVS_RHOND` 回译为 `wedgeGe 0 w (ρw) (ivsw)`；再用本地 `w19_wedgeGeWedge` 得 `azim = 0 ∨ azim = azim(ivsw)` 二歧；轨道下标 `r` 由 `LOFA_IMP_LT_CARD_SET_V` 取（`v = ρ^[r] w`）。
**S4** `r ≠ 0,1,N-1`（`ITER_CARD_MINUS1_EQ_IVS_RN1`），`1 < r`、`r < N-1`（`omega`）。
**S5** `EGHNAVX`（`v0 := w`，`vv n := ρ^[n] w`，`bta`）→ 合取 4/5。
**S6（正向，`azim = 0`）** 族 `u i := ρ^[i](ivs w)`（`u 0 = ivsw, u 1 = w, u 2 = ρw, u(r+1) = v`）。喂点：`h1` `deformation_subset_p14`；`h2` EGHNAVX 合取 4（下标 `i-1 ∈ 1..r`）；`h3/h4` `KOMWBWC`（`U = {ρ^n w | n ≤ r}`，`P = affineSpan{0,w,ρw}`，`e = cross3 w (ρw)`，`hU/hP/h0P/hUsub/he` 全部 `rfl`/私证）；`h5/h6` 逐对 `LT_CARD_MONO_LOFA`（下标塌缩）+ `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`；`h7` `zlz_azim_p14` + `w19_azim_rhond`（含 `e0` 取 min）；`h8` `INTERIOR_ANGLE1_POS` + `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS_p37`。应用 `XIV_ECAU_p14`，取**第二合取**（`f (u(r+1)) t ∈ wedgeGe 0 (f(u1)) (f(u2)) (f(u0))`），窗口 `min e0 eX`，经 `w19_wedge_back` 回译。
**S7/S8（反向，`azim = azim(ivsw)`）** `r' := N − r`（`set` + `omega` 记账）；`vv` 的周期 `LOFA_IMP_ITER_RHO_NODE_ID2`；族 `u i := ρ^[i](ivs v)`（`v = ρ^[r] w`），得 `u(r'+1) = w`、`u(r'+2) = ρw`、`u r' = ivsw`。`h3/h6` 由 EGHNAVX 合取 5（`{ρ^n w | r ≤ n < N} ⊆ affGt {0,w}{ivsw}`）；`h4/h5/h7/h8` 由 `KOMWBWC`（`U' = {ρ^n v | n ≤ r'}`，`P = affineSpan{0,w,ivsw}`，`e = cross3 v (ρv)`；`hUsub` 的 `n = r'` 回卷点 `= w` 单列）；`h9/h10` 逐对；`h11/h12` 同 S6。应用 `XIV_ECAU_BACK_p14`，取**第一合取**，窗口 `min e0 eX`，`w19_wedge_back` 回译。

结论形态全程保持 boundary 的点态窗口（每个成功支自给 `e3`；失败前提支 `⟨1, absurd⟩`），与冻结陈述一致。

## §4 公理面（逐字，`logs/final.log`）

```
'Kepler.Text.zlz_wedge_boundary_p14' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.ZLZTHIC_p14' depends on axioms: [propext, choice, Quot.sound]
```

无 `sorryAx`。`EGHNAVX`、`XIV_ECAU(_BACK)`、`KOMWBWC`、`WEDGE_IN_FAN_RHOND_IVS_RHOND` 等消费件的传递闭包由同轮 `#print axioms` 代表（`logs/final.log`），无上游 sorryAx 渗入。

## §5 删除面（kit.diff 的 30 条删除行，逐类）

1. **2 条 `sorry`**：`zlz_wedge_boundary_p14`、`ZLZTHIC_p14` 的 body。
2. **6 行过时 docstring**：boundary 的 `NEEDS: terminal deformation theory.`（2 行压 1 行式重写）+ ZLZTHIC 的 `NEEDS: the assembled zlz chain …`（4 行压 4 行式重写）。两处 docstring 均重写为已完成形态，措辞不含 `NEEDS`。
3. **20 行冻结陈述**：随 §2 的块迁移原样删除、在 `EGHNAVX` 后逐字重出（脚本 IDENTICAL）。
4. **2 个空行**：块迁移的间隔行与文件尾空行。

无其他删除；无 `import` 改动；无陈述改动。

## §6 接口注记（下游）

- `LocalConcl.ZLZTHIC_discharged := @ZLZTHIC_p14`（LocalConcl:2196–2212）是别名，**自动变实**，capstone 文件零改动；`ZLZTHIC_prop_p28/p34` 是 `def`，LA28/LA34 把 `ZLZTHIC_p14` 当证明/前提传入即可（陈述逐字同型，defeq 不受位置影响）。
- 冻结签名未变：`zlz_wedge_boundary_p14 a b V E FF f h1 h2 h3 h4`；`ZLZTHIC_p14 a b V E FF f h1 h2 h3 h4`。
- 本波未新增公共声明（3 个 helper 全 `private`），下游无需新桥；无新 import（LA14 现有 `LocalAuto37`/`AzimBridge` 面不变，未引 `Planarity`）。

## §7 风险与坑（供后续车道复用）

1. **函数级 p14/p2 桥**：`(rhoNode1 FF : V3 → V3) = rhoNode1_p2 FF` 需显式 `have hfun … := rfl`（`w5cA7_rhoNode1_eq` 是逐点式，`simp`/`rw` 无法改写 `(rhoNode1 FF)^[n]` 里的裸函数）。`hcover`/`hivs` 等迭代式命题均由 `rw [hfun]` 归一。
2. **`azimCycle_p14` vs `azimCycle_p2`**：同体 `def`，`rw` 改写参数后**不会**自动 rfl 收口，需显式 `rfl`（正向 `hconv` / 反向 `hconv` 各一处）。
3. **`cross3` coercion 形态**：`KOMWBWC` 的 `hposX` 是 `(crossProduct a.ofLp b.ofLp) ⬝ᵥ e.ofLp`，goal 是 `(cross3 a b).ofLp ⬝ᵥ …`；`simpa [hfun, Function.iterate_one, cross3]` 才能收口（`cross3` 必须进 simp 集）。
4. **`abs_lt` 方向**：boundary 结论是区间式 `-e < t ∧ t < e`（`abs_lt.mpr`），而 `zlz_azim` 给的是 `|t| < e2`（`abs_lt.mp`）；两个 `refine` 的 `ht` 形态不同，不可混用。
5. **`Set.Icc` 成员必须先拆分量**：`omega` 看不见 `i ∈ Set.Icc a b` 内部，需先 `have hi1 : a ≤ i := hi.1`、`have hir : i ≤ b := hi.2`，否则 `omega` 报与 `r/N` 无关的反例。
6. **`EGHNAVX` 只用合取 4/5**：`π` 半边（`interiorAngle1 = π`）本波不需要，`h4r.1`/`h5r.1` 未消费。
7. **`r = 0` 支**：`XIV_ECAU` 冻结陈述无 `1 ≤ r`，但 boundary 的正向支由 `hr0/hr1/hrN1` 已把 `r` 钉在 `2 ≤ r ≤ N-2`，无需空模式分叉。
8. **窗口**：boundary 每个成功支最终都取 `min e0 eX`（`e0` 扇转移窗口来自 `XRECQNS_UPDATE_p37`，`eX` 来自 XIV；`zlz_azim` 内部窗口再乘一次）—— S6 h7/h11 内部即 `min e0 e2`，收尾再 `min e0 eX`。

## §8 预算自报

约 **80 次工具调用 / 约 50 分钟**（侦察阅读 ~15 min、施工 + 8 轮单文件编译 ~25 min、交付 ~10 min；每轮编译 20–28 s）。2-strike 记录：`zlz_wedge_boundary` **未触发止损**——首版骨架一次 RC=0（仅剩分支 stub），正向支 2 轮局部修复（p2/p14 元组、`abs_lt` 方向、KOMWBWC 复用），反向支 3 轮局部修复（`0<r` vs `1<r`、`iterate_succ_apply'`、`rw` 方向、`hposK'` 解构、`cross3` coercion）；未换路线、未搬 sorry、未造边。未跑 `lake build` / `auto_gate.sh` / 官方地图仪器；并发 ≤ 2（实际单线程）。

## 产物位置

- `~/c17_backup/lane_snapshots/la14-boundary-w18/DELIVERY.md`（本文件）
- `…/Evidence.md`（原始证据：基线、编译、公理面、apply-check、陈述比对、删除面）
- `…/Work.lean`（w19 kit + 两件证明 + 审计块，逐字自交付文件；含说明头）
- `…/kit.diff`（**+738 / −30**；路径 `a/lean/Kepler/Text/LocalAuto14.lean`，自仓根 `git apply`）
- `…/LocalAuto14.lean`（交付后全文，7895 行）与 `…/LocalAuto14.base.lean`（= HEAD 版本，sha1 `107d0cb6…`）
- `…/logs/`（`c1`–`c12_audit` 迭代日志、`final.log`（全绿终局 + 全量 `#print axioms`）、`final.time`）
