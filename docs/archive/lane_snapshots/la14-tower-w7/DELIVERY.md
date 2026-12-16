# DELIVERY — lane `la14-tower-w7`（LA14 波 7：扇词汇表桥 + ZLZTHIC 主箭头）

- 基线 HEAD：`082e54b0`（内含 w6 落库；`lean/Kepler/Text/LocalAuto14.lean`
  own-sorry = 26，sha256 `39b434277abc9199718ab821401c7291c7e5fbccc226c8af2c136ac103788655`）。
- 工作区 `/tmp/la14-tower-w7/`；主仓 **tracked 零改动**（`git status --porcelain` 空）。
- 全程 standalone `lean`（禁 `lake build` / `auto_gate` / 官方地图）；`nice -n 19`；
  自有 lean 并发 = 1。`LEAN_PATH` 取自 `lake env printenv LEAN_PATH`。
- 交付物落 `~/c17_backup/lane_snapshots/la14-tower-w7/`。

## 0. 一句话结论

**扇词汇表桥建成**（`LocalFan` LA1 编码 ↔ `localFan_p2` LA2 编码，21 条 `w5cA7_*` 私助件，
每条有定义展开或已证引理锚），并借此**闭掉四巨人之一 `zlz_generic_p14`**；
本波 own-sorry **26 → 16**（新闭 10 件，全部 `#print axioms` 恰标准三）。
`ZLZTHIC_p14` 主箭头**未闭**：剩余 `zlz_reduction` / `zlz_azim` / `zlz_wedge_boundary`
三件的阻塞已定位到两个硬源——`XRECQNS_UPDATE`（LA37 sorry 巨人，`Deformation.XRECQNS`
全仓 ABSENT）与 LA6 四个 sorry 巨人 + 612 行边界巨人；按「禁 sorry 搬移」纪律不入库。

## 1. 只读侦察（HEAD `082e54b0`）

### 1.1 三个 ABSENT 引理的现状（全仓 `grep`）

| HOL 名 | 全仓现状 | 本波处置 |
|---|---|---|
| `LOCAL_FAN_IMP_FAN` | 无同名声明；仅 LA37/LA31 注记提及 | **Lean 侧由定义直接消解**：`LocalFan V E FF := ∃ hfan : FAN 0 V E, …`，`h.1` 即 `FAN 0 V E`（桥 (b) 的输入） |
| `REAL_CONTINUOUS_ATREAL_AZIM_COMPOSE` | **ABSENT**（仅 LA21:996 的 DISCHARGES 注记） | 阻断 `XIV_DEFORMATION`（XIV 链全部下游 → `zlz_wedge_boundary`） |
| `EGHNAVX` | **ABSENT** 一般形；LA18 只有 scs 特化 `EGHNAVX_COLL_SCS_p18` / `EGHNAVX_SCS_p18` | 阻断 `zlz_wedge_boundary` |

### 1.2 桥点（关键勘误）

w6 侦察档指向 `LocalAuto31:892` / `LocalAuto37:696` 的桥。实际核实：

- **canonical 实现是 `Kepler.Text.AzimBridge:1251` 的
  `localFan_p2.of_LocalFan_noIso : LocalFan V E FF → (∀ v∈V, ∃ w, {v,w}∈E) → localFan_p2 V E FF`**；
  LA31 的 `w5cC_lf2_of_LocalFan` 与 LA37 的 `w5cB5_to_localFan_p2` 都只是各文件的
  **private 本地副本**（且后者经 p3 绕行）。
- `AzimBridge` 的 import 锥 = LA1 + LA2 + LA3 + LA4 + SphereKit，**不含 LA14** → 无环；
  LA14 直接 `import Kepler.Text.AzimBridge` 即可复用，无需引入 LA31/LA37 的大体量。
- `localFan_p2` 词汇表定理的宿主：LA5（结构/rho/EE/decompose）、LA6（ivs/wedge
  giants）、LA7（`LOCAL_FAN_NOT_EMPTY_FF`）、LA3（`LOCAL_FAN_FINITE_FF`）、
  LA9（`PROPERTIES_GENERIC_LOCAL_FAN_p9`）、PackingAuto12（`AFF_GE_2_2`）。
- 本波新增 imports（+5）：`AzimBridge`、`LocalAuto5`、`LocalAuto6`、`LocalAuto9`、
  `PackingAuto12`。全部不在 LA14 的下游（仅 `LocalConcl` import LA14），无环。

### 1.3 四巨人（`ZLZTHIC` 直接前置）状态

| 巨人 | HOL 体量 | w7 后状态 | 剩余硬阻塞（逐条） |
|---|---|---|---|
| `zlz_reduction_p14` | 246 行 | ✗ | **`XRECQNS_UPDATE`**（LA37:2110 仍 sorry，`Deformation.XRECQNS` 全仓 ABSENT）；有限性/Skolem 组件（`LOCAL_FAN_FINITE_FF`/`LOCAL_FAN_NOT_EMPTY_FF`/`LOFA_IN_E_IMP_IN_FF`/`HAS_SIZE_2_EXISTS2`/`Set.exists_min_image`）均已可用 |
| `zlz_generic_p14` | 155 行 | **✅ 本波闭** | — |
| `zlz_azim_p14` | 188 行 | ✗ | **`XRECQNS_UPDATE`**（同上）+ **LA6 四件仍 sorry**：`LOCAL_FAN_IVS_IN_V` / `LF_AZIM_CYCLE_EQ_IVS_ND` / `AZIM_IN_FAN_RHOND_IVS_RHOND` / `LOFA_IMP_EE_TWO_ELMS_INS_ND`。其余上游（`WNWSHJT`/`LOFA_IMP_INANGLE_EQ_AZIM`/`deformation_rho`/`deformation_ivs`）本波已闭 |
| `zlz_wedge_skolem_p14` | 78 行 | ✅（w6 闭） | — |
| `zlz_wedge_boundary_p14` | **612 行** | ✗ | 需 `zlz_azim`/`zlz_wedge_refl`/`zlz_wedge_open`/`XIV_ECAU`/`XIV_ECAU_BACK` + 3 ABSENT（`CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS` / `IN_AFFINE_KY_LEMMA1` / `EGHNAVX`）；2-strike 止损，不在本波预算内 |

## 2. 桥引理表（21 条 `private theorem w5cA7_*`）

`§0.5` 扇词汇表桥（14 条）+ `§1` 几何/连续性辅助（7 条）。每条的锚 = 定义展开
（`rfl`）或已证仓库引理；**无新公理、无造边**。

| # | 引理 | 陈述（简） | 锚 / 证明路线 |
|---|---|---|---|
| 1 | `w5cA7_hedge_of_LocalFan` | `LocalFan → ∀ v∈V, ∃ w, {v,w}∈E` | `LocalFan` 的 2-正则合取（`ee v E).ncard = 2`）+ 空集基数矛盾 |
| 2 | `w5cA7_localFan_p2` | `LocalFan → localFan_p2` | AzimBridge `localFan_p2.of_LocalFan_noIso` + #1 |
| 3 | `w5cA7_rhoNode1_eq` | `rhoNode1 FF v = rhoNode1_p2 FF v` | `rfl`（两者 body 逐字相同：`Classical.epsilon (·,·)∈FF`） |
| 4 | `w5cA7_ivsRhoNode1_eq` | `ivsRhoNode1 = ivsRhoNode1_p2` | `rfl` |
| 5 | `w5cA7_interiorAngle1_eq` | `interiorAngle1 x FF v = interiorAngle1_p2 x FF v` | `rfl` |
| 6 | `w5cA7_azimInFan_p2_eq` | `FAN → dart → azimInFan = azimInFan_p2` | `EE_elim`（LA2）+ `AZIM_CYCLE_EQ_SIGMA_FAN_ALT`（LA2）+ `sigmaFan` 的 `{p}` 分支同构；dart 条件不可去（off-fan 两 body 发散） |
| 7 | `w5cA7_wedgeInFanGe_p2_eq` | `FAN → dart → wedgeInFanGe = wedgeInFanGe_p2` | 同 #6（负分支两边都是 `univ`） |
| 8 | `w5cA7_mem_dart_of_face` | `x ∈ FF → x ∈ dart1OfFan` | AzimBridge `localFan_data` 的 `FF ⊆ dart1OfFan` 槽 |
| 9 | `w5cA7_rho_mem_FF` | `v∈V → (v, rhoNode1 FF v) ∈ FF` | LA5 `LOCAL_FAN_RHO_NODE_PROS .1` + #3 |
| 10 | `w5cA7_ivs_mem_FF` | `v∈V → (ivsRhoNode1 FF v, v) ∈ FF` | LA5 `EXISTS_INVERSE_OF_V` + `IVS_RHO_NODE1_DETE` + #4 |
| 11 | `w5cA7_deter_rho` | `(v,w)∈FF → rhoNode1 FF v = w` | LA5 `DETER_RHO_NODE` + #3 |
| 12 | `w5cA7_deter_ivs` | `(vv,v)∈FF → ivsRhoNode1 FF v = vv` | LA5 `IVS_RHO_NODE1_DETE` + #4 |
| 13 | `w5cA7_v_ne_zero` | `u∈V → u ≠ 0` | LA5 `FAN_IMP_V_DIFF` 作用于 `LocalFan.1`（= HOL `LOFA_IMP_V_DIFF`） |
| 14 | `w5cA7_inangle_eq_azimInFan_p2` | `interiorAngle1_p2 0 FF v = azimInFan_p2 (v,rho v) E` | LA9 private `p9_inangle_eq_azimInFan` 的本地重证（LA5 全套：`RHO_NODE_PROS2`/`EE_TWO_ELMS`/`AZIM_CYCLE_TWO_POINT_SET`/`SELF_CYCLIC_IMP_BIJ`/`LOFA_DETERMINE_AZIM_IN_FA`） |
| 15 | `w5cA7_not_coll_cross_left` | `¬Coll {0,v,w} → ¬Coll {0, v×w, v}` | `cross3_dotL` 正交性 + `smul_of_collinear0_p14` |
| 16 | `w5cA7_not_coll_cross_right` | `¬Coll {0,v,w} → ¬Coll {0, v×w, w}` | 同 #15（`cross3_dotR`） |
| 17 | `w5cA7_mem_affLt_ray0` | `affLt {0}{u} = {t•u : t<0}`（`u≠0`） | LA9 `AFF_LT_1_1_p9` |
| 18 | `w5cA7_mem_affGe_pair_of_coeff` | 非负系数 `c•v+d•w → affGe {0}{v,w}` | TopologyFan `mem_affGe_singleton_pair` |
| 19 | `w5cA7_affGe_axis_decomp` | `affGe {0,n}{v,w}` = `{b•n+c•v+d•w : c,d≥0}` | PackingAuto12 `AFF_GE_2_2`（4 权重形式） |
| 20 | `w5cA7_wedge_compl` | `z∈wedge 0 (v×w) w v ↔ z∉affGe {0,v×w}{v,w}` | PackingAuto18 `WEDGE_GE_COMPLEMENT` + 本波 `wedge_ge_cross_p14` |
| 21 | `w5cA7_wedge_persist` | 4 条连续曲线上的 wedge 持久性（曲线版 `NHCXLRV`） | `w5cA3_continuousAt_azim` + `Metric.continuousAt_iff` 三窗口 + `min` 合并 |

> 命名注记：`Kepler.Text.wedge`（PackingAuto15）与 `Kepler.Geom.wedge`（Geom/Azim.lean）
> body 逐字相同（defeq）；`WEDGE_GE_COMPLEMENT` 落在 `Kepler.Text.wedge`，桥 #20 用
> `Iff.rfl` 过桥，未引入重复定义。

## 3. 本波闭件（10 件，逐件证据）

| # | 件（`Work.lean` 行） | 证明要点 | 直接依赖（本波后全为标准三） | `#print axioms` |
|---|---|---|---|---|
| 1 | `wedge_ge_cross_p14` (1074) | `azim_lt_pi_cross` 的正向 + `((v×w)×v)·w = (v×w)·(v×w) > 0` + `WEDGE_GE_EQ_AFF_GE` | 本文件 `azim_lt_pi_cross`/`cross3_ne`/`inner_cross3_*` | 标准三 |
| 2 | `generic_alt_p14` (1305) | 补集刻画 `wedge_compl`；空交 ⟺ `¬Cop ∨ -u∉slab`；两方向都化到 `affGe {0,n}{v,w}` 的系数形（`b=0` 靠 `CROSS_DOT_COPLANAR` 消轴向） | 本波 #17-#20 + LA5 `CROSS_DOT_COPLANAR` + PackingAuto12 `AFF_GE_2_2` | 标准三 |
| 3 | `NHCXLRV_p14` (2699) | 三窗口交接（`0<A`、`A<c`、`c<B`）+ `azim` 连续性；负支用 `azim` 定义直接给 `=0` | 本文件 `w5cA3_continuousAt_azim`/`w5cA2_*` | 标准三 |
| 4 | `NHCXLRV_ALT_p14` (2771) | 把 `w1,w2,w0,v` 的 `f _ 0 = _` 重写后直接消 `NHCXLRV` | #3 | 标准三 |
| 5 | `WNWSHJT_p14` (2787) | 单窗口 `|B−B0| < π−B0` | `w5cA3_continuousAt_azim` | 标准三 |
| 6 | `LOFA_IMP_INANGLE_EQ_AZIM_p14` (2820) | 两边分别过桥到 p2 词汇表（#5、#6），再消 p2 点态等式 #14 | #2,#5,#6,#14 | 标准三 |
| 7 | `deformation_rho_node1_equivariant1_p14` (2838) | 像 dart 成员 + `DETER_RHO_NODE`（p2） | #8,#9,#11 | 标准三 |
| 8 | `deformation_ivs_rho_node1_equivariant1_p14` (2852) | 像 dart 成员 + `IVS_RHO_NODE1_DETE`（p2） | #8,#10,#12 | 标准三 |
| 9 | `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14` (3185) | LA9 `PROPERTIES_GENERIC_LOCAL_FAN_p9` 直消（`Generic` 与 `generic_p2` 定义同 body） | #2 + LA9 p9 | 标准三 |
| 10 | **`zlz_generic_p14` (2985)** | 巨人：`Deformation` 的 5 个组件与 `CONVEX_LOFA_IMP_LO`；`HOL` 的 `NONCOLLINEAR_OPEN` 用 `cross3·cross3` 标量曲线替代；`e3` 分两支（`NONPLANAR_OPEN` / `wedge_persist`）；`e1,e2,e3` 取 `min`；反向消 `generic_alt` | #1,#2,#3,#6-#16,#21 + `NONPLANAR_OPEN` | 标准三 |

- own-sorry：**26 → 16**（`grep -cE '^ *sorry *$'`）。
- 新私助件：21 条，全部 `w5cA7_*`。
- 删除面：**10 行 `sorry`**，无任何其它删除；公开 theorem 陈述行逐字未动
  （`PROPERTIES` 的证明体曾写成 `:=` 直证，已改回 `:= by` 保持陈述行原样）。

## 4. 主箭头 `ZLZTHIC_p14`

- 组装体（沿用 w6 的 10 行）在 `probes/mainarrow_axioms_w7.lean`，整文件 **RC=0 / 0 error**：
  ```
  zlz_reduction_p14 a b V E FF f h1 h2 h3 h4
    (zlz_generic_p14 a b V E FF f h1 h2 h3)
    (zlz_wedge_skolem_p14 V E FF f h1
      (zlz_wedge_boundary_p14 a b V E FF f h1 h2 h3 h4))
    (zlz_azim_p14 a b V E FF f h1 h2 h3 h4)
  ```
- `#print axioms Kepler.Text.ZLZTHIC_p14` =
  `[propext, sorryAx, Classical.choice, Quot.sound]`
  → 仍吃 `zlz_reduction`/`zlz_azim`/`zlz_wedge_boundary` 三处 sorry，**不计闭、不入 kit**。
- 结论：主箭头**未闭**；`ZLZTHIC_p14` 保持 `sorry`（禁 sorry 搬移）。

## 5. 公理面原文（`logs/w7_r25_axioms.log`）

```
'Kepler.Text.zlz_wedge_skolem_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LOFA_IMP_INANGLE_EQ_AZIM_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.deformation_rho_node1_equivariant1_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.deformation_ivs_rho_node1_equivariant1_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.NHCXLRV_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.NHCXLRV_ALT_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.WNWSHJT_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.wedge_ge_cross_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.generic_alt_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.zlz_generic_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. 验证底线

| 项 | 值 |
|---|---|
| `Work.lean` standalone（`logs/w7_r24_final.log`） | **RC=0 / 0 error / 16 sorry** |
| 基线（`logs/w7_r0_baseline.log`） | RC=0 / 0 error / 26 sorry |
| `git apply --check kit-w7.diff`（主仓 root） | **APPLY-CHECK PASS** |
| `patch -p1` 复现（`repro2/`） | **REPRO IDENTICAL**（与 `Work.lean` `cmp` 无差） |
| diff 删除面 | 恰 **10 行 `sorry`** |
| diff 体量 | +722 / −10 |
| 主仓 `git status --porcelain` | **空**（零 tracked 改动、无新增未跟踪文件） |
| `kit-w7.diff` sha256 | `c07ddac80eff19bf409a4cfb8b64310c572ff4b8569159a1143ac45c8d45554f` |
| `Work.lean` sha256 | `d7526151faa88f07307bcc2ef478d1ff874c16a05b2739026695470e7655f381` |
| `Head.lean` sha256 | `39b434277abc9199718ab821401c7291c7e5fbccc226c8af2c136ac103788655` |

## 7. 预算自报

- 工具调用 ≈ 100/120；wall ≈ 50m/3h（18:47 起，19:36 收）。
- 编译批次 ≈ 25（基线 1 + imports 探针 1 + LA9 探针 1 + 主线 r1-r24 + 公理 2 + 主箭头 1），
  全部 `nice -n 19`、自有并发 1；零 `lake build`、零 `auto_gate.sh`、零官方地图。
- 主仓零写入。

## 8. 风险 / 边界

1. **import 变更（+5）**：LA14 现在传递引入 LA9 / PackingAuto12，下游（`LocalConcl` 及
   更上层）需在合并后重建 olean；本波只在 standalone 下验证了 LA14 自身。
2. **桥的条件面**：`rhoNode1`/`ivsRhoNode1`/`interiorAngle1` 是 definitional 相等；
   `azimInFan`/`wedgeInFanGe` 的桥**必须带 FAN + dart 前提**（off-fan 两 body 发散），
   使用方不要把 #6/#7 当无条件重写。
3. **下一主瓶颈**：`XRECQNS_UPDATE`（LA37）是 `zlz_reduction`+`zlz_azim`+`zlz_wedge_refl`/
   `open` 的共用硬阻塞，建议下一波专攻这一件（`Deformation.XRECQNS` 全仓 ABSENT，
   按 HOL `deformation.hl:1011-1036` 移植）。
4. **LA6 四件 sorry**（`LOCAL_FAN_IVS_IN_V` 等）是 `zlz_azim` 的第二硬阻塞；其中
   `LOCAL_FAN_IVS_IN_V` 已可由 LA6 的 `ITER_CARD_MINUS1_EQ_IVS_RN1` +
   `LOCAL_FAN_ITER_RHO_NODE_IN_V` 一行化（本波未动 LA6，留给下波）。
5. **XIV 链**仍缺 `REAL_CONTINUOUS_ATREAL_{AZIM,DIHV}_COMPOSE`（全仓 ABSENT），
   阻断 `XIV_DEFORMATION`/`XIV_ECAU`/`XIV_ECAU_BACK`/`zlz_wedge_boundary`。
6. `zlz_generic` 的证明用了 `PackingAuto12.AFF_GE_2_2`；若未来要削减 import 锥，
   可把 #19 改为本地 `Affsign` 展开（`mem_affGe_singleton_pair` 的 4 点版）。
