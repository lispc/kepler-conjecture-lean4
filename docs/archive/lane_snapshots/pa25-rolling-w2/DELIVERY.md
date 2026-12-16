# DELIVERY — lane pa25-rolling-w2

- 日期：2026-11-05
- 基线：主仓 HEAD `b3714b64`（w1 终稿；PA25 13,553 行 / 35 裸 `sorry` / 36 编译器
  `declaration uses 'sorry'` 警告；基线文件 MD5 `9dc8991319977bbc9717932fc432477e`，
  主仓后续 HEAD 前进不影响 patch，已用 HEAD 字节正向 apply 复现终稿 MD5）
- 工作副本：`/tmp/pa25-rolling-w2/repo`（APFS clone 主仓含 `.lake`；主仓 tracked
  文件零改动）
- 终稿：`lean/Kepler/Text/PackingAuto25.lean`，**MD5 `fc6774a5d0a6cb7361fdd328ea909e7a`**，
  **13,777 行 / 30 裸 `sorry` / 31 编译器 sorry 警告**
- patch：`patch.diff`（相对 `b3714b64`，只含 PA25），**+239 / −15**

## 1. 本波闭合 5 件（全部 `#print axioms` = 标准三，零 sorryAx）

| # | 定理 | 终稿行 | 证明行数 | 锥内 | hnl 消费 | 证法一句话 |
|---|---|---|---|---|---|---|
| 1 | `real_model_cell23` | 12229 | 100 | **Y（锥内直源）** | 语句带 hnl，消费（`CC_3_PROPS` 等） | `CC_3_PROPS` 取两 cc 胞 bump=0 → `CC_3_SUM_fn` 把 `gg_mcell` 拆成 A+B+rest → rest 逐胞非负：k≤1 `EDGE_IMP_K2` 撞 edgeX 空、k=2 `TSKAJXY_2`、k=3 `TSKAJXY034W2.p21h_cell3_branch`、k≥4 撞 `hno4`，gammaX≥0 后统一 `GAMMAX_NO_BETA`（k<4 bump=0） |
| 2 | `CC_2_PROPS` | 12073 | 65 | N | 语句带 hnl，**证明零消费**（`have _ := hnl` 仅消 linter） | `MCELL2_DIHX` + `DIHV_EQ_DIH_Y_4PT_B` + 公开 `notcoplanar_imp_notcollinear_fan` 把 `dihX` 接到 `dihY`；`GAMMAX_GAMMA2_X` 给 gammaX 闭式；`bank_GRKIBMPAV2_proof` 给 `0.008 < gamma2`；`pair_eq_pair_iff` + `DIHX_SYM` 对齐茎序；`MCELL2_DIHX_POS` 给正性 |
| 3 | `HL_IMP_BARV` | 13725 | 50 | N | **hnl-free 语句与证明** | 拆 `ul = [u0,u1,u2,u3]`；短前缀经 `p25rpi_init_shift` 转给 `hb : barV V 2`；全长前缀 = `ul`，`p25rpi_vor4_affDim0`（非共面 + 半径 < √2 ⇒ voronoi 面为外心单点）给 `affDim = 0` |
| 4 | `LEAF_RANK_GRUTOTI` | 13617 | 16 | N | **hnl-free 语句与证明** | 逐 i 用 `LEAF_RANK_REUHADY` 把 `azim_mcell` 化为 `azim`，再套已证 `ORDER_AZIM_SUM2Pi0`（扇形和 = 2π） |
| 5 | `TSKAJXY_3` | 3236 | 5 | N | 语句带 hnl，消费 `hnl.1`（bank 条件件） | 直接 `TSKAJXY034W2.p21h_cell3_branch` + `cell3_from_ineq_thm hnl.1`；`mcell3 = mcell 3` 由 `BumpP4.MCELL3` |

> 说明：第 5 件不是 hnl-free 结果，而是「PA21 已装好的 3-胞 capstone 的 3 行导出」
> （INVENTORY 原估 150 行）。第 2/3/4 件为真正的 hnl-free 核心（第 2 件语句虽带
> hnl，证明未触碰其内容）。

### 探针（`logs/probe_w2.log`，EXIT=0）

```
'Kepler.Text.real_model_cell23' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.CC_2_PROPS' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.HL_IMP_BARV' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.LEAF_RANK_GRUTOTI' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.TSKAJXY_3' depends on axioms: [propext, choice, Quot.sound]
```

另探 16 个被消费上游件（`CC_3_SUM_fn`/`CC_3_PROPS`/`GAMMAX_NO_BETA`/
`GAMMAX_GAMMA2_X`/`bank_GRKIBMPAV2_proof`/`TSKAJXY_2`/
`TSKAJXY034W2.p21h_cell3_branch`/`cell3_from_ineq_thm`/`ORDER_AZIM_SUM2Pi0`/
`LEAF_RANK_REUHADY`/`notcoplanar_imp_notcollinear_fan`/`DIHV_EQ_DIH_Y_4PT_B`/
`MCELL2_DIHX`/`MCELL2_DIHX_POS`/`CRITICAL_WEIGHT_POS_LE`/`FINITE_EDGE_X2`），
全部标准三。

## 2. PA25 own-sorry before/after（两个口径）

| 口径 | before（`b3714b64`） | after | Δ |
|---|---|---|---|
| `grep -cE '^\s+sorry\s*$'`（裸 sorry 行） | **35** | **30** | −5 |
| 编译器 `declaration uses 'sorry'` 警告（含 `def ox3q1hP25 : Prop := sorry`） | **36** | **31** | −5 |
| 文件行数 | 13,553 | 13,777 | +224 |

## 3. 锥内进度（18 → 17）

| 状态 | 件 |
|---|---|
| ✅ 本波闭 | `real_model_cell23`（w2 首选，锥内直源） |
| 剩（17） | `cc_prep_model_data`、`pkLeafRankCriticalEdge`、`real_model_gckb`、`real_model_sum_azim`、`real_model_quqy`、`real_model_quqy_sym`、`real_model_gamma10`、`real_model_gamma11`、`real_model_gamma8`、`real_model_gamma8b`、`real_model_gr`、`real_model_pema`、`real_model_pemb`、`real_model_txq`、`real_model_tew` |
| ⛔ 阻塞 | `real_model_ox3q1h_merge`（语句引用 `ox3q1hP25 := sorry` 定义） |
| ⛔ DEF-FIX | `ox3q1hP25`（`:90` 定义体 sorry；章程冻结） |

锥外本波另闭 4 件（不计锥）：`CC_2_PROPS`、`HL_IMP_BARV`、
`LEAF_RANK_GRUTOTI`、`TSKAJXY_3`。

## 4. patch 面（`patch.diff`）

- 范围：仅 `lean/Kepler/Text/PackingAuto25.lean`；**+239 / −15**。
- 删除面 = **4 行裸 `sorry`**（`CC_2_PROPS`/`HL_IMP_BARV`/`real_model_cell23`/
  `TSKAJXY_3` 体位）+ **11 行 GRUTOTI 声明块搬迁**（含其原 `sorry` 与尾随空行，
  见下）；零结构行删除、零陈述变更。
- **`LEAF_RANK_GRUTOTI` 声明位置搬迁**：原名在 `:2760`（`LEAF_RANK_BIJ` 与
  `LEAF_RANK_GG_SUM` 之间），依赖 `ORDER_AZIM_SUM2Pi0`（本文件尾部 `:13500` 区），
  Lean 同文件禁止前向引用，故整块（docstring + 签名 + 证明）原样移到
  `ORDER_AZIM_SUM2Pi0` 之后（终稿 `:13617`）。**签名逐字未动**（`cmp` 见下）。
- 新增行禁词扫描：`sorry|admit|native_decide|axiom` **0 命中**。
- 可逆校验：`git apply --check --reverse patch.diff` → `REVERSE_OK`
  （`logs/patch_reverse_check.log`）。

## 5. 陈述冻结（`logs/statement_cmp.log`）

对 5 件逐字比对 `PA25.orig.lean`（HEAD 字节）vs 终稿：

```
real_model_cell23: IDENTICAL
CC_2_PROPS: IDENTICAL
HL_IMP_BARV: IDENTICAL
LEAF_RANK_GRUTOTI: IDENTICAL
TSKAJXY_3: IDENTICAL
RESULT=PASS
```

## 6. 编译验证（整文件、逐波打绿）

| 日志 | 内容 | EXIT | error | sorry 警告 |
|---|---|---|---|---|
| `logs/baseline.log` | HEAD 字节基线 | 0 | 0 | 36 |
| `logs/check1.log` | +`real_model_cell23` | 0 | 0 | 35 |
| `logs/check2.log` | +`CC_2_PROPS` | 0 | 0 | 34 |
| `logs/check3.log` | +`HL_IMP_BARV` | 0 | 0 | 33 |
| `logs/check4.log` | +`LEAF_RANK_GRUTOTI`（搬迁后）+`TSKAJXY_3` | 0 | 0 | 31 |
| `logs/check_final.log` | 终稿字节（MD5 `fc6774…`） | 0 | 0 | 31 |

全程 `nice -n 19 lake env lean -o <workdir>/*.olean`，单进程；未跑 `lake build`、
未跑闸、未跑地图仪器；主仓零改动（`.lake` 仅在 w2 工作副本内更新 olean 供探针）。

## 7. 关键侦察结论（给 w3）

1. **`LEAF_RANK_BIJ` 已降为两件套**：满射 = 已证 `MCELL_IN_WEDGE`（:2570，直接
   给 `∃ i<n, X ⊆ wedgeGe …`）；**单射 = 仍 sorry 的 `MCELL_WEDGE_UNIQUE`**
   （:2448）。即 BIJ 的剩余实质工作就是 wedge 唯一性，落地后 BIJ <40 行装配。
2. **`CC_2_PROPS` 的 dih 桥不需要 `AFF_DEP_COPLANAR`**：公开件
   `PlanarityNotCut.notcoplanar_imp_notcollinear_fan`（:2298）一行给出
   `¬Coplanar {x,v,u,w}` ⇒ 三组三元组非共线，绕开 4 点 ncard=4 的构造。
3. **`TSKAJXY_3` 已由 PA21 `TSKAJXY034W2.p21h_cell3_branch`（:10233）装好**，
   本波 3 行收口（原估 150 行）。
4. **`leaf_CIHTIUM` 可降为 ~15 行 bank 投影**：`bank_CIHTIUM`（PA21:251）+
   `LEAF_DOMAIN` + `mi_eta_y_sym` + `mi_eta_y_nn`（属 hnl 条件件，非 hnl-free）。
5. `CC_3_AZIM_LT_PI_COPLANAR` 的私有件已定位：`Planarity.lean:2272`
   `azim_eq_0_or_pi_of_coplanar`（private，含 zOf/affineSpan 组合子 ~100 行）。

## 8. 一段话结论

PA25 由 13,553 行 / 35 裸 sorry 降至 13,777 行 / 30 裸 sorry（编译器口径 36→31），
本波闭合 5 件：锥内首选 `real_model_cell23`（`CC_3_SUM_fn` 3-胞拆分 + rest 逐胞
k=2/k=3 非负 + k≤1/k≥4 排除，全链条零 sorryAx），锥外 `CC_2_PROPS`（
`dihX↔dihY` 桥走公开 `notcoplanar_imp_notcollinear_fan`，证明 hnl-free）、
`HL_IMP_BARV`（四元 voronoi 面外心单点）、`LEAF_RANK_GRUTOTI`（
`LEAF_RANK_REUHADY` + `ORDER_AZIM_SUM2Pi0`，hnl-free）、`TSKAJXY_3`（3 行消费
PA21 capstone）。五件 `#print axioms` 均为标准三，陈述切片逐字一致（`RESULT=PASS`），
`patch` +239/−15 且新增行零禁词；GRUTOTI 因 Lean 无前向引用做了声明位置搬迁
（签名未动）。w3 建议按 `WORKORDER-w3.md`：先做 `MCELL_WEDGE_UNIQUE` → `LEAF_RANK_BIJ`
→ `LEAF_RANK_GG_SUM`（全 hnl-free 链），再回锥内重件。
