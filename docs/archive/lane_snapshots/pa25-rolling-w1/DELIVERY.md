# DELIVERY — lane pa25-rolling-w1 (2026-11-05, 基线 HEAD `6fd126d8`, PA25 13,391 行 / 39 bare sorry)

文件：`lean/Kepler/Text/PackingAuto25.lean`（唯一改动 tracked 文件）
- 工作副本：`/tmp/pa25-rolling-w1/repo`（APFS clone 主仓含 `.lake`）
- 终稿 MD5：`9dc8991319977bbc9717932fc432477e`，13,553 行
- patch：`patch.diff`，**+168 / −6**；删除面 = **4 行裸 `sorry`**（四枚闭合体位）
  + **2 行 MCELL3_DOMAIN 的 NEEDS 注释**；零结构行删除、零陈述变更
  （四件 `theorem NAME … := by` 签名逐字未动，`cmp` 见 `logs/statement_cmp.log`）。
  新增行禁词扫描：`sorry|admit|native_decide|axiom` **0 命中**。

## 1. 本波闭合 4 件（全部 `#print axioms` = 标准三，零 sorryAx）

| # | 定理 | 终稿行 | 证明行数 | 证法一句话 | axioms |
|---|---|---|---|---|---|
| 1 | `MCELL3_DOMAIN` | 3156 | 75（含注释） | mcell3 非空 ⇒ `hl (trunc 2) < √2`；三点叶 = `barV 2` + 半径；`GBEWYFX` 非共线、`OAPVION2_concl` + 三角不等式给三边 `< 2√2`、packing 给 `≥2`、`RADV_ETAY` 给 `eta_y = R < √2` | 标准三 |
| 2 | `pkLeafRankAzimPointwise` | 9340 | 4 | `intro i; exact LEAF_RANK_REUHADY V [u0,u1] w0 n f i hn hp hs hsize hnc hr`（`elV [u0,u1] 0/1` 与 `u0/u1` 定义性同体） | 标准三 |
| 3 | `CC_3_SUM_SET` | 11974 | 46 | `NO_4CELL_IMP_K3` 给两 cc 胞入楔/互异；`p25m_cc3_wit(_b)` + `STEM_EDGEX` + `CC_CELL_IN_MCELL_SET` 给 mcellSet/edgeX 成员；集合 `ext` 三分支 | 标准三 |
| 4 | `CC_3_SUM_fn` | 12035 | 17 (+20 私件) | `CC_3_SUM_SET` + 两次 `setSum` 单点插入（新私件 `p25w1_setSum_insert` / `p25w1_setSum_insert_insert`），rest 有限性由 `FINITE_EDGE_X2` 下取 | 标准三 |

探针原文（`logs/probe_w1.log`）：
```
'Kepler.Text.MCELL3_DOMAIN' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pkLeafRankAzimPointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.CC_3_SUM_SET' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.CC_3_SUM_fn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LEAF_RANK_REUHADY' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
```

要点：
- **`CC_3_SUM_SET`/`CC_3_SUM_fn` 的证明体内零 `hnl` 消费**（语句保留
  `hnl` 参数未动；私有核心 hnl-free，符合 hnl 铁律）。
- **`MCELL3_DOMAIN` 是独立证明**，不是把后段 `LEAF_DOMAIN` 前移或拷贝：
  只用 `GBEWYFX`/`OAPVION2_concl`/`p25_not_affdep3`/`RADV_ETAY`（均在
  :3156 之前）+ `BARV_SUBSET`/`Packing.dist_ge_two`。
- `pkLeafRankAzimPointwise` 为 **TSV e2e 锥内直源**（parent `LEAF_RANK_PROPS`）。

## 2. own-sorry before/after（两个口径）

| 口径 | before | after |
|---|---|---|
| `grep -cE '^\s+sorry\s*$'`（裸 sorry 行） | **39** | **35** |
| 编译器 `declaration uses 'sorry'` 警告数（含 `def ox3q1hP25 : Prop := sorry`） | **40** | **36** |
| 文件行数 | 13,391 | 13,553 |

（基线 39 裸 = 定理桩；第 40 个 sorry 使用点是 `:90 ox3q1hP25` 的定义体，
不是裸行。任务书"39 条"按裸行口径成立；清点表按 40 个声明登记，见
`INVENTORY.tsv`。）

## 3. 锥内 19 条进度（闭 1 / 剩 18）

| 状态 | 件 |
|---|---|
| ✅ 闭（本波） | `pkLeafRankAzimPointwise` |
| 剩（绿前提，可攻） | `real_model_gckb`、`real_model_quqy`、`real_model_quqy_sym`、`real_model_gamma10`、`real_model_gamma11`、`real_model_gamma8`、`real_model_gamma8b`、`real_model_cell23`、`real_model_gr`、`real_model_pema`、`real_model_pemb`、`real_model_txq`、`real_model_tew`、`real_model_sum_azim`、`cc_prep_model_data`、`pkLeafRankCriticalEdge` |
| ⛔ 阻塞 | `real_model_ox3q1h_merge`（语句引用 `ox3q1hP25 := sorry` 定义） |
| ⛔ DEF-FIX | `ox3q1hP25`（`:90`，定义体 sorry；HOL 锚 `merge_ineq.hl:90-93`） |

锥外 kit 本波另闭 3 件（不计锥）：`MCELL3_DOMAIN`、`CC_3_SUM_SET`、
`CC_3_SUM_fn`。三件是 `real_model_cell23` / `real_model_gr` / `real_model_008`
族的直接前置（`CC_3_SUM_fn` 首次给 `gg_mcell` 的 3-胞拆分）。

## 4. 清点（`INVENTORY.tsv`，40 行 × 12 列）

- 逐条：声明名 / 行号 / 锥内否 / 证明体骨架 / HOL 锚 / 依赖状态 / vacuous /
  模板族 / 估计行数 / 风险 / 波次 / 备注。
- 实测分布：锥内 19（含 def `ox3q1hP25`）、锥外 21；39 个定理桩**全部**
  是 `:= by` + 裸 `sorry`（0 tactics），无部分 `have` 体。
- 语句引用另一 sorry 声明者仅 `real_model_ox3q1h_merge`（→ `ox3q1hP25`）；
  其余 38 个声明的前提均为在库真件或 `hnl` 条件前提。

## 5. 编译验证（整文件、先打绿基线）

- **基线**（HEAD 字节）：`logs/baseline.log` **EXIT=0**，0 error，
  40 个 `declaration uses 'sorry'` 警告 → 与 39 裸 + 1 def 完全吻合，
  基线确为可编译绿态（w6 雷区 7 已执行）。
- **首轮**（3 件后）：`logs/check1.log` EXIT=1，3 error ——
  `CC_3_SUM_SET` 三分支匿名构造子结合方向错误（rest 5 合取右结合），
  修正为 `⟨hX.1, hX.2.1, hX.2.2, hXa, hXb⟩` 与 `rintro ⟨hm,he,hsub,-,-⟩`。
- **二轮**（3 件）：`logs/check2.log` **EXIT=0**，0 error，37 警告。
- **终验**（4 件终稿字节）：`logs/check3.log` **EXIT=0**，0 error，
  **36 警告**（= 40 − 4），编译器贯穿文件尾（末条警告在 :13547），非假绿。
- 全程 `nice -n 19 lake env lean -o <workdir>/PA25.checkN.olean`，
  并发 1；未跑 `lake build`、未跑闸、未跑地图仪器；主仓 tracked 文件零改动。
- patch 可逆校验：`git apply --check --reverse patch.diff` EXIT=0
  （`logs/patch_reverse_check.log`），证明 patch 恰为 HEAD→终稿差。

## 6. 给 w2 的建议（详见 `WORKORDER-w2.md`）

1. **首选 `real_model_cell23`**（锥内直源）：本波 `CC_3_SUM_fn` 已把
   `gg_mcell` 拆成两 cc 胞 + rest；rest 逐胞用 `TSKAJXY_2`（2-胞）/
   `cell3_from_ineq_thm hnl.1` + `MCELL3_DOMAIN`（3-胞）证非负，
   `BumpP4.EDGE_IMP_K2`/`mcell` 定义排除 k≤1/k≥4。估计 150–250 行，
   全程不需要 `EDGE_IMP_K23`。
2. 次选 `CC_2_PROPS`（`GAMMAX_GAMMA2_X` + `MCELL2_DIHX` +
   `DIHV_EQ_DIH_Y_4PT_B` + `bank_GRKIBMPAV2_proof`，w1 已核对签名）。
3. `HL_IMP_BARV` 可复用本文件私件 `p25rpi_barV3_of_ncop` /
   `p25rpi_vor4_affDim0`（均在 :6600 区、`:13385` 之前）。
4. `cc_prep_model_data`（锥内）需先侦察 HOL `OXLZLEZ3.hl:4021-4185` 的
   相邻性论证用哪条界；不要在未定位前开写。
5. `real_model_ox3q1h_merge` 与 `ox3q1hP25` 仍按 DEF-FIX/外部章程冻结。

## 7. 一段话结论

PA25 当前 13,553 行、own-sorry 39→35（含 def 警告 40→36）；本波以
"零 hnl 消费 + 先绿基线"为纪律，闭合 4 件（1 件锥内直源 + 3 件 3-胞 kit），
全部 `#print axioms` 恰为标准三、零 sorryAx，陈述切片逐字一致，patch
+168/−6 且删除面恰为 4 裸 sorry + 2 注释行；`CC_3_SUM_fn` 的落地使
`real_model_cell23` 从"kit 闸"降为"单件装配"，建议 w2 以此为首选，
按 `WORKORDER-w2.md` 的路线推进。
