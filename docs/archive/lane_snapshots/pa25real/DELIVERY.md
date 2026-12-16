# PA25 `real_model_*` lane — DELIVERY (2026-10-22)

Workspace `/tmp/p4p11`（main HEAD `4053ef5a`，暖 `.lake`）。唯一由本 lane 修改的
tracked 文件 = `lean/Kepler/Text/PackingAuto25.lean`。
`lean/Kepler/Text/PackingAuto11.lean` 的 dirty 是编排者于 17:45 复制进来的新版
（md5 `26ea09f2…`，PA11 闭合 `fab33d0e`），**不是本 lane 的修改，未还原**。

## 0. 账

- `git diff --numstat`：
  - `lean/Kepler/Text/PackingAuto25.lean` **+177 / −8**
  - `lean/Kepler/Text/PackingAuto11.lean` +434/−48（编排者提供的 dirty，非本 lane）
- PA25 文件 sorry：`grep sorry` **95 → 87**；bare sorry 行 **84 → 76**（−8）。
- 新增行禁词扫描（`git diff -U0` added lines，
  `sorry|admit|native_decide|axiom`）：**0**。
- 构建（串行、`nice -n 19`、无 `-j/-K`）：
  - `lake build Kepler.Text.PackingAuto11` EXIT=0（8,693 jobs）
  - `lake build Kepler.Text.PackingAuto25` EXIT=0（8,711 jobs，15m36s；
    PA11 更新后重跑）
  - `lake build Kepler.Text.Hypermap` EXIT=0（见 `hypermap_build*.log`）
- `lake env lean Kepler/Text/PackingAuto25.lean` 亦 EXIT=0。

## 1. 已填 8 件（真证，无直接 sorry 消费）

| 条目 | 行 | 证明行数 | 证法 | 消费的已证件 | 值级残留 |
|---|---|---:|---|---|---|
| `real_model_3a` | 7764 | 10 | `mcell3_gammaX_gamma3f` 把 gammaX 折成 gamma3f；`cell3_from_ineq`（由 `proj_cell3_bank hnl`）给 gamma3f ≥ 0；`CRITICAL_WEIGHT_POS_LE` 收尾 | `p25m_cc3_wit`、`LEAF_DOMAIN`、`cell3_from_ineq_thm`、`proj_cell3_bank` | `cc_pe_exists` |
| `real_model_3b` | 7775 | 10 | b-侧同构（`mcell3_gammaXb_gamma3f`） | 同上 + `LEAF_RANK_LEAF` | `cc_pe_exists` |
| `real_model_gamma_qu` | 6604 | 19 | `GG_MCELL_QUARTER` 折成 gamma4fgcy；`MCELL4_DOMAIN` 给盒；bank `BIXPCGW9455898160` | `GG_MCELL_QUARTER`、`MCELL4_DOMAIN`、`proj_bank_BIXPCGW9455898160` | `cc_pe_exists` |
| `real_model_fhbv2` | 6660 | 33 | 同上 + `FHBVYXZv2a` 三支：主支 `linarith`，rad2 支由 `MCELL4_DOMAIN` 否证，eta 支由 `ETA_Y_LEMMA` + `¬hl<1.34` 否证 | 同上 + `ETA_Y_LEMMA`、`LEAF_RANK_LEAF`、`LEAF_DOMAIN`、`proj_bank_FHBVYXZv2a` | `cc_pe_exists` |
| `real_model_gckb` | 6800 | 34 | cc_4 支：`c_4_azim_mcell_dih_y` + `MCELL4_DOMAIN` + bank `GCKBQEA`；¬cc_4 支：`CC_3_PROPS` 给 `azim_mcell=azim` 与 `dihY≤azim` + bank | `c_4_azim_mcell_dih_y`、`CC_3_PROPS`、`MCELL4_DOMAIN`、`proj_bank_GCKBQEA` | `cc_pe_exists` |
| `real_model_azim1` | 7347 | 23 | `GG_MCELL_QUARTER` + `c_4_azim_mcell_dih_y` + bank `QITNPEA5653753305` | 同 gamma_qu + `c_4_azim_mcell_dih_y` | `cc_pe_exists` |
| `real_model_gaz4` | 7360 | 24 | 同上 + bank `QITNPEA6206775865` | 同上 | `cc_pe_exists` |
| `real_model_gaz6` | 7373 | 24 | 同上 + bank `QITNPEA3848804089` | 同上 | `cc_pe_exists` |

共 +177 行（含 8 行 `sorry` 删除对应的 8 条 `−`）。

**重要口径**：这 8 件在值级闭包中仍打印 `sorryAx`，但残留只有一条路径：
`... → cc_uh_exists → CC_PE_FACET_OF → cc_pe_exists`（PA18:206，GIANT root）。
PA11 根（`rogersInterVLemma`/`LEPJBDJ_0`）在 `fab33d0e` 后已不再出现。
本 lane 禁改 PA18，无法在文件内消除；PA18 `cc_pe_exists` 一旦闭合，这 8 件
无需再改即达标准三。原始路径证据：`/tmp/taint_all28_v2.log`、
`taint_all28_v2.log`（快照内）。

## 2. 分类结论（28/28，详见 SCOUT2.md）

- 数量勘误：tsv 实际 **28** 个 `real_model_*` direct source（任务书 25）。
- **值级 CLEAN 且已填：0**
- **值级 CLEAN 但未填：0**（PA11 闭合后重跑，无一条新转 CLEAN）
- **只剩 `cc_pe_exists` / ⚠S / ❌M 阻塞：28/28**
  - 已填 8 枚：值级残留仅 `cc_pe_exists`。
  - 未填 20 枚：
    - 仅 `cc_pe_exists`（依赖件已证，本可填但按编排者口径不填）：
      `fhbv2_sym`（还需补 `gamma4fgcy_sym23`，属可新证小 kit）、
      `azim2`（还需 `p25_gamma23Full8X_yOfX_eq` 桥）。
    - 本文件 ⚠S：`gamma_qx`/`g_qxd`/`ztg4`/`gamma10/11`/`gamma8/8b`/
      `gaz9`/`quqy(_sym)`（`GG_MCELL_*`/`critical_weight1*` 仍 sorry）；
      `cell23`/`gr`/`pema`/`pemb`/`txq`/`tew`（cell23/008 深链仍 sorry）；
      `sum_azim`（`pkLeafRankAzimPointwise`/REUHADY）；
      `ox3q1h_merge`（`ox3q1hP25` 是 `def := sorry`）。
    - ❌M 未移植 Merge_ineq 派生件：`gamma_qx_ALT`、`g_quqya_g_quqyb_ALT`、
      `gamma10_gamma11_ALT`、`ztg4_ALT`、`QITNPEA4_9063653052_weak_ALT`、
      `gamma4fgcy_sym23`。

## 2b. 编排者验收结论（2026-10-22 18:40）：不合并

主仓把 8 件试填应用到含 PA11 的新 HEAD 后重跑 e2e 地图：133→131，
8 枚自身 direct 源消失，但**新暴露 6 个源**：`CC_4_BETA_BUMP_0`、
`FUEIMOV_3`、`K3_CC_WIM_ALT`、`K4_CC_WIM`、`MCELL4_GG`、`RVFXZBU`
（PA10 经 PA20 `gammaX_gamma3f → p20g_perm_wit3` 回归）。净 −2 属债务搬家，
按源数守恒规则不合并；主仓已回退 PA25。**本 lane 不再追加填写**。
8 件证明原样保留在快照中，待 `cc_pe_exists` 或 K3/K4 WIM kit 落地后复用。

## 3. 逐件自检记录

- 构建：见 §0。
- 值级：`taintprobe`（与 `#valax3` 同口径，defs 原子、theorem 值展开）逐件
  输出在 `taint_all28_v2.log`；8 枚已填件的路径最后节点均为 `cc_pe_exists`。
- `#print axioms` / `#valax3`：`print_axioms_valax3.log`（8 枚 × 两法；
  `#print axioms` 因类型闭包本来必含 `sorryAx`，`#valax3` 值级同样仅残留
  `cc_pe_exists` 引入的 `sorryAx`）。
- 禁词：0。
- 陈述/文档注释：`git diff` 仅替换 8 处 `sorry` 证明体，冻结陈述逐字未动。

## 4. 快照内容

`SCOUT2.md`、`PROGRESS.md`、`DELIVERY.md`、`PackingAuto25.lean`、
`pa25real.diff`、`pa11_build.log`、`pa25_build_v2.log`、
`hypermap_build_v2.log`、`taint_all28_v2.log`、`print_axioms_valax3.log`、
`pa25real_final_probe.lean`、`MD5SUMS`。
