# DELIVERY — 车道 `rrw-w1`（`Kepler.Text.RRCWNSJ_p26` 真证）

- 开工 HEAD：`e56181cb60837fdd157025e6818113dc523f77f1`
- 打包时 HEAD：`2fb3375569513353ec4ff884f08f364a1c54bed2`（期间编排者推了其它车道的 commit；
  **`lean/Kepler/Text/LocalAuto26.lean` 在 `e56181cb..2fb33755` 逐字节未变**
  （`git diff --stat e56181cb..HEAD -- lean/Kepler/Text/LocalAuto26.lean` 为空；
  blob md5 = `da63f81041da1dca4e67d87ee7534de3`），故 patch 对两个 HEAD 同一份 base。
- 施工目录 `/tmp/rrw-w1/`（`src/` 源码 + `shadowlib/` 全量 olean 符号链接 shadow）；主仓
  **零写入、零 apply、零 commit**；未跑 `lake build` / `auto_gate.sh` / 地图仪器。
- 交付：`patch.diff`（相对 HEAD，**2 hunks / +878 / −1**；唯一删除行 = 目标体内 `  sorry`）、
  `LocalAuto26_patched.lean`（车道成品整文件，md5 `a8c605f5e033a131f5b6a357ee39e1a4`）、
  `RRTest.lean`（开发期整件复演文件，对 LA26 olean 编过）、`logs/`（全部原始日志）。

---

## 0. 一句话结论

**DONE。`RRCWNSJ_p26` 真证，零 `sorry` 体。**
`#print axioms Kepler.Text.RRCWNSJ_p26` = **`[propext, Classical.choice, Quot.sound]`**
（新 olean，经全量 shadow 探针实测；同一探针在仓库旧 olean 上是 `[propext, sorryAx,
Classical.choice, Quot.sound]`，对照见 `Evidence.md §4`）。
整文件岛编 **RC=0 / 0 error / `declaration uses sorry` 3 → 2（恰 −1）**，
零声明删除，零新 import，零 `axiom`/`admit`/`native_decide`。

## 1. 证明路线（一句话版）

`MMs → BBs/BBprime`（文件内 `w5sg_mms_bbs_p26` / `w5sg_mms_taustar_neg_p26`）→
套已证装配件 `RRCWNS_WEAK_p22`（`LocalAuto22`，闭包内实测标准三），
只差它的 `hl`：任意 lunar 对 `(v i, w)` 的四条 lunar-local 事实。

- `w ∈ range v`，记 `w = v j`。模残数排除 `j ≡ i, i±1` 后：
  - **`s.k = 6` 且 `j ≡ i+3`（主案）**：HOL 的 614 行 bash 收敛为
    - `w6a_affGt_of_flat`（新几何件）：flat 顶点（`azim … = π`）的 `affGt` 前提。
      `azim_master` 正交标架 + 距离界：`A·B, C·B ≥ 0.8248 > 0`（`|A|,|B| ≥ 2`、
      `|A-B|,|C-B| ≤ 2h0`），由此显式解出 `B = q A + r C`（`q, r > 0`）。
      这替代了 HOL 的 `decomposition_planar_by_angle_fan` 长链（HOL :460-510 / :754-800）。
    - 耳朵：`IMJXPHRv2_p28`（LA28；对 `l = i+1` 与 `l = i+5` 各一次；
      `haz` = HKIRPEP 的平角 + `BB_RHO_NODE_IVS_p26`，`hnc` = 文件内
      `w5sg3b_localConvexNotCollinear_p26`，`hlunar` = 已知 lunar 对 + `JKQEWGV3_p23` vs π）。
      两次应用给出 `dist (v i) (v(i+1)) = 2` 与 `dist (v i) (v(i+5)) = 2`（耳朵两条）。
    - 前两条 `dist ≤ 2*h0` 由 `B_LE_2h0_A_EQ2_IN_CASES_6_p26` 免费。
  - **距离 2（`j ≡ i±2`，含 `k = 4/5` 的全部非邻接情形）**：`w6a_helim`
    （= 文件内 `w3sg_helim_p26` 的前移复演：`OIQKKEP_concl`/`PPBTYDQ_concl` 弧长界 +
    `arclength222h0`/`2h0_cstab` 数值件；因原 Section B 件在目标之后，按前向引用纪律
    以 `w6a_*` 私有名前置复演，体逐字，只换名）。

## 2. 改动面（相对 HEAD，单文件）

`lean/Kepler/Text/LocalAuto26.lean`：

- **插入**（`RRCWNSJ_p26` 之前，全部 `private`，零公共 API 变化）：
  `w6a_dist_edge_ge_2` / `w6a_norm_edge_le_cstab` / `w6a_dist_le_2h0_k6` /
  `w6a_dist_le2_k5` / `w6a_dist_le2_k4` / `w6a_arclength222h0` /
  `w6a_arclength_2h0_cstab` / `w6a_conv0_subset_convexHull` / `w6a_oiqkkep` /
  `w6a_ppbtydq` / `w6a_d2_kill` / `w6a_v_period4` / `w6a_short_k4` / `w6a_helim` /
  `w6a_norm_bounds` / `w6a_affGt_of_flat` / `w6a_a_far`，外加目标前 5 行 `-- PROVED:`
  注释。
- **目标体**：`:= by` 后 `  sorry` → 324 行证明（`intro` + `hl` 生产 + 终装配）。
- **删除面**：恰 1 行 `  sorry`（外加 diff 文件头）；**零声明删除、零 import 变动**。
- 陈述/签名/docstring **逐字未动**（docstring 原文保留；只在目标前补 PROVED 注释）。

## 3. 验收（机器证据，详见 `Evidence.md`）

| 项 | 结果 |
|---|---|
| 岛编（`nice -n 19 lake env lean Kepler/Text/LocalAuto26.lean`） | **RC=0 / 0 error** |
| `declaration uses sorry` | **3 → 2**（恰 −1；剩余 = `TAU_FUN_LE_p26` / `NOT_CIRCULAR_SY_p26`，基线同二件） |
| 警告类型 | 与基线同一组 4 类（simpa 建议 / push_neg 弃用 / 未用 simp 参数 / sorry）；无新类型。条数 9→12：+2 push_neg、+2 未用 simp 参数（均因 §2 的私有复演件照抄既有 Section B 数值件的同一写法），−1 sorry |
| `#print axioms RRCWNSJ_p26`（新 olean，全量 shadow） | **`[propext, Classical.choice, Quot.sound]`** |
| 不回归（13 条抽样） | 前后逐条一致（标准三；`GBYCPXS_p26` 前后均带 `sorryAx`，是既有债，不受本件影响） |
| `git apply --check patch.diff` | **PASS**（`2fb33755`；`e56181cb` 同一 base） |

## 4. 留痕与提醒

- 探针纪律：本机 `lake env` **会覆盖外部 `LEAN_PATH`**（实测 `LEAN_PATH=FOO lake env
  printenv LEAN_PATH` 无 FOO），故 `#print axioms` 走 **`lean` 直调 + 全量 shadow**
  （35,970 条符号链接，`shadow/Kepler/Text/LocalAuto26.olean` 指到 `-o` 新产物）。
  基线/新 olean 对照（§Evidence 4）证明 shadow 生效；`LEAN_PATH` 直传未用于"假绿"。
- 新 olean md5：`be89e2a0edbdb95d603a7b352dbd1617`（5,985,136 B；由最终源 `-o` 产出）。
- 本车道未触碰 LA26 其它件；`w6a_*` 与全树无重名（grep 复核）。
