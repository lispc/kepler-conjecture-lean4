# DELIVERY — 车道 `urrcell-w1`

**工单**：K13 kit 先行 —— `CLOSED_MCELL` 的 k=2 分支 + `U0_NOT_IN_CONVEX_HULL_FROM_ROGERS` 真证
（目标本体 `URRPHBZ2` PA13:361 冻结，未动）。

## 0. 判词：DONE（2/2 件，均标准三）

| # | 声明（补丁后行号） | 类别 | `#print axioms`（shadow olean 实测） |
|---|---|---|---|
| 1 | `CLOSED_MCELL`（PA12:2592，自 :797 搬迁） | kit（k=2 分支 + 全定理随之真证） | `[propext, Classical.choice, Quot.sound]` |
| 2 | `U0_NOT_IN_CONVEX_HULL_FROM_ROGERS`（PA12:1425） | kit（Rogers giant） | `[propext, Classical.choice, Quot.sound]` |

- 新 private helper 11 个（`:830`–`:1205`、`:2499`）：`p12_closed_orthant_add_line`
  （9 号分类）、`p12_closed_slab_add_subspace`、`p12_affGeLin`（def）、
  `p12_Ψ_image_closed`、`p12_isClosed_affGe_pair_pair`、`p12_sqrt2_lt_two`、
  `p12_barV_head_tail_ne`、`p12_mcell2_affGe_disjoint` 等（全清单见
  `logs/kit_locations.txt`），全部仅依赖在库公开件 + Mathlib，无新 axiom/sorry/native_decide。
- 侦察报告提到的两个上游 private 重导件（`p12_omega2_eq_circumcenter`、
  `w13_in_affine_ky_lemma1`）**最终路线未用到**：实际依赖换成
  `OMEGA_LIST_N_IN_VORONOI_LIST(_GEN)`（PA5/PA6 公开）、`CONVEX_VORONOI_LIST`（PA5）、
  `MHFTTZN1`（PA6）、`MXI_EXPLICIT`/`BARV_IMP_u0_IN_V`/`AFF_GE_2_2`（PA12 内、
  位于新位置之前）。ERRATA 记入手账时可注明。

## 1. 基线与纪律

| 项 | 值 |
|---|---|
| 起点 HEAD | `04ab3cac`（工单给定）；交付时主仓 HEAD 已至 `e7672ae5`，**PA12 在 `04ab3cac..e7672ae5` 之间零改动**（`git diff` 空），patch 亦适用于 e7672ae5，`git apply --check` PASS |
| 主仓状态 | tracked 全程零改动（`git status --porcelain` 空）；工作期间另车道的 LA33 改动已由编排者落库（cc33026a），与本 patch 无涉 |
| 工作目录 | `/tmp/urrcell-w1/work/PackingAuto12.lean`（唯一改动面） |
| 岛编（基线） | `nice -n 19 lake env lean -o …/out/base/… Kepler/Text/PackingAuto12.lean`：**RC=0 / 0 error**；`declaration uses sorry` = **2**；warning 总数 42（14.7 s） |
| 岛编（补丁） | `nice -n 19 lake env lean -R /tmp/urrcell-w1/work -o …/out/patched/… work/PackingAuto12.lean`：**RC=0 / 0 error**；`declaration uses sorry` = **0**；warning 总数 40（12.1 s） |
| 警告面直方图 | 逐类 diff：**只有** `declaration uses 'sorry'` 2→0；其余各类（unusedSimpArgs 34、push_neg 2、unusedVars 4）逐字不变（`logs/warning_histogram_{base,patched}.txt`） |
| olean 纪律 | `.lake` 基线 olean sha1 `eb6b472a…`；探针时装 shadow（patched olean `0614f26e…`），探后回灌基线并复测 sha1 = `eb6b472a…` 逐字节同（pit 17；`logs/sha_timeline.txt`）。岛编 olean 与 .lake olean sha1 本不同（pit 19 模块头元数据） |
| 探针格式 | `import Kepler.Text.PackingAuto12` + `namespace Kepler` 内 `#print axioms`（pit 18 短名） |
| 并发 | 本车道全程单编译进程；编译前查 `kern.memorystatus_vm_pressure_level = 1` |
| patch | `+635 / −71`，4 个实质 hunk（①闭包 kit 块插入 :803 前；②U0 整块替换 :1425；③disjointness 块插入 :2499 前；④CLOSED_MCELL 搬迁 :797→:2592 并填 k=2）；`git apply --check` **PASS** |
| 删除面 | −2 行 `sorry`（PA12 全部 sorry 清零）+ 被替换的旧 docstring/注释行 + 搬迁的 60 行（原样落在 :2592，一字未改） |

## 2. Geom/Aff 决策记录（工单要求显著标注）

**Geom/Aff（及一切 import 图上游文件）零改动。** 工单指出缺
`IsClosed (affGe …)`、优先 PA12 内 private helper——已照此执行：
`p12_isClosed_affGe_pair_pair` 是 PA12 内 private，证法为纯有限维拓扑
（`AFF_GE_2_2` 重参数化 + 线性右逆 section 提升序列 + `K + ker` 的坐标闭性），
不触碰 `Kepler.Geom.Aff`，**下游无需为此重建任何模块**（闸口只需常规
PA12 模块级 build）。

## 3. 结构变更：CLOSED_MCELL 搬迁（需编排者知悉）

新 disjointness 引理 `p12_mcell2_affGe_disjoint` 需要 `BARV_IMP_u0_IN_V`
（原 :861）与 `MXI_EXPLICIT`（原 :1971），二者都在原 `CLOSED_MCELL`（:797）
**之后**；而 k=2 分支又要用 disjointness ⇒ 声明顺序成环。处理：

- **`CLOSED_MCELL` 整体（docstring+定理 60 行）从 :797 原样搬迁至 :2592**
  （`MXI_EXPLICIT_OLD` 之后、`proj_point` 节之前），陈述/证明分支逐字未动
  （仅 k=2 的 sorry 填真 + docstring 更新）。已在 docstring 中注明搬迁原因。
- 闭包 kit（8 件，无 >:797 依赖）放 :803 前；`p12_sqrt2_lt_two` /
  `p12_barV_head_tail_ne` 同块（供 :1425 的 U0 使用）；disjointness 放
  :2499（搬迁后的 CLOSED_MCELL 之前）。
- PA12 内部 :797–:2100 无任何 `CLOSED_MCELL` 消费者（grep 实证）；模块外
  消费者（PA10/PA13/PA17/PackingConcl）按符号引用，与源位置无关。

若编排者认为搬迁 hunk 审阅成本过高，备选是"原地留 CLOSED_MCELL + 把
disjointness 的 else 分支改用 segment-IVT 重证 mxi 非空性"（SEGMENT_INTER_CBALL_LEMMA
:729 可用，但 dist u0 ω3 ≥ √2 一端仍需绕 VORONOI_LIST_3_SINGLETON_EXPLICIT
重走一遍，体量相当且风险更高）；当前方案是机器验证过的最短路。

## 4. 逐件路线（HOL → Lean）

### 4.1 `CLOSED_MCELL` k=2（marchal2.hl:561-591）

HOL：`CLOSED_INTER` ×2 + `CLOSED_RCONE_GE`（a > 0 由 `BARV_IMP_HL_1_POS_LT`）+
`CLOSED_AFF_GE`（Geomdetail）。Lean：
- 两锥：`CLOSED_RCONE_GE`（PA12 自证 :712）+ `div_pos`（`BARV_IMP_HL_1_POS_LT` + `√2 > 0`）。
- 楔 `affGe {u0,u1} {mxi,ω3}`：`p12_isClosed_affGe_pair_pair`（需
  `{u0,u1} ∩ {mxi,ω3} = ∅`，即 `p12_mcell2_affGe_disjoint`）：
  - `AFF_GE_2_2`（PA12 :225，需不相交，四不等式：`ω3 ≠ u0/u1` 由
    `OMEGA_LIST_N_IN_VORONOI_LIST` + `voronoiClosed` 距离论证 + `u0 ≠ u1`；
    `mxi ≠ u0/u1` 分 `mxi` if 两支：`ω2`-支同上，else-支用
    `MXI_EXPLICIT` 的 `dist u0 mxi = √2`（≠ 0 / 与 packing ≥ 2 矛盾））。
  - 表示：`affGe = (a + ·) '' Ψ '' K`（`K` = ℝ×ℝ×ℝ 闭平板）。
  - 闭性：`Ψ : ℝ³ →ₗ V3`，取线性右逆 `σ`（`exists_rightInverse_of_surjective`，
    值域有限维），序列极限经 `σ` 提升，`K + ker Ψ` 闭（slab 引理）⇒ 像闭。
  - slab 引理：`K + T = π₀ ⁻¹ (ℝ₊² + π₀ T)`（`π₀` = 后两坐标投影，
    `ker π₀ ⊆ K` 是关键），`ℝ₊² + W`（W ≤ ℝ² 子空间）按 dim W = 0/1/2 三态：
    正象/半平面/全平面（9 号分类，`p12_closed_orthant_add_line`）。

### 4.2 `U0_NOT_IN_CONVEX_HULL_FROM_ROGERS`（marchal2.hl:1014-1147）

HOL 路线逐句落地：三 `estimation` = `OMEGA_LIST_N_IN_VORONOI_LIST_GEN`
（ω1/ω2/ω3 ∈ voronoiList V (truncate 1 ul)，凸 ⇒ hull 包含）；反设
`u0 ∈ hull{ω1,ω2,ω3}` ⇒ `u0 ∈ voronoiClosed V u1` ⇒ `dist u0 u1 ≤ 0` ⇒
`u0 = u1`，与 1-截断维数 `MHFTTZN1`（affDim {u0,u1} = 1）矛盾
（`p12_barV_head_tail_ne`）。HOL 尾段的 aff_dim 0=1 矛盾即此。

## 5. 验证清单（机器证据）

- 岛编基线/补丁 RC=0、0 error（pit 14 双检之一）。
- `declaration uses 'sorry'` 2→0；error 0（双检之二）。
- shadow 探针（pit 17/18）：
  `CLOSED_MCELL` = `[propext, Classical.choice, Quot.sound]`；
  `U0_NOT_IN_CONVEX_HULL_FROM_ROGERS` = `[propext, Classical.choice, Quot.sound]`
  （`logs/kit_axioms.log`）。
- 根面未触碰：本 patch 不含 Final/Assembly 相关改动；根面探针留给编排者按惯例亲跑。
- `git apply --check` PASS。

## 6. 遗留与建议

- URRPHBZ2 本体（PA13:361）未动，等编排者派单；其一层 34 引理已 32 绿，
  两件红本车道清零后，URRPHBZ2 的 sorries 上游应只剩 PA13 私有件。
- PA13 引用的 `CONVEX_HULL_4_SUBSET_AFF_GE_2_2`、`CLOSED_MCELL` 等符号位置无关，无需改 PA13。
- 文档对表（pq §1/§8、scouts 矩阵 §2.14 的 R 2 件）由编排者落库时一并刷新。
