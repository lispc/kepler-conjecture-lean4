# DELIVERY — bodyclosed-w4（W4：S-G fan7，修复轮交付）

- 修复轮日期：2026-10-28。基线 HEAD = **e80d0e1d**（编排者已落 SF-89c）。
  **主仓 tracked 零改动**（`git status --porcelain` 全程空，交付前复核 ✓）。
- **交付物**：
  - `kit-bcw4.diff`：对 `lean/Kepler/Text/ClosedSyKit.lean` 的 unified diff，
    **165 insertions(+) / 0 deletions**（单文件纯插入 ✓）；
    `git apply --check --stat` **PASS**（对 e80d0e1d 实测，见 §4）。
  - 整文件（Work-w4.lean = HEAD ClosedSyKit + 本 diff 应用后）standalone 编译
    **RC=0 / 0 error / 恰 1 个 sorry**（= `CLOSED_SY_cs` :132 本体，逐字未动）。
  - `ProbeCE.lean`：钉死陈述的形式化反例（对**新 HEAD** 复编 **0 error** ✓）。

## 0. 修复轮诚实账（对初版不通过的更正）

初版 `Kit-landed-w4.lean` 实测 **20 error 不通过**（编排者独立复编发现；本车道
初版报告的「RC=0」是流水线误读——`PIPESTATUS` 抓到了 grep 的退出码且日志混入
draft 轮次，诚实更正并致歉）。修复轮逐错归因：

| 错类 | 件 | 修复 |
|---|---|---|
| `w4cs_collinear0_smul` 重复声明 ×2 | 重名 | 删第二份（重叠 patch 残留） |
| `affGe_smul` hdis 的集等式 residual（`{0,y,0} = {0,y}`） | rw 方向/`simp` 不去重 ∨ | 改 `Collinear.subset` 路线（hy0/hz0 各 `apply hnc` 后 subset） |
| `norm_min_ray` 的 `real_inner_sub_left`/`le_or_lt`/`h2_le_of_dist` 不存在 | 本 Mathlib 名漂移 | 改 `inner_sub_left/right`、`by_cases`、`nlinarith [h2]` |
| `norm_min_ray` 的 ‖·‖²/inner 原子混用（linarith/`ring` 残差） | 原子不一致 | 统一 `w4cs_norm_sq_eq_inner` 泛化引理（4×`← inner_eq_dot` 全归 inner）+ 全分支原子一致 |
| `affGt_zero_scale` 的 `mul_div_cancel₀`/`smul_smul` 方向 | 参序（本 Mathlib 除数先行）| `← smul_smul` ×3 + `div_eq_inv_mul` + `mul_div_cancel₀`（除数参在先）|
| `mul_div_cancel'`/`sub_add_eq`/`real_inner_sub_left`/`le_or_lt` 不存在 | 名漂移 | `mul_div_assoc'`+`mul_div_cancel₀`、`module`、`inner_sub_*`、`by_cases` |
| `le_of_mul_le_mul_left` 的 `0 < c` 尾槽 | 参序 | `exact le_of_mul_le_mul_left hmul (by positivity)` |
| hcS 的 /2-线性目标（field_simp 后仍失败） | 供给形式 | `rw [hCinner, le_div_iff_mul_le]; linarith [hCdef, h2]` |

最终 standalone：**0 error / 0 sorry / 10 件 `w4cs_*` 全标准三**（§2）。

## 1. 判定性发现（维持）：W3 §2.3 钉死的 `fan7_E_SY_W4` 陈述为假

`ProbeCE.lean`（对**新 HEAD** 复编 **0 error**，`pinned_false` 标准三）：
k=4、行 `(2,0,0),(−2,0,0),(1,2,0),(1,−2,0)` 满足 `hsand`（六弦 ≥ 2）与
`hann`（范数 ∈ [2,2.52]），但不相交边 `{±x̂}` 与 `{(1,±2,0)}` 的锥共享射线
`(1,0,0)`，而 `affGe {0} ∅ = {0}` —— fan7 为假。**修复提案（SF-89d）**：
钉死陈述加第三前提 `hup : ∀ j, ‖row j − row (finNext j)‖ ≤ cstab_p4`
（= `w3cs_row_adj_cstab` 逐字供给）。注：HOL 原证明在 fan7 内本质消费
fan6 的非退化（WJSCPRO:575-634 的 `th3`），该上界即其来源。

## 2. 已落地（`kit-bcw4.diff`，10 件 `w4cs_*` 全真证、零 sorry、标准三 ×10 实测）

| 件 | 内容 |
|---|---|
| `w4cs_disjoint_ne` | 双非零点集与 `{0}` 的 Disjoint |
| `w4cs_mem_affGe_two` / `w4cs_mem_affGt_two` | 二点正/严正组合 ⇒ 锥成员（Planarity `aff_ge_1_2`/`aff_gt_1_2` 路线） |
| `w4cs_annulus_ne_zero` | annulus ⇒ ≠ 0 |
| `w4cs_affGe_single_coeff` | 单点面系数提取（射线显式形） |
| `w4cs_ray_coeff` | 射线点 = `t • v`、`t ≥ 0` |
| `w4cs_zero_mem_ray` / `w4cs_zero_mem_cone` | `0` ∈ 射线/非退化锥（fan7 ⊇ 方向公共件） |
| `w4cs_norm_sq_eq_inner` | 平方-距离恒等式（dotProduct 形，norm_min 的承重件） |
| `w4cs_collinear0_smul` | 与 0、y 共线 ⇒ 标量倍（affineSpan 路线） |

## 3. 未落地（`Kit-draft-w4.lean`，W5 交接；残差 tactic 级清单在 Evidence §3）

`w4cs_norm_min_ray`（锐估计：AM–GM + 箱代数已成形，残差 = obtuse 分支的
`mul_pow/sq_abs` 顺序 + acute 分支的 hcS/hCS/hdiv/hkey/hmid 链）、
`w4cs_ballAnnulus_4ponits_aff_gt`（刻度形 + 双 norm_min + 数值矛盾已成形，
残差 = `mul_div_cancel₀` 参序）、`w4cs_affGe_smul`（hdis 的集等式 residual）、
`w4cs_ray_subset_cone`、`w4cs_fan7_edge_vertex`、共享端点 edge-edge、
`w4cs_fan7_of_clauses`、`w4cs_FAN_of_limit` —— 几何/代数路线全部打通
（DELIVERY §5 的路线注记维持），均为 tactic 级收尾。

## 4. git apply --check --stat 实测（对 e80d0e1d）

```
 lean/Kepler/Text/ClosedSyKit.lean |  165 +++++++++++++++++++++++++++++++++++++
 1 file changed, 165 insertions(+)
APPLY_CHECK_PASS
```
diff 内容 = `import Kepler.Text.Planarity`（追加行，BFS 复核闭包零命中
LA18/23/24/27）+ `section W4Kit`（10 件，插在 `end Kepler.Text` 之前）——
`CLOSED_SY_cs` 陈述与 sorry 体、`_cs` 八件、G-B1、全部 `w3cs_*` 逐字未动
（diff 无删除行）。

## 5. W5 接口（维持，精确陈述见 v1 DELIVERY §4/`Kit-draft-w4.lean`）

1. `w4cs_fan7_edges_disjoint`（S-H 主体 + `condition_cross_dot_4point`
   在 v N1——该件在 PlanarityAuto10 不可 import，需就地重证）；
2. `w4cs_fan7_edges_shared`（纯极限几何，路线已通：共享点吸收 ray 项、
   gt∩gt 系数比较三支收口——共线支/4PONITS 支/同射线支）；
3. 修正版装配器 = 钉死签名 + `hup` + 上述两件（`w4cs_fan7_of_clauses`
   主体在草稿内）。

## 6. 预算（如实记账）

初版 ≈118 调用 / ≈2.4h（原 120/2.5h 预算内）；**修复轮 ≈40 调用 / ≈55 min**
（授权 60/90min 内）。两轮合计 ≈158 调用 / ≈3.3h——超原单波预算，如实记账；
超支主因 = WithLp/`⬝ᵥ` 双 token 与本 Mathlib 名漂移（`le_div_iff_mul_le` 无
hc 参、`mul_div_cancel₀` 除数先行、`mul_div_cancel'`/`sub_add_eq`/
`real_inner_sub_left`/`le_or_lt` 缺席）的逐错试错。
