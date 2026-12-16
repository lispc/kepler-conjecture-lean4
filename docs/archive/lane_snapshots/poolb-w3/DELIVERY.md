# Pool B W3 lane — DELIVERY (2026-10-23)

Lane: `lean/Kepler/Text/PackingAuto18.lean`（池 B W3：PREP 十步装配原位真证）。
Work copy: `/tmp/p4pA`（APFS 克隆）。基线 = AB 交付文件
（MD5 `03ddd7c722f3b30101088bc1b74390c0`，备份 `/tmp/origPA18_w3.lean`）。
交付文件 MD5 `4c952d3b116c0509837f59902b520793`（+234/−1，对照基线）。

## 0. 结论摘要

- **W3 全闭合**：`BDXKHTW_PREP_LEMMA`（PREP，HOL leaf_cell.hl:3767-3903 十步装配）
  原位真证，唯一删除行 = 其单行 `  sorry`。sorry 面 39 → 38。
- 附带交付：①BDXKHTW 原位 NEEDS 注记 4 行（W4 现状确认：唯一剩余阻塞 = 池A
  CFFONNL 陈述修复，落地后按"反证 + PREP 四件套 + interpret 两行"短装配）；
  ②文件尾 `pa18_azim_range`（LocalAuto5:1549 本地复制，2 行证明，W5/PA25
  MCELL_IN_WEDGE 的顺手礼品）。W4 本体按指令未做。
- 终验：闸门同款 `source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake build Kepler.Text.PackingAuto18` **自然退出 EXIT=0、0 error、
  Build completed successfully (8707 jobs)**，日志留档 /tmp/w3finalbuild.log。
  env-lean 迭代自查全程双格式 grep（4 轮：5→9→1→0 error）。

## 1. 填证清单

### 原位填证（陈述冻结未动）

| 定理 | 证法摘要（十步对照 HOL :3767-3903） |
|---|---|
| `BDXKHTW_PREP_LEMMA` | 步1-3：`simp only [mcellSet, Set.mem_setOf_eq]` 拆出 `X = mcell k V ul`（**不 subst**，保 X 名）；¬nullSet 走 `BumpP4.RIJRIED`（null 胞无边，与 `{u0,u1} ∈ edgeX` 矛盾）；`2 ≤ k` 走 `BumpP4.EDGE_IMP_K2` 逆否（k≤1 ⟹ 无边）；`MCELL_CONVEX` 收 convex。步4：GBEWYFX ×2（`simpa` 化简 `[u0,u1,v1][0]!` 等）+ pa18w3_ne。步5：`s = affGe..∪affGe..` 测零 = pa18w3_nullSet_affGe2 ×2 + pa18w3_nullSet_union。步6：y ∉ s 由 `WEDGE_INTER_AFF_GE`（开楔与两半平面交空）。步7：x ∉ s 由 `AFF_GE_SUBSET_WEDGE_GE` + x.2。步8：stem 共线点落 s——**不走 AB 文件尾的 affSpan2 kit**（前向引用禁），改 azim 路线：Collinear3 换序（set 等式）+ `rw [azim, if_pos (Or.inr …)]` 得 azim=0 + `pa18_azim_zero_affGe.1`（:1234，早于 PREP）。步9：`X ⊆ X\s ∪ s`（纯集合）；`X\s ⊆ X'' = (X\s∩wedge) ∪ (X\s\wedgeGe) ∪ {u0,u1}`（wedgeGe∖wedge 点经 `WEDGE_WEDGE_GE` 落 s 与 x∉s 矛盾）；`¬Coplanar X''` = 若共面则 `Geom.Coplanar.subset` 下传 + `pa18_coplanar_measure_null`(:4604) + nullset 闭包 ⇒ nullSet X 矛盾。步10：反证取 ¬∃pq；由 hcon 抽出 h3 : ∀p∈P ∀q∈Q, Coplanar{p,q,u0,u1}；`COPLANAR_UNION`(:1983) 正用得 Coplanar X''，与 ¬Coplanar X'' 矛盾—— witnesses (p,q) 即 COPLANAR_UNION 逆否的产出 |

### 追加块一（PREP 前，`pa18w3_*` 私件 5 件，全自证）

**动因（本波唯一结构性发现）**：AB 的 15 件 micro kit 在**文件尾**（:8950 起），
而 PREP 在 :7098——Lean 同文件禁前向引用，AB 报告"kit 已在 PA18"就绪度 100%
对**声明序**不成立。故在 PREP 前插入文件尾 kit 的带前缀副本（不与原件撞名，
原件保持 canonical）：

| 私件 | 对应原件 | 备注 |
|---|---|---|
| `pa18w3_ne` | pa18_notCollinear3_ne | 三 case，collinear_pair 收口 |
| `pa18w3_affsign_mem_affSpan` | pa18_affsign_mem_affSpan | 逐字拷贝证明体（全限定点式访问，build 已验证形状） |
| `pa18w3_nullSet_affGe2` | pa18_nullSet_affGe2 | 经 pa18_coplanar_measure_null（:4604，PREP 前，直接可用） |
| `pa18w3_nullSet_union` | pa18_nullSet_union | measure_union_le |
| `pa18w3_nullSet_subset` | pa18_nullSet_subset | measure_mono_null |

### 追加块二（文件尾安全区，`end` 前）

| 定理 | 对应 | 备注 |
|---|---|---|
| `pa18_azim_range` | LocalAuto5:1549 AZIM_RANGE | `⟨azim_nonneg, azim_lt_two_pi⟩` 2 行；W5/PA25 MCELL_IN_WEDGE 礼品（Z DEP_MAP 记 2 行"本地复制"） |

### NEEDS 注记（纯注释，零删行）

- BDXKHTW（:7375 起）sorry 前补 4 行 W4 现状确认（见 §0 附带交付①）。

## 2. 剩余 sorry

- PA18 文件：39 → 38（PREP 闭合；其余各 sorry 原位未动，含 BDXKHTW/WEDGE_GE_ALMOST_DISJOINT/CLOSED_WEDGE 族等）。
- 定理证明 sorry 与 def 桩口径：本轮无 def 桩新增，无消费新桩。

## 3. 禁区合规自证（机检）

对照基线 /tmp/origPA18_w3.lean（03ddd7c7…）：
- **删除行 = 恰 1 行 `  sorry`**（PREP 原位），零结构性删除。
- **新增行禁词机检**：`diff | grep '^>' | grep -inE "sorry|admit|native_decide"` → 0 命中（234 新增行）。
- **hunk 清单**（diff -U0，全部禁区外）：
  - `@@ -7007,0 +7008,32 @@`、`@@ -7008,0 +7041,56 @@`（pa18w3 私件块插入）
  - `@@ -7022 +7110,134 @@`（PREP sorry → 134 行证明；陈述尾两行未动）
  - `@@ -7153,0 +7375,5 @@`（BDXKHTW NEEDS 注释）
  - `@@ -8992,0 +9219,7 @@`（文件尾 pa18_azim_range）
  - 首个 hunk 起点 =7014 行，全部禁区（文件头债务注记 :130-160、
    `pa18_ccCell_swap`/`CFFONNL` 区段 ≈:4577-4700，本波未动 = 与基线逐字节一致）
    均在此之前/之外。
- **PackingAuto25.lean 未触碰**（工作区内其脏文件为前车道遗留，未纳入本交付）。

## 4. 三分类统计

- 机械未填：0（W3 目标 PREP 唯一枚，全闭合）。
- 卡具名桥/外部锚：BDXKHTW（W4，卡池A CFFONNL 陈述修复，原位 NEEDS 已注）。
- 疑似假陈述：0。

## 5. 给 W4/W5 的上下文笔记

1. **W4（BDXKHTW :7368）**：前置只剩池A CFFONNL 修复（SF-50 领土，勿自修）。
   装配路线已在原位 NEEDS 注记：反证 + `BDXKHTW_PREP_LEMMA` 四件套 +
   interpret 两行（`pa18_affSpan2_collinear` 逆否 + `pa18_affGe_affGt_of_ncol`
   :1192）+ cc 二择照 HOL :4063-4095。**注意文件尾 kit 仍在 PREP/BDXKHTW 之后
   （:8950 起）**：BDXKHTW 在 :7368，同样禁前向引用——w4 需要的
   `pa18_collinear3_affSpan2`/`pa18_affSpan2_subset_affGe`/`AFF_GT_SUBSET_AFFINE_HULL`
   （全在文件尾）要么再复制 `pa18w4_*` 前缀件到 BDXKHTW 前，要么整体按
   interpret 步内联（AB DELIVERY §5.2 的两行法只需 :1192 的
   pa18_affGe_affGt_of_ncol + 文件尾 pa18_affSpan2_collinear——后者也要复制）。
2. **W5（PA25 MCELL_IN_WEDGE）**：`pa18_azim_range` 已备（文件尾，AZIM_RANGE
   本地件免建）；WEDGE_COMPLEMENT/WEDGE_GE_COMPLEMENT 真证（AB 波）。
3. **声明序陷阱（本波最大教训，建议入 §5.3）**：AB 的"kit 已在 PA18"类就绪度
   报告必须核**声明行号 vs 消费点行号**——kit 在文件尾 = 对文件中部消费点不可见，
   消费点前需带前缀副本（纯追加合法）或把 kit 上提（结构性改动，越权勿做）。
   另：`mcellSet` 成员拆包勿用 `obtain rfl` subst——X 被消名后手写陈述全断
   （本波返工 1 次）；用 `obtain ⟨k, ul, hXk, hbar⟩` + 定向 `rw [hXk]`。
4. **其他实测坑**：`RIJRIED`/`EDGE_IMP_K2` 必须带 `BumpP4.` 前缀（PA4 命名空间）；
   `Coplanar.subset` 会被 Mathlib 根命名空间 Coplanar 截胡（Geom-vs-root 二义，
   PA24 已有先例）——用全限定 `Geom.Coplanar.subset`；`¬∃` 反证假设是单参
   （整个 ∃-体一个元组），不是逐参 ∀；`Set.mem_union_left/right` 的显式参在
   嵌套 ∪ 树上让 `_` 推断会错层——三层树上全部显式给 b。
