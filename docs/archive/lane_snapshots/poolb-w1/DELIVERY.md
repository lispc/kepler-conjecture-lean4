# Pool B W1+W2 lane — DELIVERY (2026-10-23)

Lane: `lean/Kepler/Text/PackingAuto18.lean`（池 B W1：BDXKHTW 前置件 + 有余力 W2 楔补）。
Work copy: `/tmp/p4pA`（APFS 克隆）。基线 = 主仓 HEAD 文件
（MD5 `555a353203c3cdbb5cdae04bbc04835e`，备份 `/tmp/origPA18_pb.lean`）。
交付文件 MD5 `03ddd7c722f3b30101088bc1b74390c0`（+497/−4，对照基线）。

## 0. 结论摘要

- **W1 全闭合**：COPLANAR_UNION + AFF_INTER_IMP_COPLANAR 两主件真证 + 6 具名微件
  （NOT_COLLINEAR_IMP_2_UNEQUAL / Fan.th3a / COLLINEAR_3_IN_AFFINE_HULL 双向 /
  AFF_GT_SUBSET_AFFINE_HULL / AFFINE_HULL_SUBSET_AFF_GE / interpret 组分）+
  NEGLIGIBLE_AFF_GE_2_1 本地化 + NULLSET_RULES/NEGLIGIBLE_SUBSET 测度胶水。
- **W2 全闭合（超预算交付）**：WEDGE_GE_COMPLEMENT + WEDGE_COMPLEMENT 原位真证 +
  AZIM_DEGENERATE 逆否（pa18_azim_ne0_ncol）+ AZIM_EQ_0_SYM2（pa18_azim_sym2_ne）
  两枚具名微件。W3（PREP）由此完全解锁；W4 只欠池 A 的 CFFONNL STATEMENT-FIX。
- sorry 面：43 → 39（净 −4，全部为原位 sorry 真证替换；新增行零 sorry/admit/
  native_decide，机检 grep 自证见 §3）。
- 终验：闸门同款 `source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake build Kepler.Text.PackingAuto18` 自然退出 0 error
  （**Build completed successfully (8707 jobs)**），日志留档
  `/tmp/w1finalbuild.log`。env-lean 迭代自查全程双格式 grep。

## 1. 填证清单（按文件内顺序）

### 原位填证（sorry 替换，陈述冻结未动）

| 定理 | 基线行 | 证法摘要 |
|---|---|---|
| `COPLANAR_UNION` | :1983 | 固定 x ∈ P 与 y ∈ Q 双锚：y 经 COPLANAR_INSERT 进 `affineSpan {x,a,b}`（h3 x y），于是 `{y,a,b}`-span ⊆ `{x,a,b}`-span（affineSpan_le_of_subset_coe），P 侧成员经 COPLANAR_INSERT 进 `{y,a,b}`-span、Q 侧进 `{x,a,b}`-span， witnesses ⟨x,a,b⟩ 收口。h2 仅用于 hdim'。比 HOL 的 AFF_DIM_EQ_AFFINE_HULL 路线短一半 |
| `AFF_INTER_IMP_COPLANAR` | :6980 | 维数路线（非 HOL 的显式线性组合）：affDim {a,b,c,d} = finrank(vectorSpan) ≤ finrank span{b−a, d−c} ≤ 2（finrank_span_le_card + ncard ≤ 2，p18cc_AFF_DIM_3 模板），vectorSpan 以交点 x 为基点经 vectorSpan_eq_span_vsub_set_right 展开，逐点 u−a = (u−x)−(a−x) 两段都属于线向 span；末端 AFF_DIM_LE_2_IMP_COPLANAR（PA6:1528 公开）转 Coplanar。⚠ 关键坑：direction↔vectorSpan 只有定理级等式，全程保持 `.direction` 形式陈述（hgen1/hgen2），任何 `have : … ∈ vectorSpan … := vsub_mem_direction …` 式类型注记都会 5M 心跳 whnf 超时（本波最大坑，已沉淀 §5） |
| `WEDGE_GE_COMPLEMENT` | :7026 | ext + by_cases 共线：共线点 az=0 落入 wedgeGe 双侧排除；非共线点两方向： ¬wedgeGe ⟹ az u1 v2 < az u1 v1 x（azim_nonneg + not_le 经 le_or_gt）⟹ sum4_azim_fan + AZIM_POS_IMP_SUM_2PI_ALT + azim_lt_two_pi 纯 linarith；反方向 sum4（u:=v2 支）+ 两条 AZIM_POS 得 az u1 v1 x = az u1 v2 + az u1 v2 x ≥ az u1 v2。AZIM_DEGENERATE 逆否与 u1≠u0 内联 |
| `WEDGE_COMPLEMENT` | :7031 | AZIM_EQ_0_SYM2 内联（azim_compl + if_pos + linarith）得 h' : az u1 v2v1 ≠ 0，调 WEDGE_GE_COMPLEMENT u0 u1 v2 v1 h'，逐点 iff 转写（hWGC.symm/hWGC 双向 rw，diff 成员 .2 投影） |

### 追加块（文件末 `end` 前，Pool B W1 micro kit 段，15 件全自证）

| 定理 | 对应 HOL | 备注 |
|---|---|---|
| `pa18_vectorSpan_pair_le`（private） | - | 两点 span 方向 ≤ 单差向量 span（vectorSpan_eq_span_vsub_set_right 形） |
| `pa18_notCollinear3_ne` | Collect_geom.NOT_COLLINEAR_IMP_2_UNEQUAL | 三对两两不等；W1 具名微件 5 |
| `pa18_ncol3_disjoint` | Fan.th3a 内容 | ¬Collinear3 ⟹ Disjoint {u0,u1} {v}；W1 具名微件 6 |
| `pa18_affSpan2_collinear` | - | x ∈ affineSpan{u0,u1} ⟹ Collinear3（无前提，退化对情形单独处理） |
| `pa18_collinear3_affSpan2` | Collect_geom.COLLINEAR_3_IN_AFFINE_HULL | u0≠u1 前提下共线第三点在 span 上（lineMap 刻画）；W1 具名微件 4 |
| `pa18_affsign_mem_affSpan`（private） | - | 通用桥：任意 Affsign 点 ∈ affineSpan (s∪t)（vsub 望远镜和 + vadd_mem_iff_mem_direction） |
| `AFF_GT_SUBSET_AFFINE_HULL` | Collect_geom 同名 | affGt s t ⊆ affineSpan (s∪t)，通用桥包装 |
| `pa18_affSpan2_subset_affGe` | Collect_geom.AFFINE_HULL_SUBSET_AFF_GE | 2+1 具体形（stem 对 + 单 tip，tip ∉ {u0,u1}）：lineMap 刻画 + pa18_toFinset3 求和拆分；W1 具名微件 3 |
| `pa18_nullSet_affGe2` | Conforming.NEGLIGIBLE_AFF_GE_2_1 本地化 | **无前提强形式**（Lean 的 Coplanar 是三见证形，退化 stem 无需分情况）：affGe {u0,u1} {v} 测零；经 pa18_coplanar_measure_null（:4534 私有 kit） |
| `pa18_nullSet_union` | NULLSET_RULES 并集半 | measure_union_le + le_antisymm |
| `pa18_nullSet_subset` | NEGLIGIBLE_SUBSET | measure_mono_null |
| `pa18_azim_ne0_ncol` | Local_lemmas.AZIM_DEGENERATE 逆否 | az ≠ 0 ⟹ 两定义三元组均非共线 |
| `pa18_azim_sym2_ne` | Local_lemmas.AZIM_EQ_0_SYM2 | az≠0 在末两参换位下不变（azim_compl + if_pos） |

interpret 微件（IN_AFF_GE_INTERPRET_TO_AFF_GT_AND_AFF）**无需单列**：HOL :4059 的
使用流 = x ∉ affine hull {u0,u1} ⟹ ¬Collinear3 u0 u1 x（经
pa18_affSpan2_collinear 逆否）+ pa18_affGe_affGt_of_ncol（PA18:1192 已有 private）
即得 x ∈ affGt；双向桥（affSpan2_collinear/collinear3_affSpan2）已入块，W4 按
此两步接线即可（已写入 §5）。

## 2. 剩余 sorry

- PA18 文件：43 → 39（−4；BDXKHTW_PREP_LEMMA/BDXKHTW/EWYBJUA 及上游各章 sorrory
  维持原位，本 lane 未触碰）。
- 定理证明 sorry 与 def 桩口径：本轮无 def 桩新增，无消费新桩。

## 3. 禁区合规自证（机检）

对照基线 /tmp/origPA18_pb.lean（555a3532…）：
- **删除行 = 恰 4 行，逐行均为 `  sorry`**（COPLANAR_UNION/AFF_INTER_IMP_COPLANAR/
  WEDGE_GE_COMPLEMENT/WEDGE_COMPLEMENT 原位），零结构性删除。
- **新增行禁词机检**：`diff | grep '^>' | grep -inE "sorry|admit|native_decide"`
  → 0 命中。
- **hunk 清单**（diff -U0，全部在禁区外）：
  - `@@ -1987 +1987,52 @@`（COPLANAR_UNION 原位）
  - `@@ -6983 +7034,95 @@`（AFF_INTER_IMP_COPLANAR 原位）
  - `@@ -7028 +7173,55 @@`（WEDGE_GE_COMPLEMENT 原位）
  - `@@ -7033 +7232,31 @@`（WEDGE_COMPLEMENT 原位）
  - `@@ -8498,0 +8728,10 @@`、`@@ -8499,0 +8739,254 @@`（文件末追加块）
  - 禁区 `pa18_ccCell_swap`(:4577-4620)、`CFFONNL`(:4623-4700)、文件头债务注记
    (:130-160) 逐字节未动。
- ** PackingAuto25.lean 未触碰**（工作区内其脏文件为前车道遗留，未纳入本交付）。

## 4. 三分类统计

- 机械未填：0（本轮目标 W1 全数闭合，W2 全数闭合）。
- 卡具名桥/外部锚：BDXKHTW_PREP_LEMMA（W3，前置已全备：WEDGE_INTER_AFF_GE、
  AFF_GE_SUBSET_WEDGE_GE、本波 6 微件 + 测度胶水全就位）；BDXKHTW（W4，卡池 A
  CFFONNL STATEMENT-FIX + W3）；EWYBJUA（W6，卡 W4）。逐枚具名如上。
- 疑似假陈述：0。

## 5. 给 W3/W4/W5 的上下文笔记

1. **W3（PREP :6959）就绪度 100%**：HOL :3767-3903 十步装配的全部 kit 已在
   PA18：NULLSET s 步 = `pa18_nullSet_union` + `pa18_nullSet_affGe2`（注意：
   本地版无共线前提，直接用）；X'/X'' 非共面步 = `COPLANAR_UNION`（X' 交楔/交补楔
   非空由 GBEWYFX+hy/hx 给出）+ `pa18_nullSet_subset`；第 6/7/9 步 =
   WEDGE_INTER_AFF_GE(:6900)/AFF_GE_SUBSET_WEDGE_GE(:6936)/
   pa18_affSpan2_subset_affGe；rijs 步 = RIJRIED（PA4 BumpP4，闭包内）+
   EDGE_IMP_K2。测度胶水照 :4534 pa18_coplanar_measure_null 先例。
2. **W4（BDXKHTW :7002）接线图**（池 A CFFONNL 落地后）：反证 + PREP 四件套；
   CONNECTED_SEGMENT_NOT_COVERED(:1996) 给 p,q 间 x；x ∉ affine hull {u0,u1}
   （AFF_INTER_IMP_COPLANAR 路线，同本波 :7034 实现）；然后
   `pa18_affSpan2_collinear` 逆否（或其 contrapositive）得 ¬Collinear3 u0 u1 x，
   `pa18_affGe_affGt_of_ncol`（:1192 private）得 x ∈ affGt —— HOL :4059 的
   interpret 步即此两行，无需再建 disjunction 形。cc 二择支照 HOL :4063-4095
   （ZASUVOR 负支已证 :2295）。
3. **W5（PA25 MCELL_IN_WEDGE）**：WEDGE_COMPLEMENT/WEDGE_GE_COMPLEMENT 现已真证
   于 PA18（PA25 闭包含 PA18），顶片分支直接引；AZIM_ZERO_SHIFT 前向引用仍照
   p25_dihV_ne_zero 先例内联。
4. **方向/实例坑（本波实测，望沉淀 §5.3/§5.4）**：
   - `direction (affineSpan …)` ↔ `vectorSpan …` 仅有定理级等式
     （direction_affineSpan）；在 WithLp V3 上任何把 `vsub_mem_direction` 结果
     ascription 成 vectorSpan 成员的写法都会 5M 心跳 whnf/isDefEq 超时——
     解法 = 陈述保持 `.direction` 形式，或在 have 后 `rw [direction_affineSpan]
     at h`。`rw [vectorSpan_def]` 产生的 image2 生成集成员是未 β-约简的
     双参 lambda，`rw [vsub_self]`/show 都会超时或失配——一律改
     `vectorSpan_eq_span_vsub_set_right k h₀`（单参形式 + `rw [hu]` + show）。
   - `Set.mem_union` 本版 x/a/b 全显式：`(Set.mem_union z s t).1 h`。
   - `collinear_pair` 的 k 显式：`collinear_pair ℝ a b`。
   - `obtain ⟨a,b⟩ := h` 会**清空 h**——后续还要用 h 时改 `have a := h.1;
     have b := h.2`。
   - `le_of_not_le` 本版不存在 → `(le_or_gt x y).resolve_left`。
   - `Set.mem_diff` 已弃用（→ `Set.mem_sdiff`），行为不变仅警告。
   - `rw [if_pos hc]` 的 hc 刻画须与 if-条件逐字同形（Or.inl/Or.inr 极性照
     azim 定义的析取次序）。
   - `finrank` 链收口：ℤ-目标用 `exact_mod_cast le_trans …`（Int.ofNat_le.mp
     对裸字面量 2 不 Bang）。
   - `nullSet` 是 def：展开用 `show MeasureTheory.volume … = 0` 或
     `have : volume … = 0 := hs`，`rw [nullSet]` 不可用。
