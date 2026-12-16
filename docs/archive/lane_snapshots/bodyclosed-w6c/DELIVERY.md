# DELIVERY — bodyclosed-w6c（W6c：缺口 2 闭 + fan7 装配链；诚实交付：缺口 2 全闭落库，fan7 装配器 tactic 残差移 Kit-draft）

- 日期：2026-10-28。HEAD = **acc09e0e**（与发车基线一致）。主仓 tracked 零改动
  （`git status --porcelain --untracked-files=no` 空 ✓；既有未跟踪 p15.log 未触碰）。
  交付目录 = `$S/`（不嵌套）。
- **一句话结论**：**缺口 2（点态平面退化反驳 `w6ccs_false_of_planar_inter`）完整闭合并落库**——
  W5b §4 钉形 + W6a §3 hdiff 修正的陈述**逐字**成立，六件全部标准三、零 sorry、零新 import。
  **fan7 / FAN 装配器未落库**：`w6ccs_fan7_of_limit` / `w6ccs_FAN_of_limit` 的数学结构
  （四类收口分派 + 缺口 2 即时化 + topstone 归约）已全部写成于 `Kit-draft-w6c.lean`
  （1178 行），余 tactic 级残差（集合置换 decode / slot 对位，清单见 §4 与 draft 头注），
  整文件 RC=1 → 按「kit 只含编译通过件」纪律移出。

## 1. 落库新件清单（kit-bcw6c.diff：纯插入 443 行、0 删除、单路径、`git apply --check` PASS @acc09e0e；整 kit RC=0、恰 1 sorry = CLOSED_SY_cs 本体）

| # | 件 | 内容 | 公理面 |
|---|---|---|---|
| 1 | `w6ccs_coords_of_planar_dot`（private） | 坐标抽取：`(y×z)·w = 0 ∧ ¬Col(0,y,z) ⟹ ∃ p q, w = p•y + q•z`。路线：`crossProduct_ne_zero_iff_linearIndependent` + `finrank_span_eq_card` + `finrank_orthogonal_span_singleton(n:=2)` + `Submodule.eq_of_le_of_finrank_eq` + `mem_span_pair`（正交补维数 2 与 span{y,z} 相等）| 标准三 |
| 2 | `w6ccs_planar_sign_aux`（private） | 纯实数符号树：α,β,γ,δ>0、α=γp+δr、β=γq+δs、D=ps−rq>0 ⟹ 五支（A: s>0∧q<0；B: r<0∧p>0；C: p>0∧q>0；C': r>0∧s>0；E: q=0∧r=0）| 标准三 |
| 3/4 | `w6ccs_ne_of_coeff` / `w6ccs_ne_of_coeff'`（private） | 坐标第二/第一系数非零 ⟹ 点 ≠ 基点（独立性杀，供支 A–C' 的点相异性） | 标准三 |
| 5 | `w6ccs_planar_kill_pos`（private） | D>0 五支杀：A/B → 顶点入对面 gt → `w6acs_indep_gt_kill`（4ponits）；C/C' → y1/z1 入 gt(y,z) → 同杀；E → 同射线 `w6acs_same_ray_dist_lt2`（hdiff 分派 y=y1 与否）| 标准三 |
| 6 | **`w6ccs_false_of_planar_inter`（公开，缺口 2 本体）** | 陈述逐字 = 任务书（含 hdiff）：双 gt 交点 + 四点共面 + hdiff ⟹ False。主证：坐标抽取 + 唯一性（`w6acs_smul_indep`）+ D≠0（hnc2 反驳，含翻转系数的 collinear 构造）+ WLOG D>0（y↔z 换基调用 kill_pos）| 标准三 |

供挂数据全部已闭合消费：hann ← `hL.1`；hadj ← `w3cs_row_adj_cstab`（`w6bcs_row_fin` 换行）；
hsep ← `w3cs_two_le_row_of_BSY1body` + `w3cs_two_le_next_fin`；hpl ← `w5bcs_planar_of_mem_affGt_inter`；
¬Col ← `NONPARALLEL_BALL_ANNULUS`；hdiff ← 不交时平凡 / 共享时已验（w6a 先例）。

## 2. fan7 四类 ↔ 件对照（本波状态）

| 面 | 状态 |
|---|---|
| 顶点×顶点 | `w6ccs_fan7_vv` **已写成**（VEC0 + `w5cs_affGe_empty` + `w4cs_zero_mem_ray`；h2 挂参形 `p≠q → 2≤`）——在 Kit-draft，tactic 残差仅 hint 规整 |
| 边×顶点 / 顶点×边 | `w6ccs_fan7_ev` / `w6ccs_fan7_ve`（**ve 由 ev + 显式 `Set.inter_comm` 派生**）已写成：v∈{y,z} 走顶点恒等式 + `aff_ge_eq_aff_gt_union_aff_ge` 展开；v∉ 走 `w6acs_gt_ray_kill_strong`（gt 叶）+ VEC0（ray 叶）+ `w4cs_zero_mem_cone` ——在 Kit-draft |
| 边×边（共享端点） | `w6ccs_fan7_ee_shared` 已写成：四向统一（v = y/z × v = y1/z1），内部对 `w6acs_fan7_edges_shared` 以 `hplanar := w6ccs_false_of_planar_inter` 即时化（**缺口 2 已闭合，无挂参**）——在 Kit-draft |
| 边×边（不交） | `w6ccs_fan7_ee_disj` 已写成：9 块级联，(gt,gt) 块 = `w5bcs_planar_of_mem_affGt_inter`（topstone，序列前提在装配器前提形内）→ 缺口 2；ray×gt = `w6acs_gt_ray_kill_strong`；ray×ray = VEC0 ——在 Kit-draft |
| **装配器** | `w6ccs_fan7_of_limit`（前提形 = hsys/hs/hf/humem/huto/hL 统一形状）：E∪singles 解码 + 四类分派 + 共享四向（hpinj/hfinInj/hno2 链）——在 Kit-draft，残差见 §4 |
| **FAN** | `w6ccs_FAN_of_limit` = `w3cs_FAN_of_clauses L (w3cs_sUnion_E_SY_sub_V L) (w3cs_Graph_E_SY L (…row_ne_next_fin…)) (…fan1…) (…fan2…) (…fan6…) (w6ccs_fan7_of_limit …)`——随装配器在 Kit-draft |

## 3. 缺口 2 证明结构（符号树 ↔ 收口件）

坐标抽取（件 1）→ 双 gt 交点 x = α•y+β•z = γ•y1+δ•z1（`w5bcs_coeff_of_mem_affGt` ×2）→
y1,z1 平面坐标（hpl1/hpl2）→ 系数唯一性（`w6acs_smul_indep`）⟹ α=γp+δr、β=γq+δs →
D=ps−rq≠0（hnc2 反驳：s•y1−q•z1=(D)•y=0；q>0 翻转、q=0 分 p/r 符号、共线构造）→
**WLOG D>0**（y↔z 换基，全部前提对称：hpl 经 cross_anticomm 变号、hsep/hdiff 集合恒等）→
`w6ccs_planar_sign_aux` 五支 → 支 A/B：y/z = (±)•y1+(±)•z1 入 gt(y1,z1)（`w4cs_mem_affGt_two`）→
`w6acs_indep_gt_kill`；支 C/C'：y1/z1 = p•y+q•z 入 gt(y,z) → 同杀；支 E（q=r=0）：y1=p•y、z1=s•z
同射线 → hdiff 排除双双相等后 `w6acs_same_ray_dist_lt2`。**弯路存档**：D>0 的「s>0 直推」
错误（r<0 时空洞）已由乘积矛盾路线修正（p<0∧s<0: (δr>−γp)·(γq>−δs) ⟹ rq>ps 与 D>0 矛盾）。

## 4. 残差（唯一）：fan7 装配器 tactic 级（Kit-draft-w6c.lean，p4a.log 实测）

全部为集合置换 / slot 对位类，**无数学缺口**（缺口 2 已闭、四类面件已写成）：
1. `fan7_ev` NEG 分支 hvs-decode 的 rcases-rfl 代入方向与 absurd 链（正确形状已注）。
2. `fan7_ee_shared` 四 combo 的 hvs-hint：等值原子解码须手工 rcases（tauto 对等式原子失效，
   Trap 11 变体）；hX 四向经 hv1 链回 hyz（已给正确形状）；combo2/4 hbc 链补 `.symm`。
3. 四 combo 结论 rw-序列：hv2/hyy1/hzz1 等值规整 → `pair_swap` → hint → `edges_shared`
   调用（槽位表已注；建议抽 `pair_swap`/`inter_single` 小件消重）。
4. `ee_disj` hkill1/hkill2：命名参 (y:=)(z:=)(v:=) + h3/h4 rev 按 v 选取（hkill1 rev /
   hkill2 direct）+ 调用补 t-slot (x)；(gt,gt) = `(w6ccs_false_of_planar_inter …).elim`；
   VEC0 叶 = `have h0 := VEC0 …; rw [h0] at *; rw [hR]; simp`（hR 经 conv_rhs 引入）。
5. `fan7_of_limit` 共享四向 hvs-decode：hpinj 链 + `hno2`（文件内已定义）+ `hfinInj` 路线。

## 5. W7 接口

**已落库**：`w6ccs_false_of_planar_inter`（全称形、零 sorry）——任何持有
{x ∈ gt(e1) ∩ gt(e2), 四点 annulus/2-分离/邻接, hpl1, hpl2, hdiff} 的消费点直接 `exact` 反驳。
`Kit-draft-w6c.lean` 内 `w6ccs_fan7_of_limit` 的调用形（残差清零后即为 W7 喂法）：
```lean
theorem w6ccs_fan7_of_limit {k : ℕ} {d : ℝ} {s : Finset ℕ}
    {a b : ℕ → ℕ → ℝ} {J : Finset (Finset ℕ)} {f : ℕ → ℕ}
    (hsys : stableSystem_cs k d s a b J f) (hs : s = Finset.Iic (k - 1))
    (hf : f = fun j => (1 + j) % k)
    {u : ℕ → FinVec k 3} {L : FinVec k 3}
    (humem : ∀ n, u n ∈ SYset_cs k a b)
    (huto : Filter.Tendsto u Filter.atTop (nhds L))
    (hL : L ∈ BSY1body_cs k a b) :
    Fan.fan7 0 (V_SY_p4 (vecmatsV3_p4 L)) (E_SY_p4 (vecmatsV3_p4 L))
```
`w6ccs_FAN_of_limit` 同前提形，体 = W3 装配式逐字（任务书 §3 形）+ fan7 槽。

## 6. 预算自报

工具调用 ≈ 100/120；墙钟 ≈ 2.8h/3h。探针/编译 ≈ 20 发（Probe0 API 生存、Probe1 坐标+aux
×5 轮、Probe2 缺口2 ×7 轮、Probe3/4 装配 ×4 轮、Work/kit 闸 ×2）。主要损耗：Mathlib 漂移
（push_neg→push Not、Real.le 不可投影 Trap16、mul_zero/zero_mul 槽向、set-let 的 rw 穿透）、
ee_shared 四向 set-置换的 rw 全局命中副作用、以及一轮 python 补丁中途崩溃导致的部分修复丢失（重放补齐）。
