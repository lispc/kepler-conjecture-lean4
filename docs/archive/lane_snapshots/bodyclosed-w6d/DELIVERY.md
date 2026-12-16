# DELIVERY — bodyclosed-w6d（W6d：两份 draft 的 tactic 残差全部清零，fan7/FAN 装配器 + localFan/azimInFan 两顶石与装配件全落 kit）

- 日期：2026-10-28。发车 HEAD = **566b8117**；交付完成时编排者已推进至 500c61f7，但
  `566b8117..HEAD` 无任何触及 ClosedSyKit.lean 的提交（文件仍 3719 行），`git apply --check`
  **两个 HEAD 上均 PASS**（@566b8117 首验 + @500c61f7 复验）。主仓 tracked 零改动、
  仓内零未跟踪文件（`git status --porcelain` 空 ✓；cwd 全程 /tmp/bcw6d/）。
- **一句话结论**：**四重点件全部闭合**——`w6ccs_fan7_of_limit` / `w6ccs_FAN_of_limit`（(A)
  fan7/FAN 装配器）与 `w6bcs_localFan_of_FAN` / `w6bcs_azimInFan_le_pi`（(B) 两顶石）全部 RC；
  两份 draft 的 17 件**一件不剩、零残差**（**无 Kit-draft-w6d.lean**）。
  整文件（3719 → 4932 行）standalone 编译 **RC=0、0 error、`uses 'sorry'` 恰 1**（= CLOSED_SY_cs
  债根本体，132 行，未触碰）。kit = 纯插入 **+1213 / 0 删除**（`end W6cKit` :3717 之后、
  `end Kepler.Text` 之前插 `section W6dKit … end W6dKit`），单路径、`git apply --check` **PASS**
  @566b8117。零新 import、零 `open Classical`、新件零 sorry/admit/native_decide、零改既有声明。

## 1. 件清单（17 件，全部 `#print axioms` 实测 = 标准三 `[propext, Classical.choice, Quot.sound]`）

| # | 件 | 可见性 | 来源 |
|---|---|---|---|
| 1 | `w6ccs_fan7_vv` | private | (A) fan7 顶点×顶点面 |
| 2 | `w6ccs_fan7_ev` | private | (A) 边×顶点面（NEG 分支补 `h2yz` 喂 kill_strong） |
| 3 | `w6ccs_fan7_ve` | private | (A) 顶点×边面（ev + inter_comm） |
| 4 | `w6ccs_fan7_ee_shared` | private | (A) 边×边共享端点面（四向统一，即时化 `w6ccs_false_of_planar_inter`） |
| 5 | `w6ccs_fan7_ee_disj` | private | (A) 边×边不交面（9 块级联；前置 `have hk3 : 3 ≤ k := hsys.1.1`） |
| 6 | **`w6ccs_fan7_of_limit`** | public | (A) 重点件：W6c 主装配器（前提形逐字 = `w5cs_false_of_limit_wall` 参数表） |
| 7 | **`w6ccs_FAN_of_limit`** | public | (A) 重点件：`w3cs_FAN_of_clauses L … (w6ccs_fan7_of_limit …)` |
| 8 | `w6bcs_card_darts` | public | (B) `|dart1OfFan| = 2·ncard F_SY` |
| 9 | `w6bcs_orders_edge` | public | (B) edgeMap 阶 2（draft 已含 h7，本波直接 RC） |
| 10 | `w6bcs_orders_node` | public | (B) nodeMap 阶 2 |
| 11 | `w6bcs_faceMap_iterate_out` | public | (B) dart 外不动点（draft 已 RC，本波无残差） |
| 12 | `w6bcs_orders_face` | public | (B) faceMap 阶 k |
| 13 | `w6bcs_dih2k` | public | (B) DIH2K_FAN_HYP_SY 重证 |
| 14 | **`w6bcs_localFan_of_FAN`** | public | (B) 重点件：S-I 顶石（localFan_p4 全展开） |
| 15 | `w6bcs_mixed_ge_of_azim_le_pi` | public | (B) S-K 桥 A |
| 16 | `w6bcs_azim_le_pi_of_mixed_ge` | public | (B) S-K 桥 B |
| 17 | **`w6bcs_azimInFan_le_pi`** | public | (B) 重点件：S-K 顶石（azimInFan ≤ π 极限迁移） |

## 2. 残差 ↔ 修法（接 w6c DELIVERY §4 与 w6b DELIVERY §0 清单编号）

### w6c §4（fan7 装配层）
1. **fan7_ev NEG 分支 hvs-decode** → 根因有二：(i) kill_strong 缺 `h2 : 2 ≤ ‖y-z‖`/`hup` 两槽——
   由 `hnc` 经 `collinear3_pair_right` 得 `y ≠ z`、再 `hsep y z …` 造 `h2yz` 补喂；
   (ii) `aff_ge_eq_aff_gt_union_aff_ge` 的 RHS 三并是**左结合** `(affGt ∪ affGe{y}) ∪ affGe{z}`——
   `Or.elim` 树整体改 `rcases hu1 with (hgt | hry) | hrz` 三叶。
2. **ee_shared 四 combo hvs-hint 等值原子 decode** → `hyv`/`hvw` 弃 rcases 改
   `simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1` 确定性 decode（`Set.mem_insert_self`
   已不存在，`Set.mem_insert_self` → `Set.mem_insert _ _`）；hint 反向 `⟨Or.inr h, Or.inl h⟩`
   （原 `rfl` 系笔误）；正向 `obtain ⟨h1, h2⟩ := h` 后 `rcases … <;> rw [h1] at h2`
   （`rw … at h.2` projection-at 在本 Lean 报 "Unexpected term h.right"，不可用）。
3. **四 combo 结论 rw 序列** → 删除前置 `rw [hvs]`（目标 RHS 保持交集形，`edges_shared` 结论的
   RHS = `affGe {0} {b}` 恰由 hint 收口）；seteq 链 `[swap, identification(±ext/tauto), hint]`，
   其中 rw 已闭目标的 from-by 删去 ext 尾（否则 "No goals"）；`hyy1`/`hzz1` 链方向改
   `hv1.symm.trans hv2` / `hv2.symm.trans hv1`；hupbc 槽（hadj2 运载）四向分别改
   `rw [hyy1]`（combo1）、`rw [norm_sub_rev, ← hzz1]`（combo2/4）、`rw [← hyy1]`（combo3）。
4. **ee_disj hkill1/hkill2 + 9 块树** → hkill 槽位修正（hkill2 侧 h3/h4 直接喂
   `h2yy1/h2zy1/h2yz1/h2zz1`，无 norm_sub_rev）；`(gt,gt)` 叶 = `(w6ccs_false_of_planar_inter …).elim`；
   hkill 调用补 t-slot `x`；树改 `rcases hx1 with (g1 | ry) | rz`（左结合∪的 rcases 模式）；
   各叶按「ray×ray → VEC0 / ray×gt → hkill」配对；(gt,gt) 叶同此树首。
   另 **ee_disj 需前置 `have hk3 : 3 ≤ k := hsys.1.1`**（hadj 的两个 by-omega 槽）。
5. **fan7_of_limit 共享四向 hvs-decode** → hyz/hy1z1 槽直接 `hne j`/`hne j'`（删 hpinj 包裹）；
   `hzz1ne`/`hzy1ne`/`hyy1ne` 重推：经 `w6bcs_hne hsys hs hf hk3 L hL j`（**prev≠next 形**）+
   prev-transport（`congrArg w6bcs_prev` + `w6bcs_prev_finNext`）——he/hyz1 组合出
   `w6bcs_prev j = j'` 即反驳；hvs 四向 by-块改 `rw [← hyeq]; ext t; simp only …; rintro ⟨h1,h2⟩`
   平坦析取 + `exact h2` / `absurd (h1.symm.trans h2) h…ne`（叶证明的是 `t = L j` 等，非 False）；
   ve 分支参形改 j'-组（ev/ve 的 y,z,v 对位）；vv 的 h2-lambda 改 `congrArg (vecmatsV3_p4 L) hc`；
   disj 分支改 `hdisj0`-have + `rw [hdisj0, w5cs_affGe_empty]` 后 exact ee_disj（其结论 RHS
   已是 `{0}`，hvs 的 seteq 直接收口主目标）。

### w6b §0（装配件）
1. **card_darts heq ∪-分支** → `rw [← hj]` 后走 `simp only [Fan.dart1OfFan, Set.mem_setOf_eq];
   rw [Set.pair_comm]; exact ⟨j, Set.mem_univ _, rfl⟩`（dart1OfFan = `{d | {d.1, d.2} ∈ E}`）；
   `rw [Finset.mem_union] at hd'`（Set-union 目标）→ `(Set.mem_union _ _ _).mp hd'`。
2. **orders_edge h7** → draft 已含（`Nat.mod_eq_of_lt` + `show (1:k) % k = 1`），本波零残差直接落。
3. **orders_node fwd `⟨_,_,by⟩` 第三参** → hmem2 以**运载后 dart** `(L (finNext (prev j)), L (prev j))`
   形式独立 prove（witness 仍 `w6bcs_prev j`，show + `Set.pair_comm`）；主链单条 rw 列表：
   `[iterate_succ_apply, iterate_one, nodeMap_apply hmem1, nFanPair_next j, show-pair
   （congrArg (vecmatsV3_p4 l) (finNext_prev j).symm 运载）, nodeMap_apply hmem2,
   nFanPair_prev (prev j), finNext_prev]`；rev 分支 hmem3 同法（`⟨finNext t, univ, rfl⟩`），
   并删闭链后多余的尾 `rfl`；inline `(d := …) (by …)` 形式在 rw 列表内**不解析**（"unexpected
   identifier"），一律改 hmem-have 前置。
4. **faceMap_iterate_out succ 分支 rw 顺序** → draft 已含 `rw [Function.iterate_succ_apply', ih, h1]`，
   本波零残差直接落。
5. **dih2k hp set 形** → 单条 `rw [w6bcs_darts_eq l hfan hk2 hinj] at hs3 ⊢`（不做 darts_coe——
   `Finset.mem_coe.mp` 已给 Set-coe 形，先 coe 会毁掉 darts_eq 的 LHS 模式）；叶 rw 链补
   `← w6bcs_hyp_eq` / `w6bcs_hyp_eq` 往返运载 `w6bcs_face_fwd/rev`（其 LHS 挂 `hyp_p4`）与
   `w6bcs_nodeMap_image_fwd/rev`（挂 hypermapOfFan）；rev 叶补 `Set.union_comm`
   （face_rev 后 RHS 顺序翻转）。
6. **azimInFan he2/he2L** → `show` 逐字对准 image-beta 目标（LHS `{prev, fn prev}`、RHS 与目标
   集序一致），随后 he2 用 `rw [w6bcs_finNext_prev, Set.pair_comm]`、he2L 用
   `rw [w6bcs_finNext_prev]`（删 `dsimp only`——其只化 beta 不化 Set 构造，show 需的是逐字形）。

## 3. W7 接口（零改形，即喂即用）

```lean
⟨w6bcs_localFan_of_FAN hsys hs hf humem huto hL
    (w6ccs_FAN_of_limit hsys hs hf humem huto hL),
 fun x hx =>
   ⟨w6bcs_azimInFan_le_pi hsys hs hf humem huto hL
      (w6ccs_FAN_of_limit hsys hs hf humem huto hL) x hx,
    (wedge 条款 W7)⟩⟩
```
`hFAN` 槽 = `w6ccs_FAN_of_limit hsys hs hf humem huto hL`（前提形逐字 = `w5cs_false_of_limit_wall`
参数表：`hsys hs hf humem huto hL`）。两顶石的前提形同。

## 4. 预算自报

工具调用 ≈ 33/100；墙钟 ≈ 1.6h/2.5h。编译 8 发整文件 standalone（初谱 99 err → 逐轮
99→50→21→15→3→0）+ axioms 探针 1 发。主要损耗：∪ 左结合、rw-at projection 不可用、
show 的逐字对准（beta/Set 构造不折）、rw 列表内 `(d := …)` 不解析——四类各咬掉一轮。
