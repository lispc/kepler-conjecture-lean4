# DELIVERY.md — lane scsgeneric-w5cB3（W5c-B 第三波：LA37 `SUB_LUNAR` 巨证分段 1–6）

**一句话结论**：把 HOL `lunar_deform.hl:528-1830`（≈1,300 行）的 `SUB_LUNAR_DEFORM_LEMMA`
切成 **8 段**，本波交付 **前 6 段** = 9 件 private `w5cB3_*`（6 段件 + 3 助件），全部零 sorry、
`#print axioms` 标准三；`Work.lean` = HEAD **94191bfc** + 纯插入（+354 行 / 0 删除），
整文件 **RC=0、0 error**，own-sorry 保持 **19**（按编排者裁定：本波不追 `19→15–17`，
不为计数消费 sorried 件）；kit `git apply --check` PASS @94191bfc，零新 import、零搬债。
剩余 2 段（段7/段8）逐条给出 HOL 行段、消费点、依赖缺口与 B4 工单（§3）。

## 1. 分段交付表（6 段 / 9 件，全部标准三）

| 段 | 件（private） | 公理面 | HOL 行段（起点子目标） | 证法一句 |
|---|---|---|---|---|
| 1 | `w5cB3_image_preserves_lunar` | 标准三 | 551–604 | `Lunar` 给 `{v,w}⊆V`、`v≠w`；`hpin` 在 `u≠v,u≠w` 下钉住 → `f v t=v`、`f w t=w`，故 `{v,w}⊆(f·t)''V` |
| 2 | `w5cB3_image_sdiff` | 标准三 | 605–694 | 对 `x⊆V` 逐点 ext：`z=u` 走 `{f u t}`，`z≠u` 由 `hpin` 固定；逆向由 `x\{u}⊆V` 钉住 / `u∈x` 取原像 |
| 2b | `w5cB3_image_V_eq` | 标准三 | 663–690 | 段 2 取 `x=V` + `if_pos hu` + `Set.union_singleton`：`(f·t)''V = insert (f u t) (V\{u})` |
| 3 | `w5cB3_image_ncard_two` | 标准三 | 630–694 | dropout 式；`u∈x` 时 `(x\{u}).ncard=1`（`ncard_sdiff_singleton_of_mem`），`f u t∉x\{u}` 由 `hsep`+`hpin` 反证，`ncard_insert_of_notMem` 得 2；`u∉x` 时 `x\{u}=x` |
| 4 | `w5cB3_affineSpan_triple_repr`（助件） | 标准三 | 862–900 | `affineCombination ℝ` over `Fin 3`（`p=![0,v,u]`，`Set.range p={0,v,u}`），权重零延拓到 `univ`，`Fin.sum_univ_three` 拆三槽 → `x=c1•v+c2•u` |
| 4 | `w5cB3_affGt_window` | 标准三 | 789–998 | `uh=u-c•v`（`c=(u·v)/(v·v)`）⊥`v`；`uh≠0` 反证共线；`ContinuousAt` 给 `d`；`w∈span{0,v}` ⇒ `span{0,v,w,u}=span{0,v,u}`；坐标 `c1,c2` 代入正交分解得 `(c2-1)²‖uh‖²<‖uh‖² ⇒ c2>0`；`affGt_pair_iff` 收口 |
| 5 | `w5cB3_mem_affGt_self`（助件） | 标准三 | 999–1017 用 | 显式 `Affsign` 见证 `f w = if w=z then 1 else 0`：`∑=1`、`z=1•z`、`f z=1>0`；**免互异**（`z=0`/`z=v` 也成立） |
| 5 | `w5cB3_affGt_window_all` | 标准三 | 999–1017 | 段 4 给 `d`；`u'=u` 直用窗口，`u'≠u` 由 `hpin` 固定为 `u'`，再用 self-cone 助件 |
| 6 | `w5cB3_lunar_window` | 标准三 | 1750–1830 | 总装：`e'=min (min (-a) b) e`；窗口 ⇒ `t∈Icc a b`；`¬Circular` 由窗口化交空假设 `hsep` 直接反证；`{v,w}⊆像` 消费段 1；`v≠w`/共线由 `Lunar` 保持 |

插入位置：`lean/Kepler/Text/LocalAuto37.lean` 的 `AZIM_PI_LEMMA_p37` 之后、
`/-! ## The SUB_LUNAR_DEFORM_LEMMA giant ... -/` 之前（新节
`/-! ## w5cB3 kit ... -/`，Work.lean 956–1309 行）。所有件 `private`、前缀 `w5cB3_`。

## 2. 消费图（段 → 消费者）

| 段 | 直接消费者 |
|---|---|
| 段1 pin/image-lunar | 段6（`{v,w}⊆像`）；B4 `SUB_LUNAR` 总装 |
| 段2 dropout | 段3；B4 段7/段8（边像 → 2 元 / 点像） |
| 段3 边像保基数 | B4 段7（`{v,w}∈image E` 取 `{a,b}` 形） |
| 段4 uh 窗口 | 段5；B4 段7（`f u t∈affGt{0,v}{u}`） |
| 段5 全顶点 self-cone 窗口 | B4 段7（`f u' t∈affGt{0,v}{u'}`，HOL 999–1017 的原样消费点） |
| 段6 收尾装配 | B4 `SUB_LUNAR` 体末步（把段7/段8 的窗口化输出接到 `Lunar` 结论） |

## 3. 剩余段划分图 + B4 工单

全 8 段的段号 / HOL 行段 / 消费点 / 预计 Lean 行数：

| 段 | HOL 行段 | 消费点（HOL 件 → 树内状态） | 预计行数 | 状态 |
|---|---|---|---|---|
| 1–6 | 551–604, 605–694, 630–694, 789–998, 999–1017, 1750–1830 | 见 §1 | 276（已落） | ✓ 本波 |
| 7a | 695–788 | `HKIRPEP_ALT_p37`（两半角度 `=π`、`i/j` 迭代分解、`CARD_V_TWO_HAFL_CIRCLE`、`AFF_IVS_RHO_NODE_EQQ`、`LOFA_IMP_LT_CARD_SET_V`、`CVX_LO_IMP_LO`）→ `u∈affGt{0,v}{ρ v} ∨ u∈affGt{0,w}{ρ w}` | 120–180 | blocked：LA6 twins（不碰清单） |
| 7b | 1018–1532 | 段4/5 + `LUNAR_IMP_IN_TWO_HAFLS_PLANE`、`TOW_POINTS_IN_IMP_AFF_GT_SUBSET`（净）、`AFF_GT_MONO_TRANS`、`NOT_COLL_RHONODE_SND_POINT`、`LOFA_IMP_NOT_COLL_IVS` → 每条边锥落在两半之一 | 250–350 | blocked：LA6 twins + LA5 fan-rho |
| 8 | 1533–1750 | 段7 + `AZIM_PI_LEMMA_p37`（净）、`COLL_IN_AFF_GT_INTER_EMPTY_p37`（净）、`AFF_LT_SUBSET_AFF11_p37`（净）、`IN_CONV0_IMP_AFF_EQ1_p37`（净）+ `LOCAL_RHO_NODE_PAIR_E`、`Topology.disjoint_fan3`、`LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`、`CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS` → `∀ s∈image E, u'∈image V, affGt{0}s ∩ affLt{0}{u'} = ∅` | 200–300 | blocked：LA5/LA6 |
| — | 528–550, 604 | `HKIRPEP` 拆包 + `DISJTINCT_PROPERTY_p37`（净）+ `CONCL` 缩写 | 30–50 | B4 总装样板 |

**B4 具体工单（按序）**：
1. **单列重制 LA6 twins**：`HKIRPEP_ALT_p37`（`Local_lemmas1.CARD_V_TWO_HAFL_CIRCLE` 迁移）
   与 `LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37`；若其它车道先落 twins，直接复用。**不要**在本波
   或 B4 以 sorry 消费方式闭段（会污染 `SUB_LUNAR` 公理面）。
2. **段7a 以假设形落绿**：把 HKIRPEP 结论（角度、`i/j`、两半集合等式）作为段7a 的**显式
   假设** `hkir`，这样即使 twins 未净，段7a 也可先证成标准三；twins 净后由一行装配消费。
3. **段7b 以段4/5 + `LUNAR_IMP` 结论假设形落绿**：需要 `LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37`
   的全称结论作假设（单点 `u ∈ V\{v,w}` → 两半之一），以及 `TOW_POINTS_IN_IMP_AFF_GT_SUBSET_p37`
   （已净）、`AFF_GT_MONO_TRANS`/`NOT_COLL_RHONODE_SND_POINT`/`LOFA_IMP_NOT_COLL_IVS`
   （LA5 重制件或就地以假设形）。
4. **段8** 同法：把 `LOCAL_RHO_NODE_PAIR_E`（每条边 `{v,ρ v}` 形）与 `LUNAR_IMP`
   的角度 `=π` 结论假设化；净件（`AZIM_PI_LEMMA`/`COLL_IN_AFF_GT_INTER_EMPTY`/
   `AFF_LT_SUBSET_AFF11`/`IN_CONV0_IMP_AFF_EQ1`）直接消费。
5. **`SUB_LUNAR_DEFORM_LEMMA_p37` 总装**（预计 40–70 行）：
   `obtain ⟨e₁,he₁,hsep₁⟩ := DISJTINCT_PROPERTY_p37 ...`；`obtain ⟨d,hd₀,hd⟩ := w5cB3_affGt_window_all ...`；
   段7/段8 给出 `∀t, |t|<d → t∈Icc a b → hsep`；`exact w5cB3_lunar_window ... ⟨min e₁ d, ...⟩`；
   注意窗口顺序：HOL 的 `e = min e₁ d`，`e₁ = min (-a) b` 已封在段6 内。
6. 之后才是 `MHAEYJN_CONVEX_LOCAL_FAN_p37`（SUB_LUNAR + `XRECQNS_UPDATE` + hypermap kit）
   与 `MHAEYJN_p37`（B5，工单同 w5cB2 §5）。

**估算**：B4 若 twins 单列先行，段7a/7b/8 假设形 + 总装 ≈ 0.6–1.0 波（twins 另计 0.5–1 波）；
若 twins 与本文件同波重制，≈1.5 波。

## 4. 19 件 own-sorry 逐件表（HEAD 94191bfc 行号）

| # | 件 | HEAD 行 | 本波不可动原因（一句话） | 下波归属 |
|---|---|---|---|---|
| 1 | `EDGE_IN_LOCAL_FAN_DET_RHO_NODE_p37` | 683 | LA5 fan-rho 物质（`LOFA_IN_E_IMP_IN_FF`+`DETER_RHO_NODE`，不碰清单） | B5+ |
| 2 | `HKIRPEP_ALT_p37` | 796 | LA6 twin（`CARD_V_TWO_HAFL_CIRCLE`），不碰清单 | B4 单列重制 |
| 3 | `LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37` | 814 | 消费 #2，不碰清单 | B4（#2 后） |
| 4 | `SUB_LUNAR_DEFORM_LEMMA_p37` | 961 | 主体；段1–6 已落，段7/7b/8 依赖 #2/#3 + LA5 | B4（twins 后总装） |
| 5 | `LOCAL_FAN_SET_E_p37` | 978 | fan `E` 物质（`LOCAL_RHO_NODE_PAIR_E`），不碰清单 | B5+ |
| 6 | `LOCAL_FAN_FACE_FF_p37` | 985 | 同上（`LOCAL_FAN_RHO_NODE_PROS*`） | B5+ |
| 7 | `BIJ_AND_MAP_COMM_p37` | 1044 | `ELMS_OF_HYPERMAP_HYP`（Wrgcvdr）kit 未移植 | B5+ |
| 8 | `NODE_EDGE_COMM_LEMMA_p37` | 1056 | 同 #7 | B5+ |
| 9 | `HYP_ISO_LEMMAA_p37` | 1079 | 同 #7 + `dih2k` 基数转移 | B5+ |
| 10 | `XRECQNS_UPDATE_p37` | 1418 | `Deformation.XRECQNS`（deformation.hl）未移植，不碰清单 | B5 单列 |
| 11 | `IVS_RHO_NODE_V_IN_FF_p37` | 1631 | LA5 fan-rho（`LOCAL_FAN_RHO_NODE_PROS2`+`LOCAL_FAN_IVS_IN_V`） | B5+ |
| 12 | `CROSS_IN_SAME_DIRECTION_p37` | 1670 | LA5（`RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT`） | B5+ |
| 13 | `ITER_CROSS_SAME_DIRECTION_p37` | 1683 | 消费 #12 | B5+（#12 后） |
| 14 | `ITER_IN_AFF_GT_2_1_p37` | 1695 | LA5（`LOCAL_FAN_CHARACTER_OF_RHO_NODE3`） | B5+ |
| 15 | `AZIM_PI_ITER_LOCAL_FAN_p37` | 1707 | 消费 #14（`AZIM_PI_LEMMA` 已净） | B5+（#14 后） |
| 16 | `LOCAL_CONVEX_NOT_COLLINEAR_p37` | 1719 | 消费 #3 + `CVX_LO_IMP_LO` | B4/B5（#3 后） |
| 17 | `LOCAL_FAN_RHO_NODE_PROS2_p37` | 1727 | LA5 fan-rho 物质，不碰清单 | B5+ |
| 18 | `MHAEYJN_CONVEX_LOCAL_FAN_p37` | 1737 | 消费 #4 + #10，不碰清单 | B4/B5 |
| 19 | `MHAEYJN_p37` | 1775 | 消费 #18（+#4），不碰清单 | B4/B5 |

本波 own-sorry **19 → 19**（零变化，符合编排者裁定）；数字下降留给 B4 闭 #4 时。

## 5. 搬债审计（docs/e2e-reachability-map.tsv，命令 `grep -c <name> <map>`）

| name | 地图行数 |
|---|---|
| `w5cB3` | 0 |
| `SUB_LUNAR_DEFORM_LEMMA` | 0 |
| `LocalAuto37` | 0 |
| `lunar_deform` | 0 |
| `affGt_pair_iff` | 0 |
| `norm_sq_eq_dot` | 0 |
| `collinear3_iff_smul` | 0 |
| `MHAEYJN` | 0 |

**零搬债**：8 件新件体内不引用任何 sorried 件；消费的全是库内净证件
（`affGt_pair_iff`、`norm_sq_eq_dot`、`inner_eq_dot`、`collinear3_iff_smul`/`collinear3_of_eq`、
`collinear_pair`、`affineSpan_insert_eq_affineSpan`、`mem_affineSpan_iff_eq_affineCombination`、
`Finset.affineCombination_eq_linear_combination`、`Fin.sum_univ_three`、`Metric.continuousAt_iff`
及 Mathlib 范数/点积/基数 kit）。三大目标公理面零漂移（仍 `sorryAx`）。

## 6. 验收自报（编排者复核口径）

| 项 | 读数 | 命令/日志 |
|---|---|---|
| 分段件 | **6 段 / 9 件**（目标 3–4，编排者上限 6 段） | §1 |
| 整文件 RC | **0** | `logs/final_check.log`，`lean` exit 0 |
| 整文件 error | **0** | `grep -c ': error:' logs/final_check.log` = 0 |
| own-sorry | **19**（基线 19） | `grep -c 'declaration uses \`sorry\`' logs/final_check.log` = 19 |
| kit 形 | 纯插入：**+354 行 / 0 删除**（单 hunk） | `git apply --stat`；`grep '^-' kit` 仅 `---` 头 |
| `git apply --check` | **PASS @94191bfc** | 主仓只读复核 |
| 新件公理面 | 8/8 = `[propext, Classical.choice, Quot.sound]` | `logs/probe_work2.log` |
| 三大目标 | `SUB_LUNAR`/`MHAEYJN_CONVEX_LOCAL_FAN`/`MHAEYJN` = `[propext, sorryAx, Classical.choice, Quot.sound]`（零漂移） | 同上 |
| 零新 import | diff 无 `import` 行 | `grep '^[+-]import' kit` = 空 |
| 预算 | 工具调用 ~76/120；wall ~2.6h/3h | 见 §7 |

## 7. 预算自报

- 工具调用 ~76/120（含 6 轮 standalone 整文件编译 ≈ 4–5 min/轮 + 5 轮小探针 API 核实）。
- wall ~2.6h/3h。
- 关键教训：`subst` 在 `z = v`（z 局部变量、v 区段变量）时会消去区段变量 → 用 `rw`；
  `Set.mem_union` 带显式参数（`Set.mem_union.mp` 不可用）→ `rw [Set.mem_union] at h`；
  V3 点积的减法/数乘展开要走 `WithLp.ofLp_sub`/`WithLp.ofLp_smul`；
  `norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero` 打印为乘法形 → `simpa [pow_two]`。
