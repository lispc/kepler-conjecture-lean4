# wsewpch-w3b DELIVERY — LA3 三分法 CIZMRRH + 同节两枚仿射符号引理

- 基线: `69aea934`（BASE_COMMIT.txt）。工作区 `/tmp/wsewpch-w3b/repo`（主仓未动）。
- 唯一改动文件: `lean/Kepler/Text/LocalAuto3.lean`。
- 构建终验: `lake build Kepler.Text.LocalAuto3` **成功**（8690 jobs，exit 0；仅 linter 警告，无 error）。
- 探针审计（`lake env lean ProbeLane.lean`，输出原文逐字）:

```
'Kepler.Text.AFF_GE_TO_AFF_GT2_GE1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.CIZMRRH' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 逐件闭合清单

| # | 定理 | 新文件行号 | 状态 | HOL 对照 | 证明概要 |
|---|---|---|---|---|---|
| 1 | `AFF_GE_TO_AFF_GT2_GE1` | LA3:1997（陈述 1996–1997） | ✅ 闭合 | WRGCVDR.hl:2954 逐字同义 | 集合 ext 两侧。⊆：三系数提取（`w3b_affGe_pair_ray`）后按系数 b/c 符号四分（b=0→affGe{x}{v}，c=0→affGe{x}{u}，b,c>0→affGt 经 `Affsign.of_triple` 严格号）。⊇：affGt⊆affGe（sgn 弱化）+ 单点射线提取（`w3b_affGe_single_ray`）+ 三系数构造（`w3b_affGe_pair_intro`）。u=v 退化情形先化 {u,v}={u} 单独处理。 |
| 2 | `AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL` | LA3:2063（陈述 2062–2064） | ✅ 闭合 | WRGCVDR.hl:3011 逐字同义 | 带号射线提取（affGe 系数 ≥0、affLt 系数 <0）得 z = t•v = s•u（s<0≤t）。u≠v：若 u=v 则 (t−s)•v=0 ⇒ t=s 与符号矛盾。t≠0 后 v=(s/t)•u（`smul_right_injective`），经 `collinear3_iff_smul` 得 Collinear3 0 u v。 |
| 3 | `CIZMRRH` | LA3:2175（陈述 2174–2179） | ✅ 闭合 | WRGCVDR.hl:3056 逐字同义（`prove_by_refinement` 约 275 行） | 见下。 |

### CIZMRRH 证明结构（对照 HOL :3056–3327）

- **Case generic**（`by_cases hgen : generic_p3 V E` 正支）：
  - ¬circular：circular 见证给出 affGt∩affLt ≠ ∅，经 `w3b_affGt_sub_affGe`（= HOL
    AFF_GT_SUBSET_AFF_GE）与 generic 直接矛盾。
  - ¬∃ lunar（private `w3b_lunar_absent`，= HOL 的 dart 分析）：
    1. `localFan_p3` 拆出 H；`FAN_IMP_NOT_EMPTY_DARTS` + `dih2k_p3` 的
       `H.darts.card = 2 * FF.ncard` ⇒ FF.ncard ≠ 0；
    2. `IN_V_OF_FAN_EXISTS_DART` 给出 dart (p,q')；自配对情形经
       `DIH2K_IMP_NODE_MAP_X_DIFF_X` + nnOfHyp 不动点（azimCycle 退化
       `W_SUBSET_SINGLETON_IMP_IDE`）矛盾（HOL self_pairs 分支）；
    3. 真边情形 {p,q'} ∈ E：共线标量 q = t•p（`collinear3_iff_smul`）：
       t=0 ⇒ q=0；0<t ⇒ q∈affGe{0}{p}∩affGe{0}{q}，`FAN7_SIMPLE`（= HOL FAN7 分配律）
       + `{p}∩{q}=∅` + `affGe {0} ∅ = {0}` ⇒ q=0（同射线矛盾）；
       t<0 ⇒ −q ∈ affGe{0}{p,q'} ∩ affLt{0}{q}（`Affsign.of_triple` +
       `w3b_affLt_single_intro`）与 generic 矛盾（HOL 的 −w 子目标）。
- **Case ¬generic**：`push_neg` 得见证 v w u 与交点 z。
  - circular 成立 → 第二析取支（¬∃ lunar 由 lunar 定义第一分量直接吞掉）。
  - ¬circular → 第三析取支：z 经件 1 的分配律落入 affGt（则 circular，与 ¬circular 矛盾）、
    affGe{0}{v} 或 affGe{0}{w}；后两者经件 2 得 u≠v/w 与 Collinear3，装配 lunar (v,u)
    或 lunar (w,u)（HOL 的 sub 2 / sub 3）。

## 计数

- LA3 sorry：**11 → 8**（闭合 3 枚；剩余 8 枚 :758/:1293/:1302/:1310/:1586/:1623/:1760/:1771
  全部在本车道目标范围之外，未触碰）。
- 行数：1885 → 2249（净 +364）。**删除 10 行** = 3 行被替换的 `:= sorry` 桩行 + 7 行陈述
  前缀行（全部在新增行中逐字重现，见冻结自检）。**新增 374 行** = private kit 10 件
  （`w3b_affGt_sub_affGe`/`w3b_affGe_empty`/`w3b_affGe_single_ray`/`w3b_affLt_single_ray`/
  `w3b_affGe_single_intro`/`w3b_affLt_single_intro`/`w3b_affGe_pair_ray`/
  `w3b_affGe_pair_intro`/`w3b_col3_swap` + private 定理 `w3b_lunar_absent`）
  + 三枚定理的完整证明。
- 新增行禁词自查：新增区域（LA3:1867 起）grep `sorry|admit|native_decide` = 0。

## 陈述冻结自检

三枚定理陈述前缀与原文逐字一致（各 `grep -c` = 1；唯一改动是陈述尾行 `:= sorry` →
`:= by` + 证明体，且陈述前缀在新增行中逐字重现）：

- `theorem AFF_GE_TO_AFF_GT2_GE1 {x u v : V3} (hu : u ≠ x) (hv : v ≠ x) :` ✓
- `    affGe {x} {u, v} = affGt {x} {u, v} ∪ affGe {x} {u} ∪ affGe {x} {v} := by` ✓
- `theorem AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL {u v : V3} (hv : v ≠ 0) (hu : u ≠ 0)` ✓
- `    u ≠ v ∧ Collinear3 0 u v := by` ✓
- `theorem CIZMRRH {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}` ✓
- `      (∃ v w, lunar_p3 (v, w) V E) ∧ ¬(generic_p3 V E ∨ circular_p3 V E) := by` ✓

## import 变动申报

**无。** 全部依赖（`Kepler.Geom.Aff` 的 `Affsign.of_triple`/`sum_insert_single_*`、
`Kepler.Geom.Azim` 的 `collinear3_iff_smul`、Mathlib）已经由既有
`import Kepler.Text.Fan`（其 import `Kepler.Geom.Aff`/`Kepler.Geom.AzimLemmas`）传递可见，
import 闭包零变动，LA31 / TameLp 下游闭包不受影响。

## SF 提案

**无。** 三枚陈述与 HOL 逐字同义（`aff_ge`/`aff_gt`/`aff_lt` ↔ `affGe`/`affGt`/`affLt`、
`collinear {vec 0, u, v}` ↔ `Collinear3 0 u v`、前提 `~(u=x)/\~(v=x)` ↔ `hu/hv`、
HOL 结论 `~(u=v)` ↔ Lean `u ≠ v`），无需修复。

## 构建警告说明（非阻塞）

5 处 `simp only` 的 `if_pos rfl` 参数被判 unused（simp 归一顺序问题，保留无害）+ 1 处
`push_neg` deprecation 提示。全部 linter 级，无 error。

## 给 W6c 装配的接口说明（三分支在 TameLp 侧怎么 rcases、各支还缺什么）

CIZMRRH 结论是三路 Or，W6c（WSEWPCH 收官）消费点（TameLp 两处、LA31 一处）按：

```lean
rcases CIZMRRH hlf with ⟨hgen, hneg⟩ | ⟨hcirc, hneg⟩ | ⟨hexlun, hneg⟩
```

- **generic 臂**：`hgen : generic_p3 V E`（∀ v w u, {v,w} ∈ E → u ∈ V →
  affGe {0} {v,w} ∩ affLt {0} {u} = ∅；application 直接可用，无需显式 unfold）；
  `hneg : ¬(circular_p3 V E ∨ ∃ v w, lunar_p3 (v, w) V E)`，先 `intro` 再
  `rcases … with hc | ⟨v, w, hlun⟩`（def 包裹层经 intro 剥掉即可，LA3 内 CIZMRRH
  证明即此写法，可整段抄）。
  该支后续缺 **W5a SOL kit**（NKEZBFC、SOL_LOFA_EQ_SUM_INANGLE_p9、
  CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS_p9、IN_V_IMP_AZIM_LESS_PI）。
- **circular 臂**：`hcirc : circular_p3 V E`（∃ v w u, {v,w} ∈ E ∧ u ∈ V ∧
  ¬(affGt {0} {v,w} ∩ affLt {0} {u} = ∅)）。该支缺 **W2/W3a 的 dih2k↔dih2k_p3 桥装配**
  （AzimBridge:682/:710 双真已备）。
- **lunar 臂**：`hexlun : ∃ v w, lunar_p3 (v, w) V E`；`lunar_p3 (v,w) V E =
  ¬circular_p3 V E ∧ {v,w} ⊆ V ∧ v ≠ w ∧ Collinear3 0 v w`（四分量，注意第一分量是
  ¬circular 本身；`obtain ⟨v, w, hl⟩` 后用 `hl.1`/`hl.2.1`/`hl.2.2.1`/`hl.2.2.2`，
  def 层如遇 rcases 不展开就用 ascription-have 显式展开，本车道 T3 证明有样板）。
  该支缺 **W4**（RHO_NODE1_MONO_WITH_AZIM → HALP_CIRCLE_IS_INTERSECTION → HKIRPEP）。
- 三支互斥信息已全部装进各支的 `hneg`，下游无需重证任何 exclusivity。

### private kit 复用建议（merge 时）

`w3b_affGt_sub_affGe`（= PlanarityNotCut 私件 affGt_subset_affGe' 公开化候选）、
`w3b_affGe_empty`（= PlanarityNotCut 私件 affGe_empty' 公开化候选）、带号射线
提取/构造六件（`w3b_affGe_single_ray`/`w3b_affLt_single_ray`/`w3b_affGe_single_intro`/
`w3b_affLt_single_intro`/`w3b_affGe_pair_ray`/`w3b_affGe_pair_intro`——其中带号 affLt
射线提取/构造为全树首件，Geom/Aff.lean 的 `affGe_ray` 不带符号）建议 merge 波上提到
`Kepler.Geom.Aff` 并消解 PlanarityNotCut 两个私件孪生；`w3b_lunar_absent` 保持
LA3 private 即可。
