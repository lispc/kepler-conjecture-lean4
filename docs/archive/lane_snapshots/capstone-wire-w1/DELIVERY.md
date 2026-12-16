# capstone-wire-w1 交付（LA14 / LA37 / LA17 文本塔 capstone + Assembly 接线）

## 一句话结论

LA14 / LA37 / LA17 三个文本塔的 126 条干净公开出口已各自收束为一个合取
capstone（`la14_capstone_w1` 39 条 / `la37_capstone_w1` 38 条 /
`la17_capstone_w1` 49 条），三者在 Assembly.textCapstone 内以三行纯插入
`have` 进入 e2e 锥；LocalConcl 与 Assembly 副本 standalone 编译均 RC=0 / 0
error，三个 capstone 的 `#print axioms` 均为标准三，根公理面与 HEAD 版逐字相同。

## 1. 三个 capstone 与出口清单

| capstone | 模块 | 公开 theorem | 保留 | sorryAx 剔除 | 宇宙多态剔除 | printer-form 条数 |
|---|---|---|---|---|---|---|
| `la14_capstone_w1` | LocalAuto14 | 54 | 39 | 13 | 2 | 0 |
| `la37_capstone_w1` | LocalAuto37 | 49 | 38 | 3 | 8 | 1（printer-form） |
| `la17_capstone_w1` | LocalAuto17 | 50 | 49 | 0 | 1 | 3（printer-form） |
| **合计** | | **153** | **126** | **16** | **11** | **4** |

干净判据：`#print axioms` 面为集合 {{propext, Classical.choice,
Quot.sound}} 的子集（无 sorryAx、无其它公理）。其中 LA37 有 6 条、
LA17 有 3 条出口的实际面是 {{propext, Quot.sound}}，LA17 有 2 条是
{{propext}}；它们的并集恰为标准三，故三个 capstone 的 `#print
axioms` 均为恰标准三。

出口清单（保留条目，按源声明顺序）：

```text
la14 39
NONPLANAR_OPEN_p14, COLL_IFF_COLL_CROSS2_p14, azim_cross_0_p14, wedge_ge_cross_p14, azim_lt_pi_cross_p14, generic_alt_p14, vuy1_p14, vuy3_p14, vuy4_p14, cross_independent_p14, ybt_inj_p14, ybt_inj_0_p14, ECAU_aff_ge_p14, collinear_cross_p14, coplanar_in_affine_hull_p14, azim_0_as_closed_p14, azim_pos_open_p14, azim_real_continuous_on_p14, azim_pos_iff_nz_p14, NHCXLRV_p14, NHCXLRV_ALT_p14, WNWSHJT_p14, LOFA_IMP_INANGLE_EQ_AZIM_p14, deformation_rho_node1_equivariant1_p14, deformation_ivs_rho_node1_equivariant1_p14, deformation_subset_p14, zlz_reduction_p14, real_interval_contains_0_ball_p14, zlz_generic_p14, zlz_wedge_skolem_p14, wedge_ge_refl_p14, PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14, cyclic_set_scale_p14, projection_scale_p14, azim_cycle_scale_p14, IDENTIFY_AZIM_CYCLE_SIMPLE_p14, coplanar_cross_scale_p14, azim_cycle_distinct_p14, azim_cycle_neg_p14

la37 38
CONS_IMP_CONTINUOUS_ATREAL_p37, AFF_GT_SUBSET_AFFINE_HULL21_p37, DISJTINCT_PROPERTY_p37, EDGE_FORM_IN_LOCAL_FAN_p37, EDGE_IN_LOCAL_FAN_DET_RHO_NODE_p37, TOW_POINTS_IN_IMP_AFF_GT_SUBSET_p37, REAL_LT_MUL12_p37, COLL_IN_AFF_GT_INTER_EMPTY_p37, HKIRPEP_ALT_p37, LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37, IN_CONV0_IMP_AFF_EQ1_p37, AFF_LT_SUBSET_AFF11_p37, AZIM_PI_LEMMA_p37, LOCAL_FAN_SET_E_p37, LOCAL_FAN_FACE_FF_p37, ORD_PAIRS_INJ_IMAGE_p37, SET2_DETER_p37, INJ_IMP_BIJ_IMAGE_p37, BIJ_AND_MAP_COMM_p37, NODE_EDGE_COMM_LEMMA_p37, HYP_ISO_LEMMAA_p37, COMM_THEN_IMAGE_IMAGE_EQ_p37, XRECQNS_UPDATE_p37, NORM_CROSS_LE_p37, CONT_ATREAL_INJ_PRESERVED_p37, INJ_BIJ_IMAGE_p37, CONT_ATREAL_REAL_CONTS_p37, CONTINUOUS_POS_PRES_p37, IVS_RHO_NODE_V_IN_FF_p37, IN_AFF_GT_IMP_AZIMEQ_p37, IN_AFF_GT_IMP_AZIMEQ2_p37, CROSS_IN_SAME_DIRECTION_p37, ITER_CROSS_SAME_DIRECTION_p37, ITER_IN_AFF_GT_2_1_p37, AZIM_PI_ITER_LOCAL_FAN_p37, LOCAL_CONVEX_NOT_COLLINEAR_p37, LOCAL_FAN_RHO_NODE_PROS2_p37, CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS_p37

la17 49
MOD_EQ_MOD_SHIFT_p17, SGIN_POW_EQ_p17, EYYPQDW_COPLANAR_p17, EYYPQDW_NORMV3_p17, EYYPQDW_NORM_V3_V1_p17, EYYPQDW_SCALAR_POS_p17, LIFT_CONTINUOUS_ATREAL_p17, LIFT_CONTINUOUS_ATREAL_I_p17, EYYPQDW_CONTINUOUS_AT_X_p17, EYYPQDW_CONTINUOUS_AT_V_p17, V3_DEFOR_V1_EQV3_DEFOR_V2_p17, LIFT_UPS_CONTINUOUS_p17, MK_PLANAR_REP_p17, EYYPQDW_p17, MK_PLANAR_V3_DEFOR_V1_p17, MK_PLANAR_V3_DEFOR_V1_FUN_p17, EYYPQDW2_p17, MK_PLANAR_V3_DEFOR_V2_FUN_p17, lemma30000_p17, EYYPQDW3_p17, SUR_MOD_FUN_p17, TRANS_DIAG_p17, scs_components_p17, scs_inj_p17, DIAG_PSORT1_p17, DIAG_PSORT2_p17, DIAG_PSORT_p17, TRANS_DIAG_SCS_p17, A_EQ_PSORT_p17, B_EQ_PSORT_p17, PROPERTY_OF_K_SCS_p17, PSORT_PERIODIC_p17, DIAG_NOT_PSORT_p17, YRTAFYH_p17, STAB_IS_SCS_p17, COMPACT_SPHERE_0_p17, SEPARATE_CLOSED_CONES_p17, AFF_GE_1_1_0_p17, AFF_GE_1_2_0_p17, CONIC_AFF_GE_0_p17, GMLWKPK_p17, GMLWKPK_ALT_p17, GMLWKPK_SIMPLE_p17, lemma_1_p17, lemma_2_p17, MINIMIZE_OVER_2_p17, MINIMIZE_OVER_STRONGER_p17, FAN7_SMALL_DEFORMATION_p17, XRECQNS_p17
```

## 2. 逐条剔除清单（27 条，原因逐条）

LA14（15 条剔除）：
  - YBTASCZ1_p14 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - YBTASCZ2_p14 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - YBTASCZ3_p14 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - KCZXLLE_p14 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - KCZXLLE_SYM_p14 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - zlz_azim_p14 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - zlz_wedge_refl_p14 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - zlz_wedge_open_p14 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - XIV_DEFORMATION_p14 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - XIV_ECAU_p14 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - XIV_ECAU_BACK_p14 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - zlz_wedge_boundary_p14 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - ZLZTHIC_p14 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - REAL_CONTINUOUS_AT_DOT2_p14 — universe-polymorphic statement; would give the capstone a universe parameter
  - SKOLEM_EPSILON_p14 — universe-polymorphic statement; would give the capstone a universe parameter

LA37（11 条剔除）：
  - SUB_LUNAR_DEFORM_LEMMA_p37 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - MHAEYJN_CONVEX_LOCAL_FAN_p37 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - MHAEYJN_p37 — axiom face carries sorryAx (propext, sorryAx, Classical.choice, Quot.sound); sorried statement excluded
  - POWER_COMM_p37 — universe-polymorphic statement; would give the capstone a universe parameter
  - ITER_COMM_p37 — universe-polymorphic statement; would give the capstone a universe parameter
  - IMAGE_FACE_F_p37 — universe-polymorphic statement; would give the capstone a universe parameter
  - AUTOMAP_IMP_ALL_ITER_IN2_p37 — universe-polymorphic statement; would give the capstone a universe parameter
  - ITER_COMM_RESTRICTED_p37 — universe-polymorphic statement; would give the capstone a universe parameter
  - HAS_THE_SAME_ORD_LEM_p37 — universe-polymorphic statement; would give the capstone a universe parameter
  - IN_DART_PRESERVED_p37 — universe-polymorphic statement; would give the capstone a universe parameter
  - HYP_ISO_DIH2K_PRESERVED_p37 — universe-polymorphic statement; would give the capstone a universe parameter

LA17（1 条剔除）：
  - MINIMIZE_OVER_MEMBERS_p17 — universe-polymorphic statement; would give the capstone a universe parameter

注：本车道开工时 HEAD=5dca86f3，LA14 有 16 条 own-sorry、LA37 有 6 条；
施工期间另车道落库 b4bf214d（LA14 三件闭：ybt_inj / coplanar_cross_scale
/ zlz_reduction，16→13）与 20433651（LA37 三件闭：HKIRPEP_ALT /
LUNAR_IMP_IN_TWO_HAFLS_PLANE / LOCAL_CONVEX_NOT_COLLINEAR，6→3），本车道
已按最新源/olean 重新探针并把这 6 条纳入 capstone（见上表 13/3）。收工时
若这两个文件再有落库，剔除账本会相对更新，capstone 本身仍有效。

## 3. 生成器与 splice 位置

生成器：`scripts/gen_items.py`（由 `~/c17_backup/lane_snapshots/lv56-w1/
gen_items.py` 同款机械管线改写，625→670 行），输入：

  - `logs/theorems_<tag>.txt`：源文件顶层 `theorem` 枚举（54/49/50；
    private 不计；LA14 第 33 处 `theorem (giants ...` 是 docstring 行，已排除）；
  - `logs/probe_sigs_<tag>.out`：`#check @FQN`（完整签名 + `✝` 私有常量检测）；
  - `logs/probe_ax_<tag>.out`：`#print axioms FQN`（干净过滤）；
  - `logs/drops_<tag>.txt`：sorryAx / 非标准公理的逐条剔除账本；
  - 源文件本身（声明行、相邻 docstring、HOL 锚点）。

机械剔除规则（沿用 lv56）：statement 引用模块私有常量（`✝`）→ 剔除；
def-kind → 剔除；宇宙多态（Sort/Type 自由宇宙）→ 剔除；另有本波新增的
autoImplicit 参数泄漏处理：源签名把变量（`v` / `p'`）留成自由变量时，
Lean 会把它们自动绑成顶层隐式参数，直接拼接会给 capstone 一个伪参数；
此类 conjunct 改用 `#check @name` 打印的完整签名（printer-form），
capstone 保持无参（LA37: IVS_RHO_NODE_V_IN_FF_p37；LA17:
DIAG_PSORT1_p17 / DIAG_PSORT2_p17 / DIAG_PSORT_p17，共 4 条，per-conjunct
注释中已标注）。

Splice：`Work_LocalConcl.lean` 在最后一个列 0 `end Kepler.Text` 之前纯插入
10517–11546 行（+1030 行，0 删除）：一段 `/-! ### LA14 + LA37 + LA17 ... -/`
section doc + 三个 `set_option maxHeartbeats 50000000 in` + docstring +
合取 theorem（body = 出口常量嵌套 anonymous constructor）+ 每个 capstone
后跟自己的 `#print axioms`。零新 import（三个模块在 LocalConcl 已分别由
:485 / :508 / :488 导入）。

两处环境对齐 scope（均为纯插入、只作用于紧接的 capstone 声明）：
  - LA37：`attribute [-instance] dartDecEq2 dartDecEq3 in`（复刻
    LocalAuto37:125 的模块本地实例摘除，`HYP_ISO_LEMMAA_p37` 的
    `hypIso_p37` / `hypermapOfFan` 参数需要）；
  - LA17：`open Kepler.Text.Fan in`（复刻 LocalAuto17:105 的 open，
    无此 open 时 `FAN` / `fan7` / `Graph` 在 LocalConcl 上下文解析不到）。

Assembly：`Work_Assembly.lean` 在 `theorem textCapstone` 内
`have hla34 := la34_capstone_w1`（:6997）之后纯插入三行（:6998–7000）：

```lean
  have hla14 := la14_capstone_w1
  have hla37 := la37_capstone_w1
  have hla17 := la17_capstone_w1
```

## 4. 验证读数（standalone，未跑 lake build / auto_gate / 官方仪器）

环境：lean 4.32.2 原生二进制；`LEAN_PATH=/tmp/capstone-wire-w1/out:<full
lake env LEAN_PATH>`；`out/` 是从主仓 `.lake` 克隆（APFS clone，只读主仓）
的 4222 个模块 olean 快照 + 本车道自编译的 LocalConcl/Assembly；本车道对
主仓 `.lake` 零写入。注：`lake env lean` 以包根为由拒绝 `/tmp` 输入
（`input file ... must be contained in root directory`），故直接用原生
`lean -R` + `LEAN_PATH`，语义与 standalone 编译一致。

1. LocalConcl 副本：
   `logs/build_localconcl.out` RC=0，`error` 行 0；+1030 行纯插入。
   三个 capstone 的 `#print axioms`：

```text
'Kepler.Text.la14_capstone_w1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.la37_capstone_w1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.la17_capstone_w1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

   独立探针模块 `logs/probe_capstones.lean` 重编 RC=0，输出同上
   （`logs/probe_capstones.out`，sha256
   a3ca40e9bf83e8f67ad7140d0101abf26006a2a69ddb3d32ddb1fbeaf29d4fc4）。

2. Assembly 副本：HEAD 版（`wk_base/`，与 `git show HEAD:` cmp 一致）RC=0、
   0 error（`logs/build_asm_head.out`）；插入三行后 RC=0、0 error
   （`logs/build_asm_new.out`）。两份 `#print axioms
   Kepler.Assembly.the_kepler_conjecture_from_interfaces` 逐字相同
   （`diff logs/probe_asm_head.out logs/probe_asm_new.out` 为空；
   文件 sha256 均为 `f3b8177f4bbbe78d966ff3abea703fc353c5be201707aaecc879981a9622cf7d`）。根公理面仍是原有面（含 sorryAx、
   native_decide 公理），未被三个干净 capstone 改变。

3. `git apply --check -p1`：两个 kit 在收工 HEAD `4a8f89143522d540fada204a359d0b7ac2ef43c3` 上均 OK；
   apply 到 HEAD 副本后与 `Work_*` `cmp` 一致。

## 5. kit 删除面核对

`kitrepo` 内 `git diff --numstat`：

```text
3	0	lean/Kepler/Assembly.lean
1030	0	lean/Kepler/Text/LocalConcl.lean
```

删除行 = 0（两处都是纯插入）。

## 6. 预期 cone 增量估算

本波 126 条新出口（LV 经验：442 exits → +1,145 个 fresh 节点，约
2.59 节点/exit）。按同比例：126 × 2.59 ≈ **326 个 fresh 节点**；考虑与
既有锥的重叠（LA37 G5 / LA14 W8 六件刚闭、部分出口可能经其它路径入锥）
给出区间 **250–420**。精确值由编排者 e2e 闸与仪器实测。

## 7. 预算自报

工具调用约 95 次（上限 120），墙钟约 40 分钟（上限 3h）；其中 2 轮
HEAD 漂移刷新（LA14 W8、LA37 G5）各约 6 次调用。未触发 2-strike。

## 8. 风险

1. **HEAD 漂移**：施工期间 LA14/LA37 各有三件闭（b4bf214d / 20433651），
   已刷新纳入；收工后 la14-wedge-w9、la37-b11-w1 还会继续闭件。后续落库
   不会使本 capstone 失效，但剔除账本会过时；再跑一次 `gen_items.py gen`
   即可把新干净出口并入。
2. **验证环境是 olean 快照**：`/tmp/capstone-wire-w1/out` 克隆自主仓
   `.lake`（收工时 HEAD `4a8f89143522d540fada204a359d0b7ac2ef43c3` 状态下与相关模块一致的构建产物），
   编译只读主仓。主仓 `.lake` 在施工期间被其它车道并发重建；本车道未写入。
3. **两处环境对齐 scope**：LA37 的 `attribute [-instance]` 与 LA17 的
   `open Kepler.Text.Fan` 是 lv56 生成器模板之外的纯插入行，用于复刻
   模块本地声明环境；已在 section docstring 与 gen_report 记录。若审阅
   要求严格零额外命令，可改为剔除 HYP_ISO_LEMMAA / FAN 系列（会损失出口）。
4. **printer-form 四条**：源文件自身把 `v` / `p'` 留成自由变量（Lean
   autoImplicit 隐式参数）；conjunct 取打印完整签名，capstone 无参。若
   审阅要求全部 conjunct 来自源码文本，可剔除这四条（LA37 少 1、LA17 少 3）。
5. **axiom 面口径**：按“无 sorryAx / 无其它公理”判干净；11 条出口的
   实际面是标准三的真子集。若闸要求每条出口都恰为标准三，需再剔除这 11
   条（capstone 面不变，仍为标准三）。
6. **stretch 未做**：`la6_capstone_w1` 未实施。LA6 在开工时正被另一车道
   修改（git status M，后已落库），且主线优先；未挤占收尾与验证预算。
