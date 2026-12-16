# DELIVERY — lane `la32-arrows-w1`（LocalAuto32 三支 e2e 债源箭头：MIQMCSN_p32 / NWDGKXH_p32 / YOBIMPP_p32）

HEAD 基线：主仓 `fccf30c3`，lean/ 同。工作副本 `/tmp/la32w1/Work.lean`（主仓 tracked 零改动）。

## 0. 结论速览

| 件 | 状态 | `#print axioms` |
|---|---|---|
| `MIQMCSN_p32`（LA32:~1441） | **未闭**（体仍 sorry；NEEDS 链见 §3 缺口清单） | 不适用（仍 sorried） |
| `NWDGKXH_p32`（LA32:~933） | **未闭**（同上） | 不适用 |
| `YOBIMPP_p32`（LA32:~1144） | **未闭**（同上） | 不适用 |
| `BB_4M7_IMP_BB_STAN_4M7_p32` | **全真闭合**（本 kit 换真证） | 标准三（见 §2） |
| `BB_4M8_IMP_BB_STAN_4M8_p32` | **全真闭合**（本 kit） | 标准三 |
| `SET_EQ_DIAG_STAB_4M7_p32` | **全真闭合**（本 kit） | `[propext, choice, Quot.sound]` ✓ 实测 |
| `SET_EQ_DIAG_STAB_4M8_p32` | **全真闭合**（本 kit） | `[propext, choice, Quot.sound]` ✓ 实测 |
| `PROP_OPP_4M8_13_p32` | **全真闭合**（本 kit） | `[propext, choice, Quot.sound]` ✓ 实测 |

- 新增私有基底 3 件（零 sorry）：`la32psort_cases`、`la32diag4_plus2`、`la32stabBB4`。
- 新增 import 3 条：`Kepler.Text.LocalAuto17`（YRTAFYH_p17，标准三已审计）、`Kepler.Text.LocalAuto23`（periodic_mod_eq_p23）、`Kepler.Text.LocalAuto29`（`SCS_4M6/4M7/4M8_IS_SCS_p29`，**标准三已审计**——LA22 同名注册表 `is_scs_*_p22` 经探针核全部为**纯 sorry 体**，不可作清源）；三条均 BFS 核过无环（LA17 闭包 = LA1/Fan/Geom.*/Hypermap；LA23 = LA1/LA4/LA9/SphereKit；LA29 = LA1/LA20/PackingAuto18；均不含 LA32/LocalConcl）。
- **无搬债式件**：`kit-la32-w1-debtmove.diff` 不交付（理由见 §2/§4：唯一可行的"装配"路线 today 是引用 still-sorried 的 LA32 帮件，净变化 ≥ +25/件，按 (c) 不准混入主 kit，亦无裁决价值，故不产出）。

## 1. 归因（步骤 a，sorried 祖先探针）

对三件各跑一次 `e2e_reach_map.lean` 改靶探针（root = 各目标全名）。**闭合前**（HEAD 现状）三件的 proof-cone 均为平凡两件：

```
=====MIQMCSN_p32=====            =====NWDGKXH_p32=====            =====YOBIMPP_p32=====
MIQMCSN_p32  parent=self         NWDGKXH_p32  parent=self         YOBIMPP_p32  parent=self
main_nonlinear_terminal_v11      main_nonlinear_terminal_v11      main_nonlinear_terminal_v11
  parent=MIQMCSN_p32               parent=NWDGKXH_p32               parent=YOBIMPP_p32
```

即：三件的 **NEEDS 清单全部当前不在 e2e 锥内**；它们一旦以引用 sorried 帮件的方式"闭合"，全部新进列。`main_nonlinear_terminal_v11`（LA1 的 `def … := sorry`）为陈述冻结带来的**永久**锥内债（e2e 地图上另有 `parent=Assembly.textCapstone` 路径，无论本车道成败都在锥内，不计净变化）。

`#print axioms` 实证（tiny probe）：凡**陈述**提及 `def := sorry` 常数的定理，无论证明多真，axioms 都含 `sorryAx`（`def P := sorry; theorem t : P → True := fun _ => trivial` → `t depends on axioms: [sorryAx]`）。故三支箭头在 `main_nonlinear_terminal_v11` 落地前**不可能**打印标准三；本车道对三件的判据口径为「体真证 + 锥内除该 def 外零 sorry」——当前两条件都无法达成（见 §3）。

## 2. e2e 直源净变化预估

- e2e 锥内来自 LocalAuto32 的**直源 = 恰好 3 条**（`docs/e2e-reachability-map.tsv`：`MIQMCSN_p32 / NWDGKXH_p32 / YOBIMPP_p32`，消费者为 LocalConcl 的 `*_discharged` 三件）；LA32 其余 60+ 条 sorry **不在锥内**。
- 本 kit 闭合的 5 件全部**不在锥内**（同上地图 + 三件探针核）⇒ **e2e 直源净变化 = 0**（纯锥外还债/备料：LA32 体 sorry 数 65 → 60，`full_base.log` vs `full3.log` 计数）。
- 假设性搬债路线（未交付，仅供裁决参考）：若今天强行装配，例如 `MIQMCSN_p32` 体引用 `SCS_4M8_ARROW_STEP_ONE_p32 + SET_STAB_4M8_ARROW_3T4_p32 + SCS_4M8_02_ARROW_3T7_p32`，其锥将新进 ≥ 25 条直源 sorry（ARROW_STEP_ONE、SET_STAB_4M8、SET_EQ_DIAG_STAB(旧sorry)、两条 SLICE、4M8_02/13 双 IS_SCS 巨件、STAB_4M8_02/13_SCS、SCS_3T7_OPP_IS_SCS、PROP_OPP(旧sorry)、3T4-prime 三连 BB/MM/ARROW、MIN_NOT_STAND_4M8、4M8→4M6'/4M8_02/4M8_13 四对 BB/MM 等）⇒ 净变化 ≈ **+24 以上/件**，严格恶化，拒绝交付。
- 三件若在根债（§3 R1–R3）清 after 被全真闭合，每件净变化 **−1**（自身直源消失）。

## 3. 缺口清单（每件：阻塞叶 → HOL 行号 → 估算行数）

共同根债（编排者层级，不在本车道可修范围）：

- **R1（环境，最高杠杆）**：`lean/.lake/build/lib/lean/Kepler/Text/LocalAuto24.olean` **缺失**（2026-11-02 现场核实）。连带使 `LocalAuto26/27/33/LocalConcl` **不可 import**（其 olean 虽在盘上，加载时需递归打开 LA24 → 报 object file does not exist）。被遮蔽的**已证**关键件：`XWNHLMD_MM_p26`（BB→MM 桥，债=LA24 case bank，**已在 e2e 锥内**，引之净 +0）、`LKGRQUI_p27`（切片引擎，真证）、`BB_VV_FUN_EQ_p26`、`YXIONXL2_p33/YXIONXL3_p33/PRO_EQU_ID1_p33/OPP_IS_SCS_p33`。**恢复/重建 LA24 olean 后，M-行箭头程序的大部分"深"件立即变为可 import 的现成件。**
- **R2**：`VASYYAU`（4-行 str-case 主件）全树皆 sorry：LA1:3495 `VASYYAU_concl`（注册表）= LA25:1983 再出口 = LocalConcl:2790 `_discharged`（体仍 `sorry`，标注 HOLD(b)）。且 `VASYYAU_concl` **不在**现 e2e 锥内 ⇒ 任何引用 = 锥内 +1 新直源。
- **R3**：`main_nonlinear_terminal_v11 := sorry`（LA1:~987）——陈述冻结的永久前提债，不计。

**NWDGKXH_p32**（HOL MIQMCSN.hl:2110；FZIOTEF_TRANS 经 `{scs_4T3} ∪ stab-diag(4M6')`）：

| 阻塞叶 | HOL 行 | 状态 | 估算 |
|---|---|---|---|
| `EXTREMAL_SCS_4M6_p32`（对角 dist 二分） | MIQMCSN.hl:1855 | LA32 sorry | 依 R2 + `BB_4M6_IMP_scs_4T3_p32`（16 格 sweep，~60–80 行，可行）+ BB_VV_FUN_EQ（R1 恢复后可 import；或以 periodic_mod_eq_p23 替代其 vv i = vv j 侧） |
| field-1 清源：4T3/4T5/3T3/3T7 的 isScsV39 | — | **全树无清源孪件**（LA22 `is_scs_*_p22` 探针核=纯 sorry 体，LA29 仅有 3T4/4M6/4M7/4M8） | LA29 `SCS_*_IS_SCS_p29` 同型移植 ~100 行/件（`SCS_3T4_IS_SCS_p29` 抽检标准三 ✓） |
| `SCS_4M6_ARROW_SCS_4T3_STAB_4M6_p32` 的 stab 支 | MIQMCSN.hl:2048 | LA32 sorry | BB 支已由本 kit 的 `la32stabBB4`/YRTAFYH 备好；**MM 非空需 XWNHLMD 桥（R1）**；assemble ~40 行 |
| hexagons `SET_STAB_4M6_ARROW_4T5`（stabdiag(4M6') → {4T3,4T5}） | hexagons.hl（未移植） | **LA32 无此件** | 4 个 residue 切片（LKGRQUI, R1）+ isScsSliceV39 表匹配 + d/bm 侧条件，~350–450 行 |

合计：~600–800 行 + R1/R2。

**YOBIMPP_p32**（HOL MIQMCSN.hl:2453；经 `{4M6', propEqu(opp 4M6') 1} ∪ stab-diag(4M7)`）：

| 阻塞叶 | HOL 行 | 状态 | 估算 |
|---|---|---|---|
| `MIN_NOT_STAND_4M7_p32` | MIQMCSN.hl:2166 | LA32 sorry | 依 R2；kit 备料齐（MMS_IMP_BBS 经 LA28 可 import、`SCS_4M7_STAND_OR_PRO_p32` 已证） |
| `BB_4M7_IMP_4M6_12_p32` / `_01_p32` | MIQMCSN.hl:2226/2283 | LA32 sorry | 2 × 16 格 sweep（funlist 表逐点 + opp/propEqu 位移），~140 行，可行 |
| `SCS_4M7_ARROW_STAB_4M7_4M6_p32` stab 支 | MIQMCSN.hl:2361 | LA32 sorry | MM 桥（R1）+ 本 kit `SET_EQ_DIAG_STAB_4M7_p32` ✓ |
| `STAB_SCS_4M7_ARROW_3T3_3M1_3T4_p32` → 两条 `SCS_4M7_SLICE_*` | MIQMCSN.hl:1484/1182/1326 | LA32 sorry | LKGRQUI（R1）+ `SCS_4M7_SLICE_13/02` 的 isScsSlice 表匹配 + 3 个 prime→standard BB 孪件（`BB_3T3_prime/3M1_prime/3T4_prime2_IMP_*`，3 × ~50 行，可行）+ prime ARROW_MM（XWNHLMD, R1） |
| prop_equ(opp 4M6') 1 → 4M6' 塌缩 | YXIONXL.hl | 现成 | `PRO_EQU_ID1`/`YXIONXL3`/`TRANS_MMS_SUBSET`（LA12，**可 import**）+ YXIONXL2-for-4M6'（用 FanBaseKit `MM_SCS_OPP_fb` + 本文件已证 `SCS_4M6_OPP_IS_SCS_p32` 自组，~25 行） |

合计：~600–900 行 + R1/R2。

**MIQMCSN_p32**（HOL MIQMCSN.hl:3436；经 `{4M6', opp 4M6', 4M8_02, 4M8_13} ∪ stab-diag(4M8)`）：

| 阻塞叶 | HOL 行 | 状态 | 估算 |
|---|---|---|---|
| `MIN_NOT_STAND_4M8_p32` | MIQMCSN.hl:2669 | LA32 sorry | 依 R2（kit 备料齐） |
| 4 对 `BB/MM_4M8_IMP_{4M6_23, 4M6_01, 4M8_02, 4M8_13}` | MIQMCSN.hl:2491–2853 | LA32 sorry | 4 × ~70 行 sweep + XWNHLMD（R1），可行 |
| stab 支 MM | — | — | BB（本 kit ✓）+ MM 桥（R1）+ `SET_EQ_DIAG_STAB_4M8_p32`（**本 kit 已闭**） |
| `SET_STAB_4M8_ARROW_3T4_p32` | MIQMCSN.hl:1799 | LA32 sorry | 两条 4M8 SLICE（LKGRQUI, R1）+ `SCS_4M8_SLICE_13_ARROW_3T4_p32` + `SCS_3T4_prime2_ARROW_MM_3T4_p32` 链（prime BB 孪件 + XWNHLMD, R1） |
| `SCS_4M8_02_ARROW_3T7_p32` | MIQMCSN.hl:3428 | LA32 sorry | `PROP_OPP_4M8_13_p32` ✓（**本 kit 已闭**）+ 4M8_02→4M8_13 箭头（需 `SCS_4M8_02/13_IS_SCS_p32` 两件 22-conjunct 巨件 ~2×100 行，LA29:1388 同型可照抄 + YXIONXL2-opp 自组）+ `SCS_4M8_13_ARROW_3T7_p32`（LKGRQUI R1 + `STAB_4M8_13_SCS_p32`=YRTAFYH ✓ 但吃 isScs 4M8_13 巨件 + isScsSlice 表匹配 ~80 行） |
| opp 4M6' → 4M6' | — | 现成 | 同 YOBIMPP 末行 |

合计：~900–1200 行 + R1/R2。

## 4. 本 kit 构造要点（细节见 Evidence.md）

- `la32stabBB4`：`BBs` 穿 `scs_stab_diag_v39`（k=4）逐点迁移——psort 类＝两条 residue 对（`la32psort_cases`），类内 slot 上界由 `dist (v i) (v j) ≤ cstab` + `periodic_mod_eq_p23` 周期性搬运，其余 slot 原样；annulus/Periodic/ConvexLocalFan 分量不变。这是 HOL `BB_{4M6,4M7,4M8}_IMP_BB_STAN_*` 的统一点态内容（同一件现成可服务 4M6'）。
- `SET_EQ_DIAG_STAB_4M7/4M8_p32`：field-1 = `YRTAFYH_p17`（LA17，标准三已审计）吃 `is_scs_4M7/4M8_p22`（LA22 已证）+ 表值 `a i j ≤ cstab`（inline funlist 计算）；field-2 = `stabDiag_mod_p32` → `la32diag4_plus2` → 4 个 residue 分支（(2,0)/(3,1) 由 `STAB_SYM` 回折）。
- `PROP_OPP_4M8_13_p32`：`ScsV39.mk.injEq` 十槽；四个表分量 16 格 residue sweep（`funlist_mod_p20` + `Nat.add_mod` 预归一 → `interval_cases` → simp/norm_num），镜像同文件已证 `PROP_OPP_DIAG_4M8_13_p32` 的手法。

## 5. 预算与现场记录

- 工具调用：见 Evidence.md 尾部计数（≤110 限额内）。
- 整文件编译：`full_base.log`（基线 RC=0，65 条 sorry 警告）→ `logs/full8.log`（本 kit 最终态，整文件 **RC=0、error=0**，60 条 sorry 警告，65→60）；full1–full7 为修错迭代（详见 Evidence §6 雷点）。
- 中途简报：本文件 §0/§2 即中途结论（未单独 SendMessage）。
- 现场异常上报：**LA24 olean 缺失**（R1）——请编排者核对 07:38 构建记录。
