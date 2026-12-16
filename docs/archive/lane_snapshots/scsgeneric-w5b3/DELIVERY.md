# DELIVERY — lane scsgeneric-w5b3（W5b/2：六债之 #3 与 #4 — `LOCAL_CONVEX_NOT_COLLINEAR` 就地重制 + `AXJRPNC` 前移重制）

基线 HEAD **d98fdf7f**；主仓 tracked 零改动、零 untracked（收尾实测）；cwd 固定
`/tmp/sgw5b3/`；无 lake 子命令；编译仅 standalone
（`LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt) nice -n 19 script -q <log> lean <file>`；
leanpath.txt 只读；探针单进程串行；LA26 整文件实测 ~5 s wall）。

## 0. 一句话结论

**(A) 真证闭合**：`w5sg3b_localConvexNotCollinear_p26`（LA37:991
`LOCAL_CONVEX_NOT_COLLINEAR_p37` 逐字同形，lunar_deform.hl:3616）——完整证明、
**零条件前提、零 sorried 消费**，`#print axioms` = 标准三。
**(B) 条件形闭合（工单 §1 认可的备料路径）**：`w5sg3b_axjrpnc_p26`（= `AXJRPNC_p26`
:796 concl 逐字同形 + 两条显式前提）——**结构性核心全部真证**（MMs→fan、
`HKIRPEP` lunar 清单、`CARD V = k`（就地重制 CARD_V_EQ_SCS_K1）、rho-后继轨道
记账、最小周期、`i' ∈ {2,3,4}` case bash），仅把 HOL 中只能经 sorried 件
（`PPBTYDQ_concl` / `OIQKKEP_concl`，LocalAuto1，实测 sorryAx；k=3 腿的
`IS_SCS_NOT_COLLINEAR_BBs_CASE_3_p23`，LA23，实测 sorry）闭合的两条消去腿
挂参（`helim` + `h4`），`#print axioms` = 标准三。
落 **3 件 private `w5sg3b_*`**（均标准三/`[propext]`，零 sorry/admit/native_decide）；
kit = LA26 单文件 **+257/−1**（−1 = FILE MAP prose 同行数补注）；
`git apply --check` **PASS @d98fdf7f**、scratch 应用往返 **BYTE-IDENTICAL**；
整文件 **RC=0、0 error**、**own-sorry 8 不变**；warning 谱面与基线逐类一致
（1 unnecessarySimpa + 2 push_neg 弃用 + 8 sorry），零漂移。

**依赖方向结论（工单问）**：`grep RRCWNSJ AXJRPNC.hl` = **0 行命中**——
HOL 的 AXJRPNC 证明（AXJRPNC.hl:386–1055）**不消费 RRCWNSJ**（LA26 文内
AXJRPNC_p26 docstring 的 "needs RRCWNSJ" 说法与 HOL 原文不符）；无循环，
(B) 可先于 RRCWNSJ 独立成立，W5d 装配序不受约束。

## 1. kit（`kit-sgw5b3.diff`，只触 `lean/Kepler/Text/LocalAuto26.lean`，+257/−1）

- 头形 `diff --git`→`--- a/lean/Kepler/Text/LocalAuto26.lean` /
  `+++ b/lean/Kepler/Text/LocalAuto26.lean` 仓相对双头（git apply 格式核对通过）；
  `git apply --check` **PASS @d98fdf7f**（主仓实测）；scratch git 仓应用往返
  `cmp` = **BYTE-IDENTICAL**。
- 唯一删除行 = FILE MAP prose
  `` `RRCWNSJ_p26` (with the `w5sg_*` prep block inserted before it). `` →
  同行数就地补注（`... `w5sg_*` / `w5sg3b_*` prep blocks ...`）。
- w5sg3b 块 3 件 `private theorem` 插在目标 docstring 之前（w5a `w5sg_*` 块的
  `w5sg_lunar_p3_p26` 之后、`RRCWNSJ_p26` docstring 之前；Work.lean:571–827）；
  `RRCWNSJ_p26`（Work.lean:829）与 `AXJRPNC_p26`（Work.lean:1052）签名逐字未动
  （机检：base/Work 各恰 1 份签名串）。
- **零 import 变更**（kit 中无 `^+import`/`^-import` 实语句；所需件全在闭包内：
  LA5 `HKIRPEP`/`LOCAL_FAN_CHARACTER_OF_RHO_NODE2`/`LOFA_IMP_NOT_COLL_IVS`/
  `CVLF_LF_F`/`LUNAR_COMM`/`LOCAL_FAN_ORBIT_MAP_V`、`PlanarityAngle.aff_gt_imp_not_collinear`、
  LA23 `range_periodic_image_p23` 经 `import Kepler.Text.CircularSolKit` /
  `import Kepler.Text.LocalAuto23` 可达）。
- 无 `Kit-draft-w5b3.lean`（kit 只含整文件 RC=0 内容，两件全部修完）。

## 2. 新件清单（3 件，全部 private `w5sg3b_*`、零 sorry/admit/native_decide）

| # | 件（Work.lean 行） | 陈述一句话 | 角色 |
|---|---|---|---|
| 1 | `w5sg3b_iter_mod`（:583） | 点周期 `k` ⇒ `f^[m] x = f^[m % k] x` | (A)/(B) 共用的 iterate 折叠机械件 `[propext]` |
| 2 | `w5sg3b_localConvexNotCollinear_p26`（:618） | `ConvexLocalFan V E FF → Lunar v w V E → ∀ u ∈ V, u ≠ v → u ≠ w → ¬Collinear ℝ {0, v, u}` | **债 #3 全形闭合**（标准三） |
| 3 | `w5sg3b_axjrpnc_p26`（:688） | = `AXJRPNC_p26` concl 逐字 + `helim`（∀ p, ¬ Lunar (v p) (v (p+2))） + `h4 : 4 ≤ s.k` ⇒ `s.k = 6 ∧ v j = v (i + 3)` | **债 #4 条件形**（结构核真证；两条消去腿挂参；标准三） |

axioms 实测（`logs/axwork1.log` 原文）：件 2/3 `[propext, choice, Quot.sound]`、
件 1 `[propext]`——**零 sorryAx**；抽样被引件 `HKIRPEP` /
`LOCAL_FAN_CHARACTER_OF_RHO_NODE2` / `LOFA_IMP_NOT_COLL_IVS` /
`aff_gt_imp_not_collinear` / `BB_RHO_NODE_IVS_p26` / `w5sg_clf2_p26` /
`BB_VV_FUN_EQ_p26` 全标准三。

## 3. HOL 步骤 × 树内落点表

### 3.1 (A) `LOCAL_CONVEX_NOT_COLLINEAR`（lunar_deform.hl:3616–3630）

| HOL 步骤 | 树内落点 | 状态 |
|---|---|---|
| `NHANH LUNAR_IMP_IN_TWO_HAFLS_PLANE`（两半锥成员） | **规避**：LA37:276 该件本身是 `sorry`——改用 LA5 `HKIRPEP` 第 5/6 合取的弧**等式**（`(rho^[·] v '' {0<l<i} = affGt {0,v} {ρ v} ∩ V` / `... {ivs v} ∩ V`），逐点归位后直接给出两半锥成员 | 真替换 ✓ |
| `REWRITE_TAC[lunar; INSERT_SUBSET]` | `hl.2.1 (by simp)`（`v ∈ V`）；`Lunar`→`lunar_p2` 直接赋值（两 def 逐字同体，Circular≡circular_p2 defeq） | 真 ✓ |
| `NHANH CVX_LO_IMP_LO` | `w5sg_clf2_p26`（LA1→LA2 门，w5a 已落）+ `CVLF_LF_F`（LA5:6740） | ✓ 文内净件 |
| `ASSUME_TAC2 LOCAL_FAN_CHARACTER_OF_RHO_NODE2` | LA5:7352（`¬Collinear ℝ {0, v, ρ v}`） | ✓ 净（probe_sig 实测标准三） |
| `ASSUME_TAC2 LOFA_IMP_NOT_COLL_IVS` | LA5:8828（`¬Collinear ℝ {0, v, ivs v}`） | ✓ 净 |
| `GEN_TAC; DOWN THEN DOWN`（逐 u 归位到两弧之一） | `LOCAL_FAN_ORBIT_MAP_V`（LA5:1038，orbit = V）+ `w5sg3b_iter_mod` 周期折叠 + `t / t / 其余` 三分（r=0 → u=v 矛盾；r=t → u=w 矛盾；0<r<t 前弧；i<r<i+j 后弧 `u = rho^[r-i] w`） | 真证 ✓ |
| `MESON_TAC[Planarity.aff_gt_imp_not_collinear]` | `aff_gt_imp_not_collinear`（PlanarityAngle.lean:1069，`¬Collinear3 x v u → w ∈ affGt {x,v} {u} → ¬Collinear3 x v w`；`Collinear3` 记号展开即目标形） | ✓ 净 |

覆盖率：HOL 体 3617–3630 每步入表；规避 1 处（LUNAR_IMP_IN_TWO_HAFLS_PLANE 被
HKIRPEP 弧等式替代——该 LA37 件是 sorry，不可用也不需要）。

### 3.2 (B) `AXJRPNC`（AXJRPNC.hl:380 concl / :386–1055 体）——结构核

| HOL 步骤 | 树内落点 | 状态 |
|---|---|---|
| `MRESA MMS_IMP_BBS`（:394） | `w5sg_mms_bbs_p26`（w5a 已落） | ✓ 文内净 |
| `MRESAL BBS_IMP_CONVEX_LOCAL_FAN`（:399） | **规避**：直接用 `BBsV39` 第 4 合取析取 `hBB.2.2.2.resolve_left (by omega)`（`h4 : 4 ≤ s.k` 杀左支）——零中间件 | 真替换 ✓ |
| `MRESA CARD_V_EQ_SCS_K1`（:400，LA31:1266 闭包外） | **就地重制**：`range_periodic_image_p23`（LA23:255）+ `Set.InjOn.ncard_image` + `Set.ncard_Iio_nat` + `BB_VV_FUN_EQ_p26` 注入（LA35:15666 同款模式） | 真证 ✓ |
| `MRESA NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT2`（:401） | **规避**：本路线不需要（lunar 伙伴定位由 HKIRPEP 弧等式 + 轨道记账承担） | 规避 ✓ |
| `DICH_TAC(20-16)` + `MP_TAC(i'+1<6∧¬(i'=0)∧¬(i'=1) ⇒ i'∈{2,4,3})`（:402–404） | HKIRPEP 第 5/6 合取给 `t, t2 ≥ 2`、`t, t2 < V.ncard = s.k`；`BB_VV_FUN_EQ_p26` 反向 + `Nat.modEq_iff_dvd'` 给 `s.k ∣ t + t2`；`Nat.le_of_dvd` + q 三分（q=0 / q=1 生存 / q≥2 矛盾）→ `t + t2 = s.k`，omega 收出 `t ∈ {2,3,4}` | 真证 ✓ |
| `MRESA VV_SUC_EQ_RHO_NODE_PRIME`（:403，LA35:11167 闭包外） | `BB_RHO_NODE_IVS_p26`（LA26 文内净件，rhoNode1 ≡ rhoNode1_p2 rfl）+ `hstep`（`rho^[n] (v p) = v (p+n)` 归纳） | 真替换 ✓ |
| 分支 `i' = 3`（k=6） | 目标直接成立：`⟨hkv, hvj_t⟩` | **真证 ✓（结论腿）** |
| 分支 `i' = 2 / i' = 4`（k=6）、k=4 全支、k=5 双支 | `helim` 挂参（距离-2 lunar 不可能；i'=4/k=5-t=3 经 `LUNAR_COMM` 换向 + `Periodic v s.k` 折叠到 `v (p+2)` 形） | **挂参（见残差）** |
| k=6 头步 `SCS_K_LE_6`（:392） | `hs.2.2.1`（isScsV39 第 3 合取；LA35 的 `SCS_K_LE_6_p35` 同式但闭包外，不需要） | 真证 ✓ |
| k<6 头步 `is_scs_k_le_3`（:532） | `hs.2.1`（文内 `is_scs_k_le_3_p26` 同体，但该件在插入点之后——用投影） | 真证 ✓ |
| k=3 全支（:532–557） | `h4 : 4 ≤ s.k` 挂参（HOL 此支消费 `IS_SCS_NOT_COLLINEAR_BBs_CASE_3` + mod bash；Lean 孪生 LA23:4351 本身 sorryAx） | **挂参（见残差）** |
| `WL_IN_BALL_ANNULUS` / `OIQKKEP` / `PPBTYDQ` / `arclength222h0` / `CONV0_SUB_CONV`（k=4/5/6 消去支内部） | 不进入本路线——这些是 `helim` 的 W5d 证明义务内部材料（`OIQKKEP_concl`/`PPBTYDQ_concl` LocalAuto1 实测 sorryAx） | 挂参内部 |

覆盖率：concl 逐字 + 体 386–1055 的**结构骨架每步入表**；k=6/4/5 的距离-2 消去
腿与 k=3 消去腿共 2 条挂参（`helim`/`h4`），其余全部真证或规避。

## 4. 残差（W5d 装配指引）

**闭 (B) 全形的剩余义务 = 两条，均为 W5d 装配步**（不新增 sorried 进锥）：

1. `helim : ∀ p : ℕ, ¬ Lunar (v p) (v (p + 2)) (Set.range v)
   (Set.range fun l : ℕ => ({v l, v (l + 1)} : Set V3))` ——距离-2 lunar 消去。
   HOL 路线 = WL_IN_BALL_ANNULUS + DIST_EDGE_IN_BB_LE_2 + `OIQKKEP`（arcV ≤
   arclength 2 2 2h0，`arclength222h0_p26` 已净可复用）+ `PPBTYDQ`（0 ∉
   convexHull）+ `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`（LA5 净）+ `CONV0_SUB_CONV`
   的矛盾链。其中 `OIQKKEP_concl` / `PPBTYDQ_concl`（LocalAuto1）实测 sorryAx
   ——需真证（W5c 同级几何件）或另立波。
2. `h4 : 4 ≤ s.k` ——k=3 消去。HOL 路线 = `IS_SCS_NOT_COLLINEAR_BBs_CASE_3`
   （Lean 孪生 LA23:4351 sorryAx）+ i,j mod-3 case bash。

**AXJRPNC_p26（原 :796，Work.lean:1052）单行收编写法**（W5d，两条义务闭后）：

```lean
  exact w5sg3b_axjrpnc_p26 s v i j hs hbasic hb hv hlunar helim h4
```

（`helim`/`h4` 为 W5d 证出的两义务；签名与挂参顺序同 :688 逐字。）

**RRCWNSJ 装配中两件的消费位**（w5a §4 落点表更新）：

- §4.1 `MRESA AXJRPNC[s;v;x;x']`（:273，k=6 开关）→ `w5sg3b_axjrpnc_p26`：
  RRCWNSJ 的 `hlunar` 腿由装配现场构造（lunar bank 前序输出），`helim`/`h4` 同上。
- §4.2 `¬collinear {0, v(x+2), v(x+k-1)}`（:436–454，原债 #3 行）→
  `w5sg3b_localConvexNotCollinear_p26`：装配侧以 `w5sg_clf2_p26` 后的
  `ConvexLocalFan (range vv) E FF`（`w5sg_bbs_convexlocalfan_p26` 输出）+
  `CIZMRRH` 路产出的 `Lunar (v (x+2)) (v (x+k-1))`（LA1 形，经
  `w5sg_lunar_p3_p26` 反向桥可换）直接实例化，u := `v (x+k-1)` 之外的
  `v (SUC x)` 即得所需 `¬Collinear`。**该债在装配表上自此按净件计**。
- 债 #3/#4 在六债表上自此标记：#3 = 闭（真证）；#4 = 条件形闭（结构核真证 +
  2 条显式义务；义务内含的 `PPBTYDQ_concl`/`OIQKKEP_concl`/
  `IS_SCS_NOT_COLLINEAR_BBs_CASE_3_p23` 三件仍 sorryAx，均在锥外原样）。

## 5. 搬债审计（以 `docs/e2e-reachability-map.tsv` 地图行为准）

| 项 | 结果 |
|---|---|
| `grep "LOCAL_CONVEX_NOT_COLLINEAR\|AXJRPNC" docs/e2e-reachability-map.tsv` | **0 行**（两件均非直源，实测） |
| e2e 直源数 | **123 不变**（本波 kit 零新 sorried 进锥、零出锥） |
| LA26 own-sorry | **8 不变**（`RRCWNSJ_p26` / `AXJRPNC_p26` / MXQTIED_PRIME / MXQTIED_PRIME2 / MXQTIED / PPBTYDQ / TAU_FUN_LE / NOT_CIRCULAR_SY-hclf，位置谱面与基线逐条对齐，仅行号 +256 平移） |
| 本波证明项消费的 sorried 件 | **零**。axioms 实测两新件无 sorryAx 即机检闭环；重点披露：HOL 原文 (B) 的消去腿消费 `PPBTYDQ` / `OIQKKEP`（LocalAuto1 `_concl` 形 sorryAx）与 `IS_SCS_NOT_COLLINEAR_BBs_CASE_3`（LA23 sorryAx）——本波**未消费**，以显式前提 `helim`/`h4` 承入 |
| farm 件（CUXVZOZ / P_BBQUESTION / mnt11） | 未消费 |
| 谱面 | warning 逐类零漂移（1 unnecessarySimpa + 2 push_neg 弃用 + 8 sorry） |

## 6. 预算自报

- 工具调用 **~37 / 120**；wall **~2.6h / 3h**（无中期简报需求，一次交付）。
- 编译账：签名探针 ×1（probe_sig，RC=0，API/axioms 全确认）；整文件 base ×1
  （RC=0，8 sorry 谱面留档）；work ×6（work1：11 err 定位 4 类根因；
  work2：8 err（rw 方向 / is_scs 名 / BB_RHO 参数数）；work3：3 err；
  work4：**RC=0**；work5/6：prose 行两版复跑均 RC=0 谱面一致）；
  axioms 探针 ×1（axwork1，12 条打印）。
- 纪律：主仓 tracked 零改动、零 untracked；无 lake 子命令；未触
  `lean/.lake/` 写路径、`/tmp/lfainteg`、`/tmp/pm12_oleans`、`/tmp/orch_*`、
  `/tmp/lane_*`、其它车道目录；探针单进程串行、nice -n 19、script pty 日志
  （读时 `tr -d '\r'`）；leanpath.txt 只读；kit 只含整文件 RC=0 内容。
- API 陷阱档见 `Evidence.md` §4（接 w5b1 编号 57–64）。
