# DELIVERY — lane scsgeneric-w5b1（W5b 六债之 #1：`JKQEWGV3_p23` 真证）

基线 HEAD **f1e2844b**；主仓 tracked 零改动、零 untracked（`git status --porcelain` 空，
收尾实测）；cwd 固定 `/tmp/sgw5b1/`；无 lake 子命令；编译仅 standalone
（`LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt) nice -n 19 script -q <log> lean <file>`；
leanpath.txt 只读；探针单进程串行）。

## 0. 一句话结论

**目标真证闭合**：`JKQEWGV3_p23`（LA23:4395 附近，HOL JKQEWGV.hl:3173，体至 :3307）
陈述逐字冻结不动，`sorry` 换完整证明体；**`#print axioms Kepler.Text.JKQEWGV3_p23`
= `[propext, Classical.choice, Quot.sound]` 标准三**；LA23 整文件 standalone
**RC=0、0 error**，own-sorry **28 → 27**；落 **20 件 private `w5sg3_*` 真证**
（axioms 全标准三或 [propext]，零 sorryAx）；kit = LA23 单文件 **+458/−2**
（−2 = 目标旧体 `sorry` 1 行 + FILE MAP prose 同行数更正 1 行）；
`git apply --check` **PASS @f1e2844b**（主仓实测）、scratch 应用往返
**BYTE-IDENTICAL**；警告谱面类级对照：**除 `declaration uses sorry` 28→27 外
逐类零变化**，插入块内（行 ≥4392）**零警告**。

**关键工程点（诚实口径）**：HOL 原文的证明消费 `JKQEWGV1`（ Lean 对应
`JKQEWGV1_p23` **仍 sorry**）——本波没有沿原文硬译，而是**以 `w5sg3_solLocal_lt`
直接从 `taustar < 0` 导出 `solLocal < 9/10 + 4·sol0 < π`**（tauFun 展开 +
`rhoFun ≥ 1` 逐 dart 放缩 + k∈{4,5,6} 三分支数值核），从而**零消费任何 sorried
件**；`JKQEWGV1_p23` 的 `sorryAx` 实测仍在（未被本波触碰），`JKQEWGV3_p23`
干净。这是本证明与 HOL 原文唯一的结构性偏离（其余步骤一一对应或以更短路线规避，
见 §3）。

## 1. kit（`kit-sgw5b1.diff`，只触 `lean/Kepler/Text/LocalAuto23.lean`，+458/−2）

- 头形 `diff --git a/lean/Kepler/Text/LocalAuto23.lean
  b/lean/Kepler/Text/LocalAuto23.lean` 仓相对双头；`git apply --check`
  **PASS @f1e2844b**（主仓实测）；scratch git 仓应用往返 `cmp` =
  **BYTE-IDENTICAL**。
- 删除行仅 2 行 = 目标旧体 `  sorry` + FILE MAP prose
  `` `JKQEWGV2_p23` (proved), `JKQEWGV3_p23` (sorry), `` → 后者同行数就地改
  `(proved)`（w3b 同款口径）。
- w5sg3 块 20 件 `private theorem` 插在目标 docstring 之前
  （`JKQEWGV2_p23` 汇流体之后、`JKQEWGV3_p23` docstring 之前）；
  目标签名 7 行逐字未动（机检：基线/Work 各恰含 1 份逐字签名串），docstring 3 行亦未动。
- **零 import 变更**（所需件全在闭包内：`HKIRPEP`（LA5）与
  `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_p9` 等（LA9）经 `import Kepler.Text.CircularSolKit`
  链可达——实测 LA23 的 Kepler 闭包 66 模块含 LocalAuto2/5/9/AzimBridge/Planarity）。
- 无 `Kit-draft-w5b1.lean`（kit 只含整文件 RC=0 内容，全部修完）。

## 2. 新件清单（20 件，全部 private `w5sg3_*`、零 sorry / admit / native_decide）

| # | 件 | 陈述一句话 | 角色 |
|---|---|---|---|
| 1 | `w5sg3_sin_pi_twelve` | `sin(π/12) = (√6−√2)/4` | 数值腿（π/3−π/4 展开） |
| 2 | `w5sg3_cos_pi_twelve` | `cos(π/12) = (√6+√2)/4` | 同上 |
| 3 | `w5sg3_sqrt_key` | `43√6 − 37√2 < 160/3` | 有理–平方根核（两侧平方 + `√3 > 98888/57276`） |
| 4 | `w5sg3_arcsin_third_gt` | `π/12 + 3/40 < arcsin(1/3)` | arcsin 严格下界（sin(π/12+x) ≤ sin(π/12)·1 + cos(π/12)·x ≤ 0.3313 < 1/3） |
| 5 | `w5sg3_nine_add_4sol0_lt_pi` | `9/10 + 4·sol0 < π` | **k=6 曲率富余**（w2sg 口径 `sol0 ≤ π/2−1` 差 0.042 不够，本件补齐） |
| 6 | `w5sg3_vv_shift` | `vv (m·k + r) = vv r`（periodicity） | dart 周期迁移 |
| 7 | `w5sg3_dart_mod` | `dart (i % k) = dart i` | dart 模迁移 |
| 8 | `w5sg3_vv_inj` | `i < k → j < k → i ≠ j → vv i ≠ vv j` | isScs diag≥2 + BBs 下界注入 |
| 9 | `w5sg3_dart_inj` | dart 在 `i < k` 上单射 | k-泛化 w2sg/w3sg 版 |
| 10 | `w5sg3_F_ncard` | dart 像 `Set.ncard = s.k` | `Set.ncard_eq_of_bijective`（k-泛化 w3sg_F_ncard5/6） |
| 11 | `w5sg3_setSum_F` | `setSum (dart 像) g = Σ_{i<k} g (dart i)` | k-泛化 w3sg_setSum_F5/6（image→Finset + `sum_image`） |
| 12 | `w5sg3_sum_pi` | `∑_{i<k} (f i − π) = ∑ f i − π·k` | flat-dart 和拆分 |
| 13 | `w5sg3_azimInFan_nonneg` | `0 ≤ azimInFan d E` | 放缩腿（if 分裂 + `azim_nonneg`） |
| 14 | `w5sg3_hedge` | 2-正则 ⇒ 每顶点在某边上 | CircularSolKit `kcs_hedge`（private 不可 import → 就地重制，体逐字） |
| 15 | `w5sg3_ffSubDart` | `localFan_p2 ⇒ FF ⊆ dart1OfFan` | 同上 `kcs_ffSubDart` |
| 16 | `w5sg3_ffFinite` | `localFan_p2 ⇒ FF.Finite` | 同上 `kcs_ffFinite` |
| 17 | `w5sg3_clf2` | LA1 `ConvexLocalFan` → LA2 `convexLocalFan_p2` 门 | 同上 `kcs_clf2`（`localFan_p2.of_LocalFan_noIso` + AzimBridge p3 形） |
| 18 | `w5sg3_azimInFan_p2` | `d ∈ F ⇒ azimInFan d E = azimInFan_p2 d E` | AzimBridge `azimInFan_eq_azimInFan_p3` + p3≡p2 rfl |
| 19 | `w5sg3_solLocal_eq_p9` | fan 下 `solLocal E F = solLocal_p9 E F` | per-dart 桥 + `Finset.sum_congr` |
| 20 | `w5sg3_solLocal_lt` | `taustar < 0 ⇒ solLocal < 9/10 + 4·sol0` | **曲率核**（k=4/5/6 三分支；k-泛化 w3sg_tau_ge6 的对偶方向） |

axioms 实测（`logs/axwork2.log`）：20 件全 `[propext, Classical.choice, Quot.sound]`
或 `[propext]`（`w5sg3_vv_shift`、`w5sg3_sum_pi`），**零 sorryAx**。

## 3. HOL 步骤 × 树内落点表（JKQEWGV.hl:3173–3307 全覆盖）

### 3.0 装配头（:3174–3186）

| HOL 步骤 | 树内落点 | 状态 |
|---|---|---|
| `REWRITE_TAC[LET_DEF; LET_END_DEF]` + `ABBREV_TAC V/E/FF` | Lean `Set.image_univ`（`f '' univ ↔ range f`）+ raw range 形直书（无缩写，避免 `set` 不透明性） | 真 |
| `POP_ASSUM … REWRITE_TAC[lunar]` 假设拆解 | LA1 `Lunar` def 直拆：`hl.2.1`（{v,w} ⊆ V）、`hl.2.2.1`（v ≠ w） | 真 |

### 3.1 主链（:3188–3299）

| HOL 步骤 | 树内落点 | 状态 |
|---|---|---|
| `MRESA_TAC (GEN_ALL HKIRPEP)[E;w;FF;v;V]`（:3188） | LA5:9062 `HKIRPEP`（闭包内；LA1→LA2 门 = `w5sg3_clf2`，lunar 门 = `Lunar→lunar_p2` 直接赋值——两 def 逐字同体） | 真（门真证） |
| `ASM_REWRITE_TAC[BBs_v39]` 4 合取 + `3<k ⇒ ¬(k≤3)`（:3195） | `hBB.2.2.2` rcases + omega 杀 `s.k ≤ 3` 左支（BBsV39 第 4 合取给 `ConvexLocalFan`） | 真 |
| `SET_RULE {v,w} ⊆ V → v∈V ∧ w∈V`（:3202） | `hl.2.1 (by simp)` 两腿 | 真 |
| `MRESA CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS` + `…_EQ_AZIM`（:3204–3207） | **规避**：不经 per-dart azim 表述——直接用 LA9:1406 `SOL_LOFA_EQ_SUM_INANGLE_p9`（`solLocal_p9 = 2π + Σ_V (interiorAngle1_p2 − π)`），HKIRPEP 第 1 合取使 V∖{v,w} 贡献归零，V-和只剩两 lunar 顶点 | 真替换 ✓ |
| `MRESA_TAC JKQEWGV1`（:3208，sol_local < π） | **真证替换 `w5sg3_solLocal_lt`**：`taustarV39` if_neg（`3<k`）→ `tauFun = Σ_F ρ·azimInFan − (π+sol0)(k−2)`；`w2sg_norm_ge_two`+`w2sg_rhoFun_ge_one` 逐 dart `azimInFan ≤ ρ·azimInFan`（`w5sg3_azimInFan_nonneg`）；`w5sg3_setSum_F`/`w5sg3_sum_pi`/`w5sg3_F_ncard` 展开 Σ；k∈{4,5,6} 三分支（`hcast` 字面常量）linarith → `solLocal − c·sol0 ≤ tauFun < dsv ≤ s.d < 0.9` → `solLocal < 9/10 + 4·sol0 < π`（`w5sg3_nine_add_4sol0_lt_pi`） | **真证（绕 sorried `JKQEWGV1_p23`）** |
| `REWRITE_TAC[sol_local]` + `SUM_DIFF` + `SUM_EQ_0` + `SUM_DIS2`（:3209–3263） | **真替换**：`w5sg3_solLocal_eq_p9`（两 sol_local def 的 per-dart `azimInFan=azimInFan_p2` 桥 `w5sg3_azimInFan_p2`）+ `SOL_LOFA_EQ_SUM_INANGLE_p9`；flat-dart 归零由 HKIRPEP 第 1 合取给出（无 SUM_DIFF/SUM_EQ_0 需求） | 真替换 ✓ |
| `LOCAL_FAN_FINITE_FF`（:3266）/ `LOCAL_FAN_RHO_NODE_PROS2`（:3269） | `w5sg3_ffFinite`（= CircularSolKit `kcs_ffFinite` 体逐字：`LOCAL_FAN_RHO_NODE_PROS.2` + `LOCAL_FAN_FINITE_V` image）；PROS2 本路线未消费 | 真证 / 规避 ✓ |
| `SUM_EQ_0` flat-dart 逐个归零（:3275–3300，含 `LOCAL_FAN_IMP_IN_V`） | `hVsum`：V-和的 erase/insert 拆分（`Finset.insert_erase`/`sum_insert`/`sum_eq_zero`）；`LOCAL_FAN_IMP_IN_V` 不需要（不走 per-dart） | 真证 / 规避 ✓ |

### 3.2 终局（:3300–3307）

| HOL 步骤 | 树内落点 | 状态 |
|---|---|---|
| `POP_ASSUM … REWRITE_TAC[SYM th]`（int_v = int_w 与 0<int 等 HKIRPEP 槽位） | HKIRPEP 第 4 合取 `hveq`（第 2/3/5/6 合取本路线未消费） | 真 |
| `REAL_ARITH_TAC` | `h2v : 2·int_p2 v = solLocal`（`hsoleq`+`h9`+`←hveq`）+ linarith（`hfinal`, `w5sg3_nine_add_4sol0_lt_pi`）→ `int_p2 v < π/2`；目标侧 `interiorAngle1 0 F v = interiorAngle1_p2 0 F v` by `rfl`（两 def 同体：`Classical.epsilon` 逐字） | 真 |

覆盖率：体 3173–3307 每一 `MRESA/REWRITE/SUBGOAL` 步均入表；无「缺」项——全部步
要么有净落点、要么落本波新件、要么以更短真路线规避（规避 4 处：EQ_AZIM(_IVS)、
SUM_DIFF/SUM_EQ_0/SUM_DIS2、LOCAL_FAN_IMP_IN_V、PROS2；全部因 V-和路线整体替代）。

## 4. 搬债审计（以 `docs/e2e-reachability-map.tsv` 为准）

| 项 | 结果 |
|---|---|
| `grep JKQEWGV docs/e2e-reachability-map.tsv` | **0 行**（非直源，实测） |
| e2e 直源数 | **123 不变**（本波 kit 零新 sorried 进锥、零出锥） |
| LA23 own-sorry | **28 → 27**（消失的恰是 `JKQEWGV3_p23`；warning 谱 `declaration uses sorry` 28→27，其余逐类不变） |
| 本波证明项消费的 sorried 件 | **零**。重点披露：HOL 原文此步消费 `JKQEWGV1`（Lean `JKQEWGV1_p23` 仍 sorry）——本波以 `w5sg3_solLocal_lt` 从 `taustar<0` 直连 `solLocal < π`，**未消费**；axioms 实测 `JKQEWGV1_p23` 仍 `[propext, sorryAx, …]`（原样、未触碰）而 `JKQEWGV3_p23` 标准三 |
| 其余消费件 axioms | `JKQEWGV2_p23`、`HKIRPEP`、`CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_p9`、`SOL_LOFA_EQ_SUM_INANGLE_p9`、`LOCAL_FAN_FINITE_V`、`LOCAL_FAN_RHO_NODE_PROS`、`circularAzimInFanPi_cs`、`azimInFan_eq_azimInFan_p3`、`localFan_p2.of_LocalFan_noIso`、`JKQEWGV2_CASE_4_p23`、`periodic_mod_eq_p23` 及 w2sg/w3sg 五件抽样——全标准三或 `[propext]`，零 sorryAx（`logs/axwork2.log`） |
| `LocalConcl:2296` `JKQEWGV3_discharged` | 随之标准三化（wire shim 消费 `JKQEWGV3_p23`；按工单**不改动**） |
| farm 件（CUXVZOZ / P_BBQUESTION / mnt11） | 未消费 |

## 5. 残差

**零残差**（无 `Kit-draft-w5b1.lean`）。

## 6. 预算自报

- 工具调用 **~48 / 100**；wall **~2.2h / 2.5h**。
- 编译账：LA23 整文件 ×4（base RC=0/28 sorry；work RC=0；work2 RC=0——FILE MAP
  prose 一行注释更正后复跑；check/axwork2 RC=0 + 38 条 axioms 打印）；
  探针 ×24（p1×4、p2×13、p3×2 迭代至 RC=0；probe 文件与全部日志随交付）。
- 主仓 tracked 零改动、零 untracked；无 lake 子命令；未触 `lean/.lake/` 写路径、
  `/tmp/lfainteg`、`/tmp/pm12_oleans`、`/tmp/orch_*`、`/tmp/lane_*`、其它车道目录；
  探针单进程串行、nice -n 19、script pty 日志（读时 `tr -d '\r'`）。
- API 陷阱档见 `Evidence.md` §4（接 w3b 编号 49–56）。
