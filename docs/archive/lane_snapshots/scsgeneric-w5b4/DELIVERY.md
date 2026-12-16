# DELIVERY — lane scsgeneric-w5b4（W5b 债 `JKQEWGV1_p23` 真证）

基线 HEAD **d98fdf7f**（LA23 已含 w5b1 落库的 `w5sg3_*` 20 件）；主仓 tracked
零改动、零 untracked（收尾 `git status --porcelain` 实测 0 行）；cwd 固定
`/tmp/sgw5b4/`；无 lake 子命令；编译仅 standalone
（`LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt) nice -n 19 script -q <log> lean <file>`，
leanpath.txt 只读；4 次编译单进程串行）。

## 0. 一句话结论

**目标真证闭合**：`JKQEWGV1_p23`（LA23:4373，HOL JKQEWGV.hl:2940）陈述签名
4 行逐字冻结不动（机检：Work 内恰含 1 份签名串），`sorry` 换完整证明体；
**`#print axioms Kepler.Text.JKQEWGV1_p23` = `[propext, choice, Quot.sound]`
标准三**（本编译器口径 `choice` = `Classical.choice`）；LA23 整文件 standalone
**RC=0、0 error**，own-sorry **27 → 26**（base/work 双编译实测 warning
`declaration uses 'sorry'` 27→26，与 `  sorry` 体计数一致）；落 **14 件
private `w5sg4_*` 真证**（axioms 全标准三，零 sorryAx）；kit = LA23 单文件
**+270/−3**（−3 = 目标旧体 `sorry` 1 行 + FILE MAP prose 同行数就地更正 1 行
+ hunk 头内 1 行上下文重排，见 §1）；`git apply --check` **PASS @d98fdf7f**
（主仓实测）、scratch 应用往返 `cmp` = **BYTE-IDENTICAL**；警告谱面类级对照：
**除 `declaration uses 'sorry'` 27→26 外逐类零变化**（base/work 均 63 条
unused simp arg、2 条 never-executed、2 条 norm_num does nothing），插入块内
零新警告。

## 1. kit（`kit-sgw5b4.diff`，只触 `lean/Kepler/Text/LocalAuto23.lean`，3 hunks）

- 头形 `diff --git a/lean/Kepler/Text/LocalAuto23.lean
  b/lean/Kepler/Text/LocalAuto23.lean` 仓相对双头；`git apply --check`
  **PASS @d98fdf7f**（主仓实测）；scratch git 仓应用往返 `cmp`
  **BYTE-IDENTICAL**（scratch 单文件仓 `lean/Kepler/Text/LocalAuto23.lean`）。
- hunk 1（行 57）：FILE MAP prose 同行数就地更正
  `` `JKQEWGV1_p23`, `` → `` `JKQEWGV1_p23` (proved), ``（w3b/w5b1 同款口径；
  `JKQEWGV1_CASE_*_p23`/`JKQEWGV2_CASE_*_p23` 标注不动——前者仍 sorry）。
- hunk 2：`w5sg4_*` 块 14 件插在 `/-! ### The main JKQEWGV conclusions -/`
  节头（原 4367 行）**之前**、上一 sorried 件之后，带独立节注释。
- hunk 3：目标 `sorry` 体 → 新证明体 18 行；目标 docstring 4 行与签名 4 行
  逐字未动。
- **零 import 变更**、零新文件；无 `Kit-draft` 残件。

### 关键工程点（诚实口径）

工单称 `w5sg3_solLocal_lt` 与数值腿「LA23 private，同文件可用」——但二者实际
位于 LA23:4653/4489，**在目标（4373 行）之后**；Lean 按序精化，目标体无法
前向引用。因此按工单预留的助件条款，把 `w5sg3_*` 闭包中所需 14 件**逐字复制
改名 `w5sg4_*`** 插到目标之前（体零改动，仅 `sed s/w5sg3_/w5sg4_/g` 级改名 +
内部引用同步）；原 `w5sg3_*` 20 件与 `JKQEWGV3_p23` 及其前置 `example` 探针
**一字未动**（axioms 复测仍标准三）。`JKQEWGV1_p23` 与 `JKQEWGV3_p23` 从此
各自消费各自前缀的私有副本，互不引用。

## 2. 新件清单（14 件，全部 private `w5sg4_*`、零 sorry / admit / native_decide）

| # | 件 | 来源 | 角色 |
|---|---|---|---|
| 1 | `w5sg4_sin_pi_twelve` | w5sg3 逐字 | 数值腿（π/12 展开） |
| 2 | `w5sg4_cos_pi_twelve` | w5sg3 逐字 | 数值腿 |
| 3 | `w5sg4_sqrt_key` | w5sg3 逐字 | 有理–平方根核 |
| 4 | `w5sg4_arcsin_third_gt` | w5sg3 逐字（内部引用改名） | arcsin 下界 |
| 5 | `w5sg4_nine_add_4sol0_lt_pi` | w5sg3 逐字（引用改名） | **`9/10 + 4·sol0 < π`** |
| 6 | `w5sg4_vv_shift` | w5sg3 逐字 | dart 周期迁移 |
| 7 | `w5sg4_dart_mod` | w5sg3 逐字（引用改名） | dart 模迁移 |
| 8 | `w5sg4_vv_inj` | w5sg3 逐字 | k 上注入 |
| 9 | `w5sg4_dart_inj` | w5sg3 逐字（引用改名） | dart 单射 |
| 10 | `w5sg4_F_ncard` | w5sg3 逐字（引用改名） | dart 像 `ncard = s.k` |
| 11 | `w5sg4_setSum_F` | w5sg3 逐字（引用改名） | setSum → Σ_{i<k} |
| 12 | `w5sg4_sum_pi` | w5sg3 逐字 | flat-dart 和拆分 |
| 13 | `w5sg4_azimInFan_nonneg` | w5sg3 逐字 | azimInFan ≥ 0 |
| 14 | `w5sg4_solLocal_lt` | w5sg3 逐字（引用改名） | **曲率核**：taustar<0 ⇒ solLocal < 9/10+4·sol0 |

外部依赖（全部在目标之前，实测行号）：`w2sg_sol0_nonneg`(2514)、
`w2sg_norm_ge_two`(3150)、`w2sg_rhoFun_ge_one`(3157)、`w3sg_dsv_le`(3437)、
`periodic_mod_eq_p23`(234)、`range_periodic_image_p23`(255)、`sol0`
（PackingAuto2.lean:424）、`azim_nonneg`（Geom/Azim.lean:947）、`setSum`/
`tauFun`/`dsvV39`/`taustarV39`（LocalAuto1.lean）。

## 3. 胶合三步（目标证明体 18 行）

1. **目标形转换 + taustar 展开**：`rw [Set.image_univ, Set.image_univ]` 把
   目标两处 `'' Set.univ` 转 `Set.range`；`obtain ⟨hann, hper, hdist, h4⟩ := hBB`
   后 `rcases h4` 以 `omega`（配 `hk : 3 < s.k`）杀 `s.k ≤ 3` 左支得 `hclf`；
   `rw [taustarV39, if_neg hk'] at h`（`hk' : ¬(s.k ≤ 3)`）把 `hta` 展开为
   `hta' : tauFun (range vv) (range edges) (range darts) - dsvV39 s vv < 0`
   （与 `w5sg4_solLocal_lt` 槽位逐字同形）。
2. **hfinFF（k-周期路线，不走扇）**：`hper : Periodic vv s.k`（BBsV39 第 2
   合取）⇒ `Periodic (fun i => (vv i, vv (i+1))) s.k`（逐分量 + 
   `Nat.add_right_comm`，需 `show` 先 β-还原，见 Evidence §API 陷阱）；
   `range_periodic_image_p23`（LA23:255）把 range 写成 `'' Set.Iio s.k`，
   `Set.finite_Iio` + `Set.Finite.image` 收尾。
3. **终局**：`exact lt_trans (w5sg4_solLocal_lt hs ⟨hann, hper, hdist,
   Or.inr hclf⟩ hk hta' hfinFF) w5sg4_nine_add_4sol0_lt_pi`。

## 4. 搬债审计（以 `docs/e2e-reachability-map.tsv` 为准）

| 项 | 结果 |
|---|---|
| `grep JKQEWGV docs/e2e-reachability-map.tsv` | **0 行**（非直源，实测） |
| e2e 直源数（map `SORRIED` 行） | **123 不变**（map 自 f1e2844b 未动、本 kit 不触 map；本波零新 sorried 进锥、零出锥） |
| LA23 own-sorry | **27 → 26**（消失的恰是 `JKQEWGV1_p23`；warning 谱 `declaration uses 'sorry'` 27→26，其余逐类不变） |
| 本波证明项消费的 sorried 件 | **零**。`JKQEWGV1_CASE_4/5/6_p23`（2422/4120/4211 行，仍 sorry）**不再被消费**——`JKQEWGV1_p23` 改走 `w5sg4_solLocal_lt` 直连，axioms 实测 `JKQEWGV1_CASE_4_p23` 仍 `[propext, sorryAx, choice, Quot.sound]`（原样、未触碰）而目标标准三 |
| 消费件 axioms 抽样 | `w5sg4_solLocal_lt`、`w5sg4_nine_add_4sol0_lt_pi` 标准；上游 `w5sg3_solLocal_lt`、`w5sg3_nine_add_4sol0_lt_pi`（未触碰原件）复测仍标准三；`w2sg_*`/`w3sg_*` 五件为 w2/w3/w5b1 已落库标准件 |
| `LocalConcl:2280` `JKQEWGV1_discharged` | 随之标准三化（wire shim 消费 `JKQEWGV1_p23`；按工单**不改动**，其 docstring "Twin still sorried — debt flows" 指另一 twin，非本件） |
| farm 件（CUXVZOZ / P_BBQUESTION / mnt11） | 未消费 |

## 5. 残差

**零残差**（无 `Kit-draft` 残件；`Probe.lean`/`part*.txt`/`scratch/` 留在
`/tmp/sgw5b4/`，不进交付根）。

## 6. 预算自报

- 工具调用 **~28 / 40**；wall **~20 min / 1h**（base.lean 落盘 05:02:28 →
  收尾 05:05:52 前后段；前置只读勘察 ~15 min）。
- 编译账：LA23 整文件 ×4（base RC=0 / 27 sorry 警告；work v1 RC=1 ——
  `Periodic` intro 未 β-还原，`show` 修复；work v2 RC=0 / 26；
  Probe RC=0 + 6 条 axioms 打印）；`git apply --check` ×1、scratch 往返 ×1、
  e2e map 审计 ×2。全部探针单进程串行、nice -n 19、script pty 日志
  （读时 `tr -d '\r'`）。
- 主仓 tracked 零改动、零 untracked；未触 `lean/.lake/` 写路径、
  `/tmp/lfainteg`、`/tmp/pm12_oleans`、`/tmp/orch_*`、`/tmp/lane_*`、
  其它车道目录。
- API 陷阱见 `Evidence.md` §API（w5b4 编号 1）。
