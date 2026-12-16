# DELIVERY — lane scsgeneric-w3b（W3：CASE_5/6 机械件 + `JKQEWGV2_p23` 汇流，引擎路线）

**一句话结论：A / B / C 三目标全部真证闭合。** `JKQEWGV2_CASE_5_p23`（k=5）、
`JKQEWGV2_CASE_6_p23`（k=6）、`JKQEWGV2_p23`（rcases 汇流）三件冻结陈述逐字未动
（逐字节核验 IDENTICAL），`sorry` 换完整证明体；LA23 整文件 standalone **RC=0、
0 error**，own-sorry **31 → 28**（消失的恰是三目标）；9 件新 private `w3sg_*`
+ 三目标 + 引擎公开件 `circularAzimInFanPi_cs` 公理面**全标准三**
`[propext, Classical.choice, Quot.sound]`（无 sorryAx）；import 漂移核**干净**
（import-only 变体 vs 基线：error/warning 谱面多重集逐条一致、零漂移；12 件抽样
既有件 `#print axioms` 前后零漂移）；主仓 tracked 零改动、零 untracked
（HEAD 5a301da4 收尾实测 `git status --porcelain` = 空），kit
`git apply --check` **PASS @5a301da4**，应用往返 = Work.lean **逐字节一致**。

## 0. 状态：**A ✓ / B ✓ / C ✓ 全闭，零残差**

工单 §1 的三目标（按 w2c §4.2 定尺"引擎闭合后 CASE_5/6 仅剩 k-泛化机械件 + 三行
case split"）在引擎 `circularAzimInFanPi_cs`（CircularSolKit，w2d 已落库）之上
一次闭合；w2c §4.2 的 wheel slot-枚举缺口（k=5/6 弦非边、fan6 断链、反向基边并集
漏 slot）**整链绕开，未重开**——引擎路线下无需 slot-枚举机械件（w2 §4 的
"u₀-补集基数 2/3"方案属 wheel 路线，本波不消费；CASE_5/6 证明体内没有任何
witness/平面化代码）。

## 1. 交付物（`$S/scsgeneric-w3b/` 根下）

| 文件 | 内容 |
|---|---|
| `kit-sgw3b.diff` | 单文件 `lean/Kepler/Text/LocalAuto23.lean` +598/−8；`diff --git a/lean/Kepler/Text/LocalAuto23.lean b/...` 仓相对双头；`git apply --check` PASS @5a301da4 实测；应用往返 = Work.lean 逐字节一致（`cmp` OK）。含：import 1 行 + w3sg 块 + 三证明体 + 3 条 docstring 更新 + 头注 FILE MAP 2 处 prose 同行数就地更正（`_4/_5/_6` (sorry)→(proved)；`JKQEWGV2_p23` (proved)） |
| `Work.lean` | 应用后整文件（4404 行）；standalone RC=0、0 error、own-sorry 28 |
| `Evidence.md` | axioms 原文（三目标 + 9 新件 + 12 抽样 + 引擎件，前后对照）、编译记录、漂移核记录、API 陷阱档（接 w2c 编号 43–48） |
| `logs/` | `kit_olean.log`（自建 CircularSolKit.olean，RC=0）、`base.log`（HEAD 基线 RC=0/31 sorry）、`imp_only.log`（**漂移核 B 面**：HEAD+import 一行，RC=0、谱面 IDENTICAL）、`wl1..wl7.log`（7 轮迭代至 RC=0）、`chk_base.log`/`chk_fin.log`（axioms 普查 RC=0）、`*_spec.txt`（谱面多重集）、`st_*.txt`（三目标陈述冻结逐字节对照） |
| `DELIVERY.md` | 本文件 |

（无 `Kit-draft-w3b.lean`——kit 只含整文件 RC=0 内容，全部修完。）

## 2. 新件清单（9 件，全部 private `w3sg_`、零 sorry / admit / native_decide、标准三）

行号 = Work.lean；均插在消费点（CASE_5 @4130 / CASE_6 @4221 / 汇流 @4382）之前，
w3sg 块区间 3427–4128（在既有 `w2sg_*` 块之后、`JKQEWGV2_CASE_4_p23` 之前）。

| 件 | 行 | 陈述要点 | 对应 k=4 孪生 |
|---|---|---|---|
| `w3sg_dsv_le` | :3437 | `isScsV39 s → 3 < s.k → BBsV39 s vv → dsvV39 s vv ≤ s.d`（**k-泛化**，工单点名的唯一真泛化件；k=4 版 `w2sg_dsv_le` 不动） | w2sg_dsv_le |
| `w3sg_F_insert5` | :3461 | dart 像 = 5 元显式插入形（`%5`，slot-4 用 `hper 0 : vv (0+5) = vv 0` 桥） | w2sg_F_insert |
| `w3sg_F_ncard5` | :3498 | dart 像 ncard = 5 | w2sg_F_ncard |
| `w3sg_setSum_F5` | :3553 | setSum dart像 g = Σ₅ g (vv i, vv ((i+1)%5)) | w2sg_setSum_F |
| `w3sg_tau_ge5` | :3623 | **`2π − 4·sol0 ≤ tauFun V E F`**（消费 `hdart : ∀ d ∈ F, azimInFan d E = π`） | w2sg_tau_ge（引擎版） |
| `w3sg_F_insert6` | :3672 | 同上，k=6（slot-5 桥 `vv (0+6)`） | 同上 |
| `w3sg_F_ncard6` | :3713 | ncard = 6 | 同上 |
| `w3sg_setSum_F6` | :3787 | Σ₆ 展开 | 同上 |
| `w3sg_tau_ge6` | :3875 | `2π − 4·sol0 ≤ tauFun …`（6π − 4(π+sol0) 精确） | 同上 |

k=5/6 统一终算常数：`2π − (k−2)(π+sol0) ≥ 2π − 4sol0` 对 k ∈ {5,6} 成立
（k=5 需 sol0 ≥ 0，即库内 `w2sg_sol0_nonneg`；k=6 精确相等），故两件结论取同一
形 `2π − 4·sol0`，CASE_5/6 体外 linarith 与 k=4 模板**逐字同构**：
`linarith [htau, w2sg_sol0_le_pi_half, hdsv, hs.1, hta']`
（2π − 4sol0 ≥ 2π − 4(π/2−1) = 4 > 0.9 ≥ s.d ≥ dsv > tauFun，矛盾）。

## 3. CASE_5/6 引擎路线 ↔ 件对照（工单 §4 消费点逐条）

| 工单 §4 步骤 | Work.lean 落点 |
|---|---|
| BBsV39 第 4 合取 → `ConvexLocalFan`（k=5/6 左支 `rw [hk] at hle; omega` 假，**零桥**） | CASE_5 :4139-4149 / CASE_6 :4230-4240（`rcases hBB.2.2.2` + w2c 陷阱-31 的 range→像 conv1/conv2 桥，照抄 k=4 模板） |
| `intro hc` 后 `circularAzimInFanPi_cs hclf hc` 给每 dart azimInFan = π | CASE_5 :4164 `have htau := w3sg_tau_ge5 vv hper hinj (circularAzimInFanPi_cs hCLF hc) hρfun`；CASE_6 :4255（`w3sg_tau_ge6`） |
| taustar 展开（`if_neg` + 两个 image-rerange，k=4 模板 `:3559-3578` 照抄） | CASE_5 :4166-4185 hta''/hc1/hc2 / CASE_6 :4257-4276 |
| `dsv ≤ s.d`（唯一真泛化件） | `w3sg_dsv_le` :3437（`3 < s.k` 形，调用点 `(by omega)`） |
| ρ ≥ 1 链（k 无关已落库） | `w2sg_rhoFun_ge_one` + `w2sg_norm_ge_two`（不改） |
| 汇流 ≤5 行 | :4382-4391：`have hle6 := hs.2.2.1` + `rcases (by omega : s.k = 4 ∨ s.k = 5 ∨ s.k = 6) with h4 | h5 | h6` → 三 `exact JKQEWGV2_CASE_*_p23 s vv hs h· hBB hta`（4 行 tactic） |

## 4. import 漂移核记录（★ 必做项，两道全过）

| 面 | 方法 | 结果 |
|---|---|---|
| 谱面（W7a 直接检验） | `imp_only.lean` = HEAD 逐字副本 + 仅 import 一行（`import Kepler.Text.CircularSolKit`，按字母序插在 `ClosedSyKit` 前），pool LEAN_PATH 整文件编译 | **RC=0、0 error、31 sorry**（基线 +1 行移位）；warning 谱面多重集（归一化行号后）与基线**逐条一致（SPECTRUM IDENTICAL，diff 空）** |
| 公理面（抽样 ≥10） | `chk/base/check.lean`（HEAD 副本）vs `chk/fin/check.lean`（Work），各 +15 条同款 `#print axioms`（插在 `end Kepler.Text` 之前） | 12 件**未触碰**抽样件（含工单点名的 `w2sg_wheel_core` / `w2sg_vv_inj` / `bodyClosed_p23` / `JKQEWGV2_CASE_4_p23` / `IS_SCS_TRI_STABLE_SYSTEM_p23`，另 `periodic_mod_eq_p23` / `taustar_eq_tauStar_scs_core_p23` / `w2sg_dsv_le` / `w2sg_tau_ge` / `w2sg_sol0_le_pi_half` / `V_E_FF_IS_SCS_CASES_5_p23` / `JKQEWGV1_p23`）公理面**逐条零漂移**（含仍持自身 sorry 的 `bodyClosed_p23`/`JKQEWGV1_p23` 的 `sorryAx` 也原样）；三目标 `sorryAx`→标准三 = 预期变化 |
| 整文件终态 | Work.lean（import + 新件 + 三体）vs 基线 | 0 error；sorry 31→28；旧警告类计数全同（`%4-show` 32、`Nat.mod_mod` 2、`Finset.mem_singleton` 2、`norm_num` 2、`never executed` 2）；新代码伴生 **+19 unused-simp-arg**（11× `Set.mem_singleton_iff` = w3sg_F_insert5/6 反向 + F_ncard5/6 九条 Set 链，8× `Set.mem_image` = CASE_5/6 的 conv/taustar 桥）——与 k=4 孪生件（`w2sg_F_insert/F_ncard`、CASE_4 的 conv/taustar 桥）在基线中的警告**同类同源逐点平行**（base 自身在 :3446/:3449/:3573/:3576 等处同款警告），零新增警告类 |

## 5. 搬债审计（以 `docs/e2e-reachability-map.tsv` 地图行为准）

| 项 | 结果 |
|---|---|
| `grep JKQEWGV2 docs/e2e-reachability-map.tsv` | **0 行**（JKQEWGV2 族非直源，实测） |
| e2e 直源数 | **125 不变** |
| 本波证明项消费的 sorried 件 | **零**（三目标 + 9 新件公理面全标准三、无 sorryAx——闭包内无任何 sorried 依赖） |
| 在册 sorried 中继行触碰 | 无（`NOT_CIRCULAR_SY_p26` 等未引用；本波 diff 只含 LA23 的 import 行 + w3sg 块 + 三体 + docstring/prose） |
| `GSXRFWM1_p33`（LA33） | 不属本波文件、未触碰；按工单口径注明：其在语义上随 `JKQEWGV2_p23` 真证而全净（其债腿即本件），行面清理留 LA33 所属波次 |
| `RRCWNSJ_p26` / `5T1` 行 | 状态不变（仍 sorry，另有 FARM 腿），本波不触碰 |

## 6. 预算自报

- 工具调用 **~42 / 120**（本条写作时口径）；wall **~1.4h / 3h**。
- 编译账：kit olean ×1（RC=0）；LA23 整文件 ×9（base、imp_only、wl1–wl7，wl1 的
  error 为拼装脚本垃圾前缀 `/-/-` 所致、wl2–wl6 为 setSum_F5/6 hd-链 3 轮迭代）；
  axioms check ×3（首跑 prints 落 namespace 外报 15 unknown constant，即改）。
- 主仓 tracked 零改动、零 untracked；无 lake 子命令；未触 `lean/.lake/` 写路径；
  未写 /tmp/lfainteg、/tmp/pm12_oleans、/tmp/orch_*、/tmp/lane_*、其它车道目录；
  探针单进程串行、nice -n 19、script pty 日志（读时 `tr -d '\r'`）。
- 编译环境按 w2d Evidence §1 口径：scratch 池 `/tmp/sgw3b/pool/`（主库 8286 个
  olean 全树符号链接 + **自建** `CircularSolKit.olean`（`lean --root=…/srcroot -o`，
  主构建中已有的同名 olean 早于落库提交，按工单弃用改自建）；
  `LEAN_PATH=/tmp/sgw3b/pool:$(cat /tmp/lfainteg/asm_check/leanpath.txt)`）。
