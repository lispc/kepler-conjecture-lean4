# DELIVERY — la27-eapgle-w1（2026-10-28）

车道：la27-eapgle-w1。任务：闭合 `EAPGLE_p27`（LA27:868 sorry；LA16:465 "Final kill"
消费点）——脊柱活边件，闭则直源 −1 且脊柱干净一格。

- 结论：**已闭合**。`EAPGLE_p27` sorry 体替换为真证明（HOL 正本路线），LA27 直源
  sorry **7 → 6**，全文编译 **EXIT=0**、零新 sorry、零新 axiom。
- 主仓零改动（git status 干净）；零 lake 子命令；`.lake/` 未触碰；`/tmp/lfainteg/`、
  `/tmp/pm12_oleans` 只读。探针一律 `LEAN_PATH="$(cat /tmp/leanpath_pm12.txt)"` +
  `nice -n 19` 直调 lean（快照隔离）。
- 陈述冻结复核：diff 全部删除行 = 注释/docstring/sorry token（见 §5）；theorem 与
  类型两行逐字未动，六件前提陈述（LA1 Prop-def）一字未触。

## 1. 交付物（$S/）

| 文件 | 内容 |
|---|---|
| `kit-eapgle.diff` | **正本 kit**（头 `--- a/lean/Kepler/Text/LocalAuto27.lean` / `+++ b/…`；1 文件 2 hunks，+31/−8） |
| `probe_eapgle_w1.lean` | 28 行体探针（对 pm12 快照 LA27.olean 复演证明体 + 11 枚 `#print axioms`） |
| `probe_eapgle_w1.log` | 体探针日志（EXIT=0；taint 根逐件定位） |
| `probe_full1.log` | 工作副本全文编译（EXIT=0；6 条 sorry warning 位点清单） |
| `probe_full2_axioms.log` | 全文 + 尾部 `#print axioms`（EXIT=0；面捕获后已还原干净文件） |

## 2. 六件三态表（JEJTVGB 注册表，LA1 = 附录 appendix.hl:116-195）

注中 "LocalAuto1:544" 为旧行号；现位 571-647（LA27 头注 541-547 同为漂移行号）。

| # | 件名 | 位置 | HOL 源 | 三态 |
|---|---|---|---|---|
| 1 | `JEJTVGB_std_concl` | LA1:580 | appendix.hl:116 | **在仓**（Prop-def 陈述体）；corpus-wide **零定理承载** |
| 2 | `JEJTVGB_std3_concl` | LA1:589 | appendix.hl:126 | 同上 |
| 3 | `JEJTVGB_pent_diag_concl` | LA1:597 | appendix.hl:142 | 同上 |
| 4 | `JEJTVGB_pent_pro_concl` | LA1:607 | appendix.hl:152 | 同上 |
| 5 | `JEJTVGB_quad_pro_concl` | LA1:618 | appendix.hl:166 | 同上 |
| 6 | `JEJTVGB_quad_diag_concl` | LA1:631 | appendix.hl:180 | 同上 |

- **失踪：0 件**（六件全部在仓，名字/签名未漂移）；**直接 sorry：0 件**（六件是
  `def` 不是 theorem，`#print axioms` 不适用；它们是"账面"不是"证明"）。
- 证明承载链的实况：`JEJTVGB_concl`(LA1:641) = 六件合取，`JEJTVGB_assume_v39`
  (LA1:647) := `JEJTVGB_concl`；指向六件的**唯一蕴涵箭头**
  `ZITHLQN_concl`（LA1:650-653）= **sorry**。其 LA25 孪生 `ZITHLQN_p25`
  （LA25:1002）= `ZITHLQN_concl h` 循环 re-export（LocalConcl.lean:1228 HOLD(b)
  记档佐证）；LA25 已证的 `ZITHLQN_CASE_3/4/5/6/4_3/5_sqrt8/5_pro_cs/4_pro_cs_p25`
  只是 BBs-实现件，而箭头装配所需的 `exists_vv_FF_p25`（LA25:294）/`exists_vv_p25`
  （LA25:308）双 **sorry** —— 六件的证明内容 corpus-wide **无路径**。
- 同链核对（任务 1 附带项）：`s_init_list_alt_p23`（LA23:318）/`LFLACKU_p23`
  （LA23:310）双 sorry，**不在 EAPGLE 陈述与证明路径上**（它们服务 LA16 Final
  kill 的 `∀ s, MMs s = ∅` 前提分支，与 EAPGLE 无 gate 关系），如实记档即可。

## 3. 闭法（kit 内容，2 hunks）

HOL 正本 AYQJTMD.hl:230-241 的路线：EAPGLE = `ZITHLQN` 箭头 + `AYQJTMD` 逆否。
体探针（对快照 oleans）与全文（对源）双验证：

```lean
theorem EAPGLE_p27 :
    (∀ s ∈ sInitListV39, MMsV39 s = ∅) → JEJTVGB_assume_v39 := by
  intro h
  refine ZITHLQN_concl ?_
  intro s hs vv hBB
  have hsplit : taustarV39 s vv < 0 ∨ 0 ≤ taustarV39 s vv := by
    by_contra hcon; rw [not_or] at hcon; linarith
  rcases hsplit with hneg | hpos
  · exact absurd (h s hs) (AYQJTMD_p27 s vv hs hBB hneg)
  · exact hpos
```

hunk ①：文件头记档（fill-wave 2026-10-28 一行 + Section F 文件图行更新，纯注释）；
hunk ②：EAPGLE docstring DISCHARGED 记档 + 上述体替换（原 sorry 与四行 DISCHARGES
注删除）。**并修正原注的一处误判**：原注称 AYQJTMD 的逆否"不是 EAPGLE 消费的东西"
——实情相反：HOL EAPGLE 恰经 ZITHLQN 归约后逐点用该逆否杀 `taustar < 0` 枝
（AYQJTMD.hl:234-241），本 kit 即照此落实。

tactic 选型注：本快照 Mathlib 无 `lt_or_le`/`le_of_not_lt`（探针第 1 跑实证
unknown identifier），改用 LA16 屋内形 `by_contra + not_or + linarith`。

## 4. M0 权重核算 + axiom 面

- 直源：LA27 sorry 7 → 6（余 TFITSKCv1:297 / TFITSKC:317 / JCYFMRP:481 /
  SCS_M_EQ_1:518 / JLXFDMJ:528 / FEKTYIY:902，全为既有）；`EAPGLE_p27` 直源 1 件
  关闭 → **M0 −1**（与 la1 lane "LA1 sorry 82→81 = M0 −1" 同口径）。
- 脊柱：LA16:465 `refine EAPGLE_p27 ?_` 消费点由 sorry 槽变真定理槽 = **脊柱干净
  一格**；消费仅依赖陈述（未动），LA16 侧零改动、无需重编译。
- 新定理 axiom 面（`probe_full2_axioms.log` 实测）：
  `EAPGLE_p27 = [propext, sorryAx, choice, Quot.sound]`。sorryAx 为**纯继承**，
  两根（`probe_eapgle_w1.log` 逐件定位）：
  1. `ZITHLQN_concl`（LA1:653 自身 sorry，注册表箭头）；
  2. `UXCKFPE_p24`（LA24，经 `UXCKFPE2_p27`→`SGTRNAF_p27`→`AYQJTMD_p27` 流入）。
  干净基底对照：`s_init_scs_p27`、`S_INIT_IS_UNADORNED_p27` =
  `[propext, choice, Quot.sound]`（零 taint）。债分别记在 LA1/LA24 宿主账上，
  LA27 **零新增**。

## 5. 诚实边界

- 闭合层级：`EAPGLE_p27` 编译闭合 + 陈述面完好；taint 面为继承级（2 根，§4）。
  若要零 taint 面必须先闭 `ZITHLQN_concl`（六件 8-case 装配，ZITHLQN.hl:2465-3200）
  及其前置 `exists_vv_p25`/`exists_vv_FF_p25` —— 远超本车道定尺，非本 kit 范围。
- 六件本身无可闭体（陈述 def）；「六件在仓/sorry/失踪」的如实答案 = 全在仓、全无
  证明承载、零失踪 —— 不改写定尺，但把缺口精确定位到 ZITHLQN 箭头一根。
- 缺口清单（后续车道定尺输入）：① LA1 `ZITHLQN_concl` 装配（需 LA25 exists_vv
  两件先闭）；② LA24 `UXCKFPE_p24`（LA27 侧 AYQJTMD/SGTRNAF 的第二 taint 根）。
- 配额纪律：全文件直译 2/2 用满（run1 门 + run2 axioms 面；28 行体探针不计）。

## 6. 验证记录

| # | 探针 | 结果 |
|---|---|---|
| 1 | 体探针 `probe_eapgle_w1.lean`（import 快照 LA27/LA16 oleans，复演体 + 11 枚 axioms） | **EXIT=0**（第 3 跑；前两跑暴露 `lt_or_le`/`le_of_not_lt` 缺名，改屋内形） |
| 2 | 工作副本全文编译（`probe_full1.log`） | **EXIT=0**，0 errors，warning = 既有 6 sorry 位点，EAPGLE 不在其列 |
| 3 | 全文 + 尾部 `#print axioms`（`probe_full2_axioms.log`） | **EXIT=0**；`EAPGLE_p27` 面如实捕获，尾部打印已从交付文件还原剥离 |

预算自报（2×）：工具调用 ≈ 26/110；用时 ≈ 40 min / 2 h。
