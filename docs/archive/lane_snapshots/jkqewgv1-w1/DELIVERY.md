# DELIVERY — jkqewgv1-w1（JKQEWGV1_concl（LA1）侦察 + 首刀分段 + 原位真证）

车道：`jkqewgv1-w1`（lean 车道）。基线 HEAD：`3cb72c17`（2026-11-13 实测；
工作树未 commit 的 jv23/LA29、K2/LA27、接线/Assembly、AGENTS.md 均不触 LA1，已核）。

## 0. 判词

**GO（首刀即全刀）**：`JKQEWGV1_concl`（LA1:2196，13 条 Text 章级债之一）已在
**LA1 内原位真证**，`patch.diff` = 单文件 LA1 +360/−2 行，陈述逐字冻结，零新
import，零新增 sorry/`native_decide`（standalone 直编 RC=0 / 0 error，公理面见
Evidence.md 探针日志）。
关键侦察结论：HOL 3,307 行 case 机**不需要重走**——LA23 侧 2026-11-03 已落
direct-curvature 路线（`JKQEWGV1_p23` 全真证、不再消费 CASE 银行），本车道把该
路线的 19 件自含 kit 逐字搬进 LA1（改名 `jkqw1_*`），一步关闭 LA1 存根。

## 1. 侦察

### 1.1 Lean 树定位

- `JKQEWGV1_concl`：LA1:2196-2200（`sorry` 体，13 条 Text 章级债之一）。
  陈述（冻结）：`isScsV39 s → BBsV39 s vv → taustarV39 s vv < 0 → 3 < s.k →
  solLocal (Set.range …) (Set.range …) < Real.pi`（HOL appendix.hl:690 同形）。
- LA1 = 全树契约注册表（40+ 模块 import 它；它只 import Geom.Aff/Coplanar/
  LuneVolume、Fan、PackingAuto2/18、SphereKit、Statement、Mathlib）——**闭包内
  不含任何 LocalAuto\***（续239 架构注记：LA1 存根不可能在 LA1 内证，须 `_pNN`
  形下游真证 + LocalConcl WIRE）。
- 下游孪生 `JKQEWGV1_p23`（LA23:4730）：**已真证**（w5b4 落库，2026-11-03 续240），
  走 direct-curvature：负 taustar ⇒ `solLocal < 9/10 + 4·sol0 < π`，**不消费**
  `JKQEWGV1_CASE_4/5/6_p23`（三 CASE 仍 sorry 但已无任何消费者——LA23:2420/
  4121/4212 的 NEEDS 注记为历史遗留）。`JKQEWGV1_discharged`（LocalConcl:3714）
  经 `simpa only [Set.image_univ]` 接线，union-reach 2026-11-05 实测 K_SORRIED 0。
  **全树 grep 确认：LA1 的 `JKQEWGV1_concl` 本身零消费者**（LocalConcl 只消费
  LA23 的 `_p23`），其 sorryAx 不进任何已接线出口，但按验收口径（AGENTS §1 零
  sorryAx）章级存根必须原位关闭——本 patch 即关闭之。
- 文档漂移（如实报告，本 patch 不触）：`LocalConcl.lean:300/401` 仍写
  "JKQEWGV1/2/3_p23 masters sorried"；`axiom-ledger.md:137` 仍写
  `JKQEWGV1_discharged` CONFIRMED(预测TAINTED)——均 2026-11-03 起过时（探针/
  union-reach 实测标准三）。`docs/scouts/bola1-dep-map.tsv:10` 同过时。

### 1.2 HOL 源结构（reference/flyspeck/text_formalization/local/JKQEWGV.hl，3,307 行）

```
65-408   IS_SCS_STABLE_SYSTEM（generic stable-system 套件，组合）
409-706  IS_SCS_TRI_STABLE_SYSTEM（k=3 用，组合）
707-1127 case-4 桥套件（V_E_FF/IN_IS_SCS/TAUSTAR_EQ，组合+簿记）≈420 行
1128-1185 JKQEWGV1_CASE_4（58 行：stable_sy + GBYCPXS + REAL_ARITH 收束）
1186-1609 case-5 桥套件 ≈420 行
1610-1667 JKQEWGV1_CASE_5（58 行，同型）
1668-2131 case-6 桥套件 ≈464 行
2132-2190 JKQEWGV1_CASE_6（59 行，同型）
2191-2939 k≤3 消去套件（IS_SCS_NOT_COLLINEAR_BBs_CASE(_LE)_3，GBYCPXS 消费）
2940-2969 JKQEWGV1 主件（30 行：k∈{4,5,6} 分拆 + INST_TYPE 实例化）
2974-3135 JKQEWGV2_CASE_4/5/6（circular 引擎，48 行×3）
3136-3172 JKQEWGV2 主件；3173-3307 JKQEWGV3（lunar 套件 135 行）
```

JKQEWGV1 全路线 ≈ 2,900 行；每 case 本体仅 ~58 行（stable_sy 构造 →
`TAUSTAR_EQ_TAU_STAR_IS_SCS_CASE_*` → `IN_IS_SCS_CASE_*` → `GBYCPXS`（ tame 表
tau3 ≤ 0 大机，GBYCPXS.hl:668）→ `REAL_ARITH_TAC`），体量全在桥套件。

### 1.3 历史侦察（docs/ grep 摘要）

- `docs/history/changelog-archive.md` 续236/237/239/240：w3b 落 JKQEWGV2 全族；
  w5b1 落 `JKQEWGV3_p23`（顺带产出 `w5sg3_solLocal_lt` 曲率核 + 数值腿
  `9/10+4·sol0<π`）；**续240 w5b4 落 `JKQEWGV1_p23`**（+270/−3，14 件 `w5sg4_*`，
  "JKQEWGV 全族清零，LocalConcl 三条 discharged 全标准三"；卫生债 = w5sg3 块
  逐字复制改名，因声明顺序不可前向引用）。
- 续239 架构注记：LA1 `_concl` 存根闭包太小须 `_pNN` + WIRE——**本 patch 是首个
  打破该判例的落库**（direct-curvature kit 全部只依赖 LA1 闭包内定义，故可原位）。
- `docs/archive/handoffs/la1-handoff.md:72`、`docs/scouts/m1-ledger.tsv`（port 证填
  farm 口径）、`fidelity-audit-v1/v2.tsv`（DIR/PREM 对契齐）均无更深卡点记录。

## 2. 可切性判词

若走 HOL 复刻：必须拆波（3 个桥套件 × ~420 行 + GBYCPXS 大机，>2,000 行）。
**但 Lean 侧已有等价真证路线（w5b4 direct-curvature），其依赖核恰好自含**：
19 件 private kit（曲率核 + 数值腿 + dart 簿记）全部只消费 LA1 闭包内定义
（`solLocal`/`tauFun`/`azimInFan`/`rhoFun`/`dsvV39`/`taustarV39`/`cstab`/
`Periodic`/`isScsV39`/`BBsV39`/`isEarV39` 在 LA1 本体；`sol0`/`setSum`/`h0` 经
PackingAuto2；`azim_nonneg` 经 Geom；kit 内每件均在 LA23 实测标准三）。**分段
方案因此塌缩为一段**：kit 逐字搬运（改名 `jkqw1_*`，复用 LA1 既存
`la1periodic_mod` 省 1 件）+ 胶合 26 行。估时 1 波；实测首编即 RC=0（24.9 s）。

## 3. 首刀（= 全刀）：LA1 原位真证

### 3.1 patch 面（`patch.diff`，单文件）

`lean/Kepler/Text/LocalAuto1.lean`：
- FILE MAP 1 行补注（`JKQEWGV1_concl` 首个原位关闭，纪律：注释随代码走）。
- `JKQEWGV1_concl` docstring 更新（"Proof pending." → 路线注记）。
- 新增 19 件 `private theorem jkqw1_*`（插在 `JKQEWGV1_concl` 之前，
  头部 `/-! ### JKQEWGV1 in-file discharge kit … -/` 块注记写明出处与路线）。
- `JKQEWGV1_concl` 体 `sorry` → 26 行胶合（`taustarV39` 展开 → `tauFun − dsv<0`
  → dart 有限性（周期路线，不依赖扇）→ `lt_trans (jkqw1_solLocal_lt …)
  jkqw1_nine_add_4sol0_lt_pi`）。

### 3.2 纪律核对

- 陈述逐字冻结：diff 中 `theorem JKQEWGV1_concl : …` 声明行零改动（仅体与
  docstring）。
- 零新 import、零新 sorry/`native_decide`/`axiom`；sorry 计数 78 → 77（删除面
  = 被真证声明的 `sorry` 恰好一行）。
- 搬运忠实度：19 件体逐字（仅标识符改名 + `la1periodic_mod` 方向翻转
  `.symm`）；与 LA23 原版逐件可机械互译。
- 评论深度核查：`/-` 482 / `-/` 482 平衡，无注释内字面 `-/`（雷区 1/5）。
- 主仓 tracked 零改动（a/b 隔离工作区制；patch 经 `git apply --check` 验证）。

## 4. 验证

见 `Evidence.md`：standalone 直编日志（RC=0、0 error、sorry 警告 77）、
`#print axioms` 20 条探针（`JKQEWGV1_concl` + 19 件 kit）、`git apply --check`、
round-trip 比对。

## 5. UNRESOLVED / 后续

1. **LA19 环问题（工单要求模拟）**：实测 LA22→LA19 **无路径**、LA19→LA22 有
   路径（LA19→LA18→LA21→LA22，BFS 68 模块闭包）。即 **LA22 import LA19 本无环**
   ——emptykit-3 §3.3 "import 即环"判词与机器证据冲突，以机器证据为准（勘误）。
   那么 `empty_6T1_p22` 的第二卡（`terminal_hex_taum`）可以**直接在 LA22 import
   LA19** 消费 `terminal_hex_135_reduction_p19`（DEF-FIX 提案：**不需要**；若
   不愿扩 LA22 闭包，再在 LA22 内用 5 条 registry 重导出）。6T1 第一卡
   （`JKQEWGV1_concl`）随本 patch **解除**（LA22 本就在 LA1 下游）。
   ⇒ `empty_6T1_p22` 判词应从 BLOCKED-on-JKQEWGV1 升级为 **可解**。
2. LA23 侧 `JKQEWGV1_CASE_4/5/6_p23` 3 件 sorried 孪生已无消费者，成纯档案
   债（不影响任何出口面）；是否删件走 DEF-FIX/SF 通道另议。
3. 本 kit 对 `JKQEWGV2/3_concl`（LA1 同区存根）**不可复用**（JKQEWGV2 走
   circular 引擎需 ConvexLocalFan 机、JKQEWGV3 走 lunar 机，均超 LA1 闭包）。
4. `empty_5T1_p22` 不受本 patch 直接影响（其卡点是 `vv_split_azim_generic` 族）。
5. 文档漂移 3 处（LocalConcl:300/401、axiom-ledger:137、bola1-dep-map:10）建议
   编排者随手刷新，本车道不越权改。
