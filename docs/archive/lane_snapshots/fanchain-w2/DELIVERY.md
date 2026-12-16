# DELIVERY — fanchain-w2（W2 波：LocalAuto9 `INJ_ROW_B_SY_p9`/`INJ_B_SY_p9` 填体 + S1 判空裁决）

日期：2026-11-02。主仓 ~/repos/kepler-conjecture-lean4 tracked 零改动
（全程只读；收尾复核 `git status --porcelain` = 0）。基线 HEAD ded63ace。
scratch = /tmp/fanw2/。

## 1. 交付物（$S/fanchain-w2/）

| 文件 | 内容 |
|---|---|
| kit-fw2.diff | 单文件 LocalAuto9.lean 补丁；+102/−4（净 +98）；头形 a/… b/…（grep 自检过）；`git apply --check` PASS |
| vac.lean | S1 判空机器裁决件（`False` 从 `hss` 形状单独导出；standalone RC=0）——本波关键证据，随交付存档 |
| Evidence.md | 探针日志、裁决证据链、HOL↔Lean 对照、EV32 实账 |
| DELIVERY.md | 本件 |

scratch（/tmp/fanw2/）：kit/a、kit/b（+ .ev32 尾追件）、vac.lean（v1–v4 调试史）、
ctl.lean（公理名对照）、att_b/att_r、ev32_base/ev32_fill2–fill5、全部 .log（pty）
与 .out。探针串行 + nice -n 19，与其他车道无并发冲突；未写任何禁写路径。

## 2. 落库清单

1. `git apply`（或 `git apply --check` 先行）kit-fw2.diff → lean/Kepler/Text/
   LocalAuto9.lean（HEAD ded63ace 干净态验证过）；
2. 重建 olean（lake 侧，本车道禁 lake 未执行）：`Kepler.Text.LocalAuto9`；
   **下游为空集**——LA9 零 importer（Evidence §5 grep 实证），无级联重建；
3. 复跑归因探针 att_b / att_r（Evidence §1 配方），预期：TOTAL 241 /
   **SORRIED 0** / AXIOMS 0（两根出清）；
4. W3–W4（S4 COLLINEAR_B_SY_p9 / S5 COLLINEAR_AZIM_CYCLE_B_SY_p9，LA9 同文件）
   可直接接力：本件 `fw2_aper`/`fw2_row_inj` 为 W3 的 `fan_not_collinear` 夹逼
   提供同款载体基建，`fw2_iter_succ` 可复用。

## 3. 预算实账

- 工具调用：发车至交付 ≈ **40 次**（上限 110）；中途简报阈值 55 未触。
- 墙钟：≈ 1 小时 40 分（上限 2h）。大头 = LA9 整文件 standalone 编译 6 发
  （基线 1 + 填体 5 轮调试），每发 1–2 分钟，串行。
- Lean 体量：净 +98 行（fw2 段头注 13 + 三私有件 68 + 两 docstring 注记 6 +
  两填体 4，含空行），落在工作单估 60–120 带内。

## 4. 诚实边界与路线偏差（重点阅读）

(a) **路线偏差：S1（PROPERTIES）未消费、G1 桥未建、import LocalAuto11 未加。**
工作单预设「INJ 两件经 G1 吃 S1」被机器裁决否决：S1 的 `hss` 形状不可满足
（universal 周期条款 × `liftAB_p11` 出界补零 ⇒ 全 Fin 表为零 ⇒ 与条款 2 矛盾；
False 从 `hss` 单独导出，vac.lean RC=0，证据链见 Evidence §0）。S1 因此是空洞
真——**任何**定理都无法非空洞地消费它；G1 集合桥即使做出也无客户，import 一个
不被引用的模块属噪声。故本波以 HOL 同等实质的 ℕ 侧路线完成：TECOXBM 的
MOD 簿记由 `fw2_aper`（稳定系统自身对称+周期条款 ⇒ `mod m` 全周期性）逐条
承担——这恰是 HOL `PROPERTIES_OF_FAN_IN_B_SY` 证明体（TECOXBM.hl:207-308）
在 ℕ 表上的实质，非绕行（FIDELITY §B 判 S2/S3 FAITHFUL 的前提正是吃该条款）。

(b) **上游缺口上报（S1 修复定尺，编排者裁决；本车道不动 LA11——陈述冻结且
非本波文件）**：`PROPERTIES_OF_FAN_IN_B_SY_p11`（W1 产物）为空洞真，W1 的
「标准三 + sorry −1」账面维持，但其对本战役后续波次（W3–W8 计划中一切
「吃 S1」的节点）**不可用作喂料**。修复方向（三选一，均 30–80 行级）：
① `constraintSystem_p4` 周期条款改 `∀ i ∈ s, ∀ j ∈ s`（限域；改 LA4 定义，
   波及面需普查既有消费者——目前 PROPERTIES 是唯一 hss 客户，波及面可能为空）；
② `liftAB_p11` 出界改非零哨值并同步条款（改 LA11:1452 + PROPERTIES 证明体
   相应小改）；
③ PROPERTIES 陈述改吃 ℕ 表直译 `stableSystem_p4 k d (Ico 0 k) a b J f`
   （`a b : ℕ → ℕ → ℝ`，去 liftAB——最贴 HOL，G1 桥则改为 Fin↔ℕ 表平移引理）。
   建议 ①（最小、语义最贴 HOL 周期条款的本意）。**W3 发车前需裁决**，否则
   W3+ 的 S4/S5 证明不应引用 S1（W3–W4 本就可经 `fan_not_collinear` 直取，
   不必等 S1）。

(c) **docstring 非逐字**：两定理签名行逐字冻结（diff − 列表仅两行旧 docstring
尾行 + 两行 sorry）；docstring 末段追加 fanchain-w2 注记（旧文
「DISCHARGES: from PROPERTIES_OF_FAN_IN_B_SY」按新事实改写为 fw2 路由注记——
留旧注会误导 W3+ 接力）。若编排者要求注释亦逐字，可退回重出 kit（5 分钟）。

(d) **INJ_B/INJ_ROW 证明因子化**：HOL 两份证明是逐字双拷贝（各 16 行）；Lean
侧因陈述序（INJ_B 先于 INJ_ROW）不可相互引用，故经前置私有件 `fw2_row_inj`
因子化，两冻结陈述各自引用。语义同构，披露备查。

(e) **锥面探针未复跑**：落地态 `SORRIED 0` 复跑需重建 LA9 olean，本车道禁
lake，故以 EV32 standalone（工作单 W2 判据原文）为完成判据；olean 重建后按
§2.3 复核。归因账面：两根原为叶 sorry（TOTAL 241 / SORRIED 1 / AXIOMS 0，
recon pC/pD 同构），出清后不触任何其他节点的债面（叶 ⇒ 零级联）。

(f) **LA9 死代码地位不变**：本波两根出清后 LA9 仍零 importer、不在全锥
SORRIED 节（recon §1「死代码确认」）；其价值仍为 LA23 链启用后的预置件账面
（与 W1 的 PROPERTIES 同地位）。LA23 侧 W8 装配波若引用本件，届时 LA9 才入锥。

## 5. 完成判据对照（工作单 W2 行）

- 「LA9 编译 RC=0」 ✓（填体整文件 standalone，ev32_fill5，RC=0）；
- 「INJ 两件无 sorryAx」 ✓（标准三 `[propext, choice(=Classical.choice 缩写),
  Quot.sound]`，对照探针实证缩写关系）；
- 「GATE_ROOTS = LocalConcl 探针面不变」 — 结构性满足：LocalConcl 不 import
  LA9（grep 实证），其锥面不可能受本波影响；归因探针改以 INJ 两根直取
  （recon 配方同款 sed），出清判据见 §2.3；
- 「基线对照 sorry 恰减 2」 ✓（17 → 15，余 13 条逐位 +98 平移，零新增）；
- 「新增 import LA11 + python BFS 无环」 — 不适用（判空裁决，见 §4(a)）；
  无 import 变更 ⇒ 无环平凡成立。
