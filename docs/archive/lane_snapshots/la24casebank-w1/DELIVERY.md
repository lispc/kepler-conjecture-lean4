# DELIVERY — la24casebank-w1

- 车道：la24casebank-w1 ｜ 日期：2026-10-28 ｜ 基线：主仓 `851e1b49`（工作树仅既有 handoff 改动与 A2 untracked，本车道零触碰、零构建、零 lake）
- 交付物：
  - `PORT-PLAN.md` — 总图（HDPLYGY 移植 + 四件状态 + SF-C1/SF-C2 + M0/M1 影响账 + 落库施工图）
  - `drafts/` — 探针 6 枚（probe1/2/3/4/4b/5）+ 落库草案 2 份（draft-hdplygy-la23 / draft-case4-body）
  - `PROGRESS.md` — 时间线
- 核心结果：
  1. **HDPLYGY 极小化器移植**：Mathlib EVT 核 + 端口主件 + 连续性分解（tau_star = tau_fun − d_fun）+ Heine–Borel 紧性还原，四件 /tmp 验净（CLEAN）；两条硬腿隔离为 4 条 NEEDS（dFun 连续 / tauFun 连续 / 扇条件闭性=WJSCPRO 核 / 有界性），陈述全部 elaborate 验证。
  2. **CASE_4/5 部分闭合**：装配体（极小化器 un-flatten → Periodic/cycRow/flattenRow 恒等 → IN_NOT_EMPTY → BBprime 三合取）assumption-form 端到端验净；glue 含 LA36 已证风扇桥接线（LA24 需加 `import Kepler.Text.LocalAuto36`，acyclic 已验）。CASE_6 同构待抄。剩余缺口逐件列于 PORT-PLAN §3。
  3. **CASE_3 阻塞 = SF-C1**：冻结 k=3 体集 builder 把「成员的行」写成「vv 的 cycRow」（成员与条件脱钩）；probe1 机检：冻结 `IN_B_SY1_COLLINEAR` 在任一 k=3 BBs 实例下**可反驳**（CLEAN 条件反驳）、冻结 `HDPLYGY_CASE_30` **被空真**（hne+hnc 在零矩阵出 False，无 tau 数学）。HOL 引用 UXCKFPE.hl:1878/:1926；改述提案在案，陈述未动。
  4. **SF-C2（新发现）**：`StableSyP23.stable` 字段（LA23:151/232，HOL stable_sy 七元组无此字段）使 `scsToStableSy_p23` 成为常量级 sorry——probe4/4b 实证**仅提及即 sorryAx**；四件全填后 UXCKFPE_p24 及上游 cone 的 SORRYAX 面仍不净。
  5. **M0 账**：本窗兑现 0（诚实账）；−4 口径维持于前置件填齐后，cone 自愈（5 条下游链「零改动即净」）挂 SF-C2。
- 铁律遵守：全探针 LEAN_PATH 直调 lean（配方头部）、nice -n 19、/tmp 单文件；禁 lake/worktree/symlink；主仓 tracked 零改动；无 admit/native_decide；草案内 sorry 全部 `-- NEEDS:` 注记并计数（HDPLYGY 腿 4 条）。
