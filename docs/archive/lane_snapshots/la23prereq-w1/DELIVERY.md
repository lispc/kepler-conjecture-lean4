# DELIVERY — la23prereq-w1

- 车道：la23prereq-w1 ｜ 日期：2026-10-28 ｜ 基线：主仓 `851e1b49`（tracked 零改动、零 lake、零 worktree/symlink；全部探针 /tmp 直调 lean，7 件 exit 0，`drafts/*.out` 存档）
- 交付物：
  - `PREREQ-PLAN.md` — 总图（四腿状态 + 五前置件状态 + 验证明细 + SF-C3 新发现 + SF-C2 两案对比 + 施工图精确版 + CASE_5/6 工时）
  - `drafts/` — probe1-6（探针原文 + .out 输出档）+ `draft-prereq-legs.lean`（汇总落地草案，恰 1 条 NEEDS sorry，编译净）
  - `PROGRESS.md` — 时间线
- 核心结果：
  1. **HDPLYGY 四腿：2 闭合 + 1 缩减 + 1 形状修正**。leg1（dFun 连续）与 leg4（有界性）全证 CLEAN（标准三）；leg2（tauFun 连续）交付三件 CLEAN 缩减 kit（固定域化 `tauFun_eq_fixedDomain`、ncard `fixedFun_ncard`、还原 `continuousOn_tauFun_of_azim`），残余隔离为 1 条 NEEDS、两根均在既有 sorry 巨人（`PROPERTIES_OF_FAN_IN_B_SY_p11` LA11:1489、CONTINUOUS_ON_RHO_FUN_AND_AZIM 巨人链 LA9:568-660）；leg3 交付 annulus∧C1 闭因子 CLEAN，**发现草案的孤立扇因子形状存疑**（HOL 证的是联合集闭，3100 行证明动用 `2 ≤ a i j` 界），真 NEEDS = `CLOSED_SY` 巨人（主仓 LA18 `CLOSED_SY_p18` 现成 sorry 位）。
  2. **五前置件：4 件 CLEAN 填体**（LA24 侧 `NOT_EMPTY_CASE_4_IS_SCS_p24`、`IN_NOT_EMPTY_B1_SY_4_IS_SCS_p24` 经 LA36 已证通用核 + periodic2 胶合；LA23 侧 `V_E_FF_IS_SCS_CASES_4_p23` 自含重证（通用 k）、`IS_SCS_STABLE_SYSTEM_p23` 自含重证（通用 k>3，torsor + 约束走查 + card 界全链）；冻结陈述逐字、体替换）。**TAUSTAR_EQ 三桥被 SF-C3 阻塞**（不硬凑）。
  3. **SF-C3（新发现）**：`scsToStableSy_p23` 硬编 `d := 0`，HOL 记录 d 槽 = `scs_d_v39 s`（UXCKFPE.hl:450）⇒ 冻结 TAUSTAR 桥一般不成立；**LA36 FIDELITY-FIX 2026-09-17（`scsToStableSyD_p36`）即为同一缺陷的在库修复，未回灌 LA23**。probe6 机检：`d = 0 := rfl`、J 空时 dFun=0 vs dsv=s.d、LA36 修正件 `d = s.d := rfl`。修复建议：def 级 `d := s.d`（LA23 外零消费方）+ 通用 d 部分恒等式（~100 行）。
  4. **SF-C2 两案结论**：(a) def 加 hs 参（推荐）——本车道 probe4 已证净 k>3 喂料（`IS_SCS_STABLE_SYSTEM_p23`），LA23 外零消费方，数小时级 + 闸；(b) 删字段对齐 HOL——LA23/24/36 约 40+ 件记录面翻新，1-2 窗。**推荐 (a) 并与 SF-C3 的 d 槽修复并案。**
  5. **CASE_4 全链到「可闸」**：本窗后仅差 2 件——SF 裁决 + d 恒等式下的 TAUSTAR 桥填体（0.5 窗）与 CASE_4 落体（0.25 窗，probe3 已端到端验净）；leg2/leg3 巨人不挡 CASE_4 闸（HDPLYGY 两腿以显式假设进入装配体）。
- 铁律遵守：探针 LEAN_PATH 直调 + nice -n 19；无 admit/native_decide；主仓 tracked 零改动；草案内 sorry 全带 `-- NEEDS:` 计数注记（汇总草案恰 1 条）；LA23/LA24 冻结陈述一字未改；SF-C3 只记不改。
