# DELIVERY — sfc1c2draft-w1

- 车道：sfc1c2draft-w1 ｜ 日期：2026-10-28 ｜ 基线：主仓 `9cd305ad`
  （工作树仅既有 untracked A2 件，本车道 tracked 零改动、零构建、零 lake）
- 交付物：
  - `PROPOSAL-C1.md` — §80 全文草案（SF-C1，临时号）：LA24 k=3 体集
    builder 移植误植，判 **A**（机检钉死：可反驳 + 空真）
  - `PROPOSAL-C2.md` — §81 全文草案（SF-C2，临时号）：`StableSyP23`
    `stable := sorry` 常量级污染，**两修复路线各一 patch + 对照表**，
    推荐案①（hs 参喂字段），案②备落
  - `patches/80-k3-builder.patch`（+46/−24，LA24 单文件 5 hunk）—
    `git apply --check` ✓
  - `patches/81a-stablesy-hs-param.patch`（+53/−40，LA23+LA36）—
    `git apply --check` ✓（**与 81b 互斥，不可同 apply**）
  - `patches/81b-stablesy-drop-field.patch`（+77/−63，LA23+LA24+LA26+LA36）
    — `git apply --check` ✓
  - `VALIDATION.md` — 探针配方 + 编译账 + 三处编译差错修正实录
  - `drafts/` — 探针 4 枚（probe80_base / probe80_fix / probe80_refute_fixed
    / probe81_mech）+ 输出全档 4 份
  - `PROGRESS.md` — 时间线
- 核心结果：
  1. **SF-C1 判 A 成立（机检）**：反例复现（冻结 collinear 件 + 任一 k=3
     BBs ⇒ False，零矩阵；HDPLYGY_CASE_30 hne+hnc 联合矛盾）→ 改述形
     （行索引）四件 elaborate + 真内容 CLEAN（`flattenRow_mem_B3fix`）+
     零矩阵排除 CLEAN（`zero_not_mem_B3fix`）→ **负控**：旧反例策略在
     改述形上死亡（exit 1 双类型错）。patch 80 全文件编译 exit 0。
  2. **SF-C2 两案机制双验证**：案① taint 重归属到在册 M0 件
     `IS_SCS_STABLE_SYSTEM_p23`（t1a 仍 sorryAx 但可见、在 la23prereq 填
     体清单，cone 自愈时点不变）；案②立即净（t7 无 sorryAx）。推荐案①
     （HOL 子类型保真 + LA26 十二处已证推导零改 + 半径减半）。
  3. **消费面普查（全树 grep，封闭）**：`scsToStableSy_p23` 消费者 = LA23
     四桥（零外部）；`scsToStableSyD_p36` = LA36 八桥（零外部）；
     `.stable` 证点 = LA26 十三处（LA8 的 `.stable` 属其自有 `StableSy`
     孪生，不涉）；SF-C1 六件 k=3 pieces 唯一调用点 = CASE_3 顶层 +
     UXCKFPE case split（陈述不动）。
  4. **编译验证抓错三处并修正**（81a def 前向引用 → def 移位至
     IS_SCS_STABLE_SYSTEM_p23 后；81a LA36 refine 漏 h3k 位参；81b LA26
     调用点位次）——六个全文件编译点全绿；81b 的 LA24/LA36 跨链编译受
     `lean -o` 单根限制未跑（两处改形为探针验证的零消费者构造面，诚实
     披露为缺口，立案后编译窗闸收口）。
  5. **与在飞/待落件避让**：la23prereq-w1（LA23/LA24 同文件）：SF-80 触
     LA24:1199-1379（k=3 节）vs la23prereq :1124-1196/:44-48，hunk 不交；
     SF-81 触 LA23 def 区 + 四桥 hs1 陈述行 vs la23prereq 桥体/前置件，
     行不相交但同文件——**建议 SF-81 先落，la23prereq 在新陈述上填体**；
     SF-80 与 la23prereq 后落方 rebase。波 2 kit2-5（LA23 尾部新节/LA24
     CASE 体）无 hunk 交叠；SF-77（LA22）、m1asm B 批（LocalConcl）、
     A2 零交集（81a 已刻意免 LA22 新 import）。
- 铁律遵守：LEAN_PATH 直调 lean（零 lake）、nice -n 19、/tmp 全部工作区、
  patch = `cp` 整文件 → `diff -u`（无时间戳）、主仓 tracked 零改动、
  `git apply --check` 三件实测过、无 admit/native_decide、诚实取证
  （含三处编译差错与一处未跑通的验证缺口全记录）。
