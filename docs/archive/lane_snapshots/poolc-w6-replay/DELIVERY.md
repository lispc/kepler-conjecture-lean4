# DELIVERY — lane poolc-w6-replay（2026-10-28，主仓 HEAD 76771f7e）

任务：为编译窗第一件「poolc-w6 PA25（−11）重放」出施工图。**零主仓 tracked
改动**；施工图 + /tmp 预验证候选件。

## 交付物

- `REPLAY-PLAN.md`（正本：口径正名/逐件现状/冲突面/判词/顺序/直源账复核）
- `PackingAuto25.replay-candidate.lean`（重放候选件 = HEAD + w4+w5+w6 累计
  delta，机械三方合并 + 唯一调整 G1 去重；**未 apply 到主仓**）
- `pa25_replay_check1.log`（候选件全文件 elaboration：`lake env lean`
  EXIT=0、0 error、36.9s、sorry 警告 42）
- `pa25_replay_probe5.log`（axioms 审计终版：21 项全标准三、零 sorryAx、
  0 error、EXIT=0）
- `pa25_replay_probe3.log`（同审计首跑，21 项已全出，尾部探针件 docstring
  语法噪音，被 probe5 取代，留证）
- `MD5SUMS` / `PROGRESS.md`

## 核心结论

1. **口径**：「−11」= poolc-w6 快照内 **w4(7)+w5(2)+w6(2) 三波未落库
   e2e 直源闭**。快照 DELIVERY「7 闭/锥 −2」是 w6 单波口径，两者一致不矛盾。
2. **判词分布：16/16 REPLAY-AS-IS，翻案 0，BLOCKED 0**。SF-75/76 与 16 闭
   零陈述交集（两案纯证填）；唯一装配调整 **G1**：`p25w5_bump_mem` HEAD 已有
   SF-76 副本（:9780），快照副本（:10233）必须弃用——「直接 apply」必编译错
   的实证。
3. **冲突面 = 1 块**（git merge-file 实测）：G1 所在位。SF-76②③ 与 w4 的
   gamma_qu/azim1 闭相邻不重叠，自动分离，两侧全数存活。
4. **直源账 −11 维持**：11 件在 HEAD 全部仍是 sorry 桩（逐件 grep 实证）；
   SF-76 闭合的 ztg4 不在 11 内（无重复闭合）；合并件 sorry 警告
   **58 → 42 恰 −16**（11 直源 + 5 kit），16 闭位置与警告位零交集。
5. **axioms 审计 21/21 = `[propext, choice, Quot.sound]`，零 sorryAx**——
   含 w5 两闭 `real_model_g_qxd`/`real_model_gaz9`（**首次获探针实证**：
   w5 终稿从未绿编，w6 只编译未探其 axioms）与全部 5 kit + 4 私件代表。
6. **重放顺序**：单文件单 splice 无件级序；候选件 +841/−16（删除面 = 恰
   16 行裸 sorry）。序列 = 覆盖/patch → 锁构建 → 闸（THM 代表
   `MCELL3_CRITICAL_WEIGHT`，可加发 `real_model_gaz9`）→ **单提交**落库
   （三波同车，message 分波记账 −7/−2/−2；勿拆三提交，中间态未单独验证）。

## 事故记录（诚实披露）

第三次 `lake env lean` 触发 lake 包健康检查，**删除主仓
`lean/.lake/packages/mathlib`** 且重克隆失败。根因 = 全局 git `insteadOf`
把 https 重写为 git@（SSH），与 manifest URL（https）不一致，lake 判
「URL has changed」；触发间歇（同命令前两跑正常）。**已修复**：/tmp/poolc-w6
工作区 `cp -Rc` APFS 克隆回填（rev 905b95818eb3 与 manifest 逐字一致，16s）
+ origin set-url 回 https。**A2 无恙**（独立树 /private/tmp/a2-rest9w2）。
主仓 tracked 文件零改动（.lake 为 untracked 依赖目录，恢复原态）。
防范建议见 REPLAY-PLAN §7；本车道后续探针改手工 `LEAN_PATH` 直调 lean。

## 雷区（本车道新增）

1. `/-- -/` 文档串后接 `#print` 命令 = 解析错（expected 'lemma'）；探针
   append 用 `/-! -/` 节注释。
2. 探针行须在 `end Kepler.Text` **之前**（namespace 内）插，否则短名
   Unknown constant（sf6373debt-w1 同款陷阱复刻）。
3. lake 包健康检查 + insteadOf = 删包雷（见事故记录）——主仓与 lane 工作区
   的 mathlib origin URL 形态不同（ssh vs https），跨区拷包后必须
   `set-url` 对齐。
