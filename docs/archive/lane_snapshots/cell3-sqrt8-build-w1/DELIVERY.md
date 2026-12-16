# DELIVERY — lane `cell3-sqrt8-build-w1`（2026-11-19）

**一句话判词：`nliCell3QZECFICwt0sqrt8`（Assembly.lean:419）真证收线——SORRIED −1，
`#print axioms Kepler.Text.NliSqrt8.s8_bank` = `[propext, Classical.choice, Quot.sound]`
（标准三，零 native、零 sorryAx）。**

## 交付物

- `patch.diff`：新文件 `lean/Kepler/Text/NliSqrt8.lean`（4017 行）+
  `lean/Kepler/Assembly.lean` 两处（1 import 行 + 1a-3/7 sorry→真证替换，含注释刷新）。
  双侧 `a/lean/... b/lean/...`（PR-15 合规；`git status` 检查过无 D/无 tmp 泄漏）。
- `work/`：`gen_cells.py`（cell 表生成器 + Fraction 精确审计）、`validate_cert.py`
  （证书真值 soundness 扫）、`gen_lean.py`（Lean 量产生成器）、`apply_assembly_patch.sh`。
- `logs/`：全文件编译日志（error 0）、Assembly 岛编探针日志、axioms 审计输出。

## 路线（与卡的偏离，按纪律 1 回退链）

**主案（matanJoint-10 + L5 lfun·D 反单调）按卡上回退链降级为 perSlot+prodMin
（w2a_cell 孪生，SCOUT 的 S0 链）**，两处数学根因（施工前定位，非编译期碰壁）：

1. `matan` 在整个域上**递减**（matan(0)=1 > matan(1)=π/4），故卡上 L5
   「lfun·coef·matan 三非负反单调函数之积反单调」不成立——matan 因子在左支上
   v₅ 反单调 ⇒ 因子**递增**，prefactor 在 y5 向混合。其数值真性（grid 已验证）
   依赖跨侧抵消，非 per-factor 可证。
2. matanJoint S-界 `s_i ≤ matan(T_i)/a_iL` 同样非 per-factor 成立
   （δ→0 点上 matan→1 而 a_iL 取乐观角）。SCOUT 的 28³ soundness 扫通过是
   S/D 两侧耦合的运气，Lean 侧需逐 cell 耦合不等式，不可机械。

回退链上「perSlot-24」同样依赖 L5（verify60 的 perSlot-24 margin 用 dv=antiHi），
故直接取链条末端的 **S0（perSlot+prodMin）**——每因子方向全部独立成立，
`w2a_cell`（NliBanks20:986，已落库 axioms-clean）的严格孪生，零新数学。

## 数学内容（新文件）

- **δ 反单调**（新，干净因式分解，比 wt2A 的更弱假设）：
  `δ(A')−δ(A) = −(A'−A)·((B−4)(C−4)+2(A+A'−8))`，b/c 向对称；
  只需 `B,C ≥ 4`、`A+A' ≥ 8`（sqrt8 盒上全部平凡成立）。
- **右支**：`nb18_s8_eta_dlt_neg` 复证（NliBanks18 §12 是 private，本文件 ~70 行
  重证，含 ups_eq/ups_pos）。
- **左支**：`s8_cell`（w2a_cell 孪生）+ 26 个 cell 实例 + by_cases 树分派 +
  `s8_c3_symm`（y5↔y6 核对称，`solEuler` x1↔x3 与 `dih` x3↔x5 的 ring 级槽对称
  两条 + unfold 重排）使 30 叶 → 26 实例（4 片外叶为 absurd 分支）。
- **cell 表**（gen_cells.py 自适应生成，全部常量有理）：
  30 叶覆盖全盒（0 覆盖缺口，60×60×3 网格审计），y5≤y6 归一半空间 26 实例；
  **精确有理 margin 最小 +2.6398e-4**（Fraction 逐 cell 验证 > 0），
  全部 guard（t5h,t6h ≤ 3、dx5L/dx6L > 0、S ≥ 0）通过。
- **soundness**（validate_cert.py）：每 cell 22³ 精扫真值 ≥ 证书 margin，
  **0 违反，最差 gap +0.0029**；全盒左支真值最小 +3.7447e-3
  （= reeval 侦察 interval 认证的角点地板）。
- 消费件全部已落库 axioms-clean：NliBanks11（nb11_c3_unfold/nb11_c3_indep/
  matan 界）、NliBanks17（two_hminus 界）、NliBanks20（ea4X/5X/6X + 9 条
  mono/anti、sol_euler/dlt/dih 槽恒等、dx 角、lfun_half_ge）、
  Gamma4ValCornerKit（g4v_AB_bounds：K1 ≤ 0.6443107122、0.0647174928 ≤ K2）。
  **零新 axiom/sorry/native_decide；零 def 改动；陈述零改动。**

## 编译与验收

**状态（2026-11-20 复航后）：模块级验收全部完成，patch 定稿。**

- 全文件 `orch_compile.sh`（3 槽协议，round-10）：**RC=0，error 0**，
  322 s / 峰值 RSS 7.11 GB（`set_option maxHeartbeats 8000000`，仓库 43 文件
  先例档）。
- 文件尾自审计 `#print axioms`：s8_cell、s8_half、**s8_bank** 及全部机器层定理
  = `[propext, Classical.choice, Quot.sound]`（零 sorryAx、零 native）。
- 签名探针 + 模块探针（logs/sig_probe.log、lp_probe3.log）：RC=0，
  `s8_bank : bank_QZECFICwt0sqrt8` 签名核对通过。
- **岛协议注记**：LEAN_PATH 首个含 Kepler/ 顶层目录的 entry 独占解析
  （PR-19 经验复现，双向测试），岛 olean 已按 PR-19「最简法」增量装入
  `.lake/build/lib/lean/Kepler/Text/NliSqrt8.olean`（新增文件，零现有模块
  冲突；池恢复链不会触达未知新模块）。
- **Assembly 岛编（wired，logs/assembly_island.log）**：被池缺口挡住——
  `Kepler/Graphs.olean`、`Kepler/Interval/`、`Kepler/LP/`、
  `Kepler/Text/NliQitnpea.olean` 等池恢复链未及模块缺失（Assembly 的
  import 闭包远宽于本模块的 99 件闭包）。接线 diff 已就绪并过
  `git apply`-形状检查（patch 内含）；待池扫到这些模块后由编排者闸内
  重跑岛编（预期 rc=0/0 err、sorry 警告 59→58）。
- **编排者义务**（本车道不做）：auto_gate 闸（roots 步按 §4 禁用口径跳过）+
  亲跑 `#print axioms Kepler.the_kepler_conjecture_e2e` 验收口径
  （2026-11-19 编排者勘误）：**根面仍是 589 = 585 native + 标准三 + sorryAx，
  且与基线逐条同集不变**——本件只清 sqrt8 一条，锥内还有 50 条 nli* sorry；
  变化的是 **K_SORRIED 51→50** 与 `s8_bank` 本体恰标准三
  （`[propext, Classical.choice, Quot.sound]`）。

## 工作纪律备注

- 车道全部产物在 /tmp/cell3-sqrt8-build-w1/ 与本快照；主仓 tracked 零改动
  （Assembly 探针后已 checkout 还原；新文件以 untracked 留位供闸复用）。
- 遇难先查原版（AGENTS §8）：本路线即 wt2A `ebd11b13` 生产范式的复刻，
  与 HOL 原版同对象（ineq.hl:1406）同口径。
