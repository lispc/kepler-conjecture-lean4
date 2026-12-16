# DELIVERY — sf80-refresh（§80 刷新车道，2026-10-28）

- 状态：**完工（勘定 + 重验 + 机检 + 普查 + 可行性，零 patch 变更）**。主仓 tracked 零改动；scratch `/tmp/sf80/`；零 lake 子命令、零 `.lake/` 触碰、零 lean 直调。
- 基线：主仓 HEAD `892dcf5e`。
- 一句话结论：**§80 归档 patch `80-k3-builder.patch` 对现 HEAD 原样可贴（apply --check PASS + scratch 实应用六 hunk 全对，offset +1211~+1228）；(a)–(f) 零需改；无 80b；AMEND 仅记账。§80 仍在「在册未落、待用户批」态。**

## 1. 勘定结论（详见 STATUS.md）

1. **立案状态**：待批（立案 2026-10-28 深夜依常态化授权入册；对照 SF-89/90/91/92 各有「用户 2026-11-02 批」commit 记录，§80 无批记录；「apply + 闸待编译窗」原文在 (f)）。
2. **归档 patch**：存在且**可贴**——k=3 节自起草（基线 9cd305ad）以来**逐字零漂移**；七次中途 commit（SF-85/casebank/masters/SF-90/SF-89/SET_EQ/SF-91b）全部推挤节外，(e) 的 hunk 不交预言兑现，la23prereq 避让条款了结。
3. **(c) 无需随 HEAD 调整**：五处改述语义在新语境不变、件名/参数列不变、证明债零新增（sorry 32→33 为注记行含词）。**新事实只落在证填期**：SF-89/91b 喂桥带 `hk3 : 3 < s.k`，k=3 不可用——记 AMEND (e′)，不改 patch。

## 2. 交付物（本目录）

| 文件 | 内容 |
|---|---|
| `STATUS.md` | 状态勘定（立案/patch/可贴性/漂移表/中途 commit 清单） |
| `PROPOSAL-80-AMEND.md` | 修订记账稿（仿 PROPOSAL-91-AMEND；(g′) 重验 + (d′) 消费面刷新 + (e′) 波 4 新事实 + (f′) 状态；**拟由编排者追加到 §80 条目末**） |
| `CONSUMERS.md` | 消费者普查（HEAD；六件零调用点；唯一代码路径 XWITCCN→UXCKFPE_p24→UXCKFPE2_p27；LA33/LKGRQUI 转递注记） |
| `Evidence.md` + `machine_check.py`/`.out` + 两份应用态文本 | 机检与 patch 重验取证 |
| 80b-*.patch | **不适用**（原 patch 可贴，未生成——诚实口径，非遗漏） |

## 3. 应用序列（交编排者；获批前主仓零动作）

1. **用户批 §80**（分级 B 立案 · 分级 A 机检判定的原裁决在 (f)；本次重验无新风险项）。
2. **原样 apply**：`git apply docs/statement-fix-proposals-patches/80-k3-builder.patch`（单文件 LA24；`git apply --check` 于 892dcf5e 已 PASS，如至应用窗 HEAD 再漂，先重跑 --check——k=3 节若无新动即仍可贴）。
3. **STATEMENT-FIX 闸**（§80 (f) 原文，原样有效）：
   `GATE_MODE=STATEMENT-FIX SF_PATCH=docs/statement-fix-proposals-patches/80-k3-builder.patch SF_ITEM=80 LANE_FILES=Kepler/Text/LocalAuto24.lean THM=IN_B_SY1_COLLINEAR_CASE_3_IS_SCS_p24 lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto24.lean IN_B_SY1_COLLINEAR_CASE_3_IS_SCS_p24`（lean/ 下）。
4. **AMEND 记账**：闸过后把 `PROPOSAL-80-AMEND.md` 追加到 §80 条目末（commit 信息记「用户批 + 闸 + 重验」三事）。
5. **波 4 CASE_3 闭体**（另窗；先导侦察三项见 §4）。

## 4. 闭体可行性预估（§80 落地后；详见 PROPOSAL-80-AMEND (e′)）

- **文体可闭，模板在树**：`XWITCCN_CASE_4_IS_SCS_p24` 装配体（LA24:2004 起 ≈50 行：紧性 + ContinuousOn×2 + 通用极小化器 `HDPLYGY_p23` + 逆扁平 + 证人装配）即 CASE_3 装配的直接文体；CASE_4/5/6 已体零债（残根仅 bodyClosed/continuousOn 两根，W8 在收）。
- **k=3 两点结构性差异**：(i) 修后体集 C2-free ⇒ 紧性初等（环带闭条件 × 距离有界条件有限交），**不取道 bodyClosed/stabAdj**，喂桥 `3 < s.k` 阻塞在紧性腿自然绕开；(ii) 载体腿走 `IS_SCS_TRI_STABLE_SYSTEM_p23`（LA23:866，s.k=3 形，体 sorry）。
- **波 4 主未知量（M 级）**：`HDPLYGY_CASE_30` 极小化器移植（la27-corridor-recon WORKORDER 翻案②：树内不存在须移植）+ tauStar 连续腿在 triStable 载体上的喂法（SF-91② 形吃 stableSystem_p23，k=3 对应件形态待勘）。
- **波尺寸**：statement 波（本 patch）= +47/−24 单文件；闭体波 = 六件链填体 + 装配 ≈ LA24 侧 +150~250 行 + LA23 侧（tri-stable 填体 + CASE_30 移植，规模=移植未知量）；对照 casebank 波（LA23 填 + LA36 核 + LA24 胶 = +1265/−62 三文件）中**通用基建（HDPLYGY_p23 / continuous_dFun / continuousOn_tauStar / B_SY1 紧性）已全部在树可复用**，CASE_3 波只付案例化增量。sorry 账面预期：LA24 −6~−7（六件 + 装配）、LA23 −1（tri-stable 若同波）。

## 5. 诚实边界

- patch 可贴性 = `git apply --check` + scratch 实应用两级实测；**修后全文件编译未跑**（纪律禁 lean），留闸窗——风险低口径承 §80 (e)（import 零改动、statement-only、k=3 节零漂移）。
- python 机检为语句级语义模型 + 文本锚定，非 Lean 内核反演；Lean 四探针承 sfc1c2draft-w1 在案未重跑。
- 「待批」判定为**证据口径**（无批记录），非对用户意图的断言；若用户早有口头批而未记账，序列第 1 步即成空步。
- 工具调用自报：**约 27 / 上限 60**；墙钟 ≪ 1h。
