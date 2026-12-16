# DELIVERY.md — housekeeping-w1（PICK-3 清仓，一个 patch 五件）

- 车道：housekeeping-w1；基线 HEAD = `f2854e975`（2026-11-17）。
- 交付：`patch.diff`（单 patch，双侧 `a/… b/…` 仓相对，5 文件 92+/8−）。
- 主仓状态：**已还原至 HEAD（tracked 零改动）**——按 §0 硬约束「主仓 tracked 零改动」
  与 §5 流程（编排者 `git apply --check` 后应用）；还原前已
  `git apply --check` 本 patch 实测 PASS。改后成品文件另存 `b/` 目录备查。
- 验收细节与全部 rg 读数：见 `EVIDENCE.md`；编译日志 `logs/*.before|after.log`。

## 五件逐条

### 1. betaBumpLb SF 记档 → `docs/statement-fix-proposals.md` 新增 §110（文件 6940 → 7017 行，只追加）

- 考古：发现源 = `nli-triage-w1` AUDIT.md A-4 / DELIVERY.md #4（pq 续1152 ④
  SUSPECT-2；nli-campaign.md §1.1）。HOL 正本实读：`ineq.hl:459-468/475/495-499`
  模板字面 `&m *beta_bump_lb` ⇒ Lean（PA21:850-862）转录逐字忠实非误植；
  `ineq.hl:821-823` 变更史注记点名 `(0,1,0,0)` 上该形 false，2010-06-23 →
  `beta_bumpA_y`、2010-09-23 → `beta_bump_force_y`（**勘误**：AUDIT 引 :450-452，
  实为 :821-823）。16 实例仅 `(0,1,0,0)`（= 锥内 `nliRestZTGIJCF4_0_1_0_0`）m=1。
- 结构：标题/分级 **B**（转录忠实 · 数值真 · 保真记账级）+ (a) 现状陈述（PA21:850-862
  逐字引 + IneqClosureDefs:493）/(b) HOL 对照（含张力记录：HOL 注记称 false vs
  nli-triage 数值 +0.0274 真，未复核，故立案不 apply）/(c) 修法两案（默认 = 不修陈述、
  证书按 Lean 现形发射；备选 = 换 `betaBumpForceY` 另行立项）/(d) 保真影响/
  (e) patch 要点（记档件暂无）/(f) 状态 = **立案待审**（2026-11-17）。

### 2a. `lean/Kepler/NliBanks17.lean` :13-15（+2 行）

- 改前：`(PA21 p21k_gamma4fgcy_div_sqrtdelta) is private and consumes the
  **unproved** Euler anchor p21k_euler_anchor.`
- 改后：`consumes the Euler anchor p21k_euler_anchor (**unproved at lane time**;
  since proved in-tree: p21k_euler_anchor_true, PA21:11558, landed ac1efea1a,
  Euler W5).`
- 依据：`git log -S "theorem p21k_euler_anchor_true"` 唯一命中 `ac1efea1a`
  （2026-10-25 Euler W5 终波；工单提示的 `1b401275` 实为 ZTG 文件新增 commit，
  非锚落库点——已核 `git show` 两 commit）。

### 2b. `lean/Kepler/NliBanksZTGIJCF4Route.lean` :51-54（+2 行；工单路径勘误见下）

- **工单给的 `lean/Kepler/Text/ZTGIJCF4Route.lean` 不存在**；实际文件 =
  `lean/Kepler/NliBanksZTGIJCF4Route.lean`（`git log --follow` 仅
  `1b4012757` Add 一条），同款过时注记在文件头块注 :51-53，按同款改法处理。
- 改前：`consumes the unproved p21k_euler_anchor (recorded in Kepler/NliBanks17.lean).`
- 改后：`consumes the p21k_euler_anchor (recorded in Kepler/NliBanks17.lean;
  unproved at lane time, since proved in-tree: p21k_euler_anchor_true,
  PA21:11558, landed ac1efea1a).`

### 2c. `lean/Kepler/Text/PackingAuto25.lean` :12029-12032（3 行 → 4 行）

- 改前：`/-! ## 编译窗预估 … 真证行 : sorry 行 = 233 : 2（两处 sorry：ztg4_ALT 本体 +
  gamma4fgcy_sym23P25；前者是唯一实质债）。fix 循环预估：…`
- 改后：块标题加「（历史记录；housekeeping-w1 2026-11-17 记：下列两处欠证均已
  真证收口——sym23 = :12461、ztg4_ALT = Part B4 :13537——本文件当前零欠证行）」；
  原计数行改写为「预估时点：真证行 : 欠证行 = 233 : 2 …」；预估正文原文照录。
- 依据：`rg "^\s*sorry\s*$"` 零命中；sym23/ztg4_ALT 两处均实装体；
  直编欠证警告 0（改前后同）。

### 2d. `lean/Kepler/Assembly.lean` :1893-1897 docstring（4 行 → 6 行）

- 改前：`资产状态：**真缺口（语句级）**——…ox3q1hP25（PackingAuto25.lean:89）本体即
  sorry 型 opaque def（原注 NEEDS: exact Oxl_def.hl body）。-- NEEDS: ①Oxl_def.hl
  本体移植（P6-B 保真审补录）；②与注册表侧骨架 nliOx3q1hIds 的定义级桥…`
- 改后：`资产状态：陈述层已定形——ox3q1hP25（PackingAuto25.lean:94）已于 DEF-FIX
  b85eaade（2026-11-06）显式化为 230 条非线性不等式合取…；本骨架 nliOx3q1h 的
  占位主体是**纯证书债**（230 条逐条，无语句级缺口）。-- NEEDS: ①230 条逐条证书接线；②…`
- `theorem nliOx3q1h : ox3q1hP25 := sorry` 一字未动。
- 依据：`git show b85eaade`（DEF-FIX 落库 commit 全文）+ PA25:86-94 docstring。

### 3. 验收（口径 = §0/§1.3；亲测读数）

- 4 个 `.lean` 整文件直编：rc=0 ×4（改后）；`: error` 0 ×4；
  欠证警告计数改前=改后：0 / 0 / 0 / **58**；全部警告多重集归一化后四文件
  **IDENTICAL**（仅行号 +1/+2 平移）。real：10 s / 4.7 s / 66 s / 44 s。
- comment-depth 改前=改后：13/13、30/30、396/396、370/370；新增行禁词 0 命中。
- `git diff --stat` 恰 5 文件（4 lean + 1 md）。

## 编排者收尾清单

1. `git apply --check patch.diff`（本车道还原前实测 PASS）→ apply →
   模块 build + 岛协议按 §4/§5（本 patch 纯注释级 + md 追加，零新增声明）。
2. `auto_gate.sh` 对 SF md 的路径读取（:83 按 `^## N.` 切节）→ 新增 §110 不影响
   既有节序（追加在 §109 之后，最大号递增）。
3. pq：§1 在飞除名 housekeeping-w1 + §8 一条日志；PICK-3（betaBumpLb SF 记档）
   关账，`get_main_nonlinear` 109 vs 108 对表另一件不在本车道范围。
4. 范围外报备：`PackingAuto25.lean:595` 文件头「剩余裸欠证 = 86」同为历史口径
   （现零），建议下次 housekeeping 清。
