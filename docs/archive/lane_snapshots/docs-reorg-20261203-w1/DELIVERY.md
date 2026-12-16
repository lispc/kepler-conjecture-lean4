# DELIVERY — docs-reorg-20261203-w1（文档重组实施）

- **基线**：`d9d91c23c`（主仓 HEAD；= 原 `51684747f` + 编排者 2026-12-03 中途提交的 pq §1
  `ox-d4-envelope-scout-w1` 派发行。首轮基于 `51684747f`，二审时发现该并发提交，
  已把新行并入 §1 在飞表并以新 HEAD 重钉 patch）
- **产物**：`patch.diff`（29 文件，+6,333/−6,117，sha256 `947edb7c…`；
  与 `git diff d9d91c23c` 逐字节等价（mod index 行）；`git apply --check` 于主仓 PASS，主仓零改动）
- **范围**：用户已确认的文档重组方案 A–D；零 Lean 语义改动（唯一 `.lean` 触碰 =
  `LocalAuto7.lean` 一行注释路径）；零陈述/定义改动；未 commit/push。

## A. 入口与 priority-queue 瘦身

### A1 入口三件
- `README.md` / `README.zh.md`：
  - 仓库结构行工具链改为「默认 v4.32.2；4.36 世界存档于 `.lake-436/`」；
  - 状态节重写：删除 2026-11-27「默认 4.36」横幅与 2026-12-02 动态数字更新块
    （SORRIED 链、48/47/443/370 等手工副本全部移除），保留 585 冻结基线、
    终局标准、定性 Phase 表；新增「现役债务计数唯一出处 = pq 文件头与 §1」指针；
  - 工具链 blockquote 改为 2026-12-01 裁决口径（`.lake` = 4.32 池，`.lake-436` 存档）。
- `docs/README.md`：全文重写为四节结构（见 D）；只突出最新 handoff
  （`handoff-2026-12-01.md`），9 份旧 handoff 归入 §4 历史区；动态数字副本删除。

### A2 Makefile
- 仅注释与 echo 帮助串：默认工具链 2026-11-27/4.36/868 → 2026-12-01/4.32.2/885；
  考古入口与 AxiomAudit 注释去掉「4.36 默认」旧口径。**零 target/行为改动**
  （`git diff Makefile` 只有 `#` 注释行与 `@echo` 文案）。

### A3 priority-queue.md（2,331 → 350 行）
- 文件头实时指标、§0–§8 结构全部保留；未为行数删除任何约束/用户裁决。
- **§1**：只留 14 条真实在飞/未收线行（3 条 12-03 在飞 + taylor-cert 总工单 +
  3 条排队/可发 + 2 条「低优先级仅记录」+ 5 条 11 月底在飞/已恢复行）。
  完成/暂停/旧已完成行 **241 行**按月份机械迁至
  `docs/history/lanes-2026-11.md`（140 行）与 `docs/history/lanes-2026-12.md`（101 行），
  原文逐字、同序，仅加头部；发车+收线成对行同月相邻保留。
- **「最近完成」重复区**：整节从 pq 删除，其行一并迁入上述月份文件。
- **§8**：只留最近 20 条；其余 **438 条**按原顺序、原文机械迁至
  `docs/history/changelog-archive-4.md`（仅加头部，体例同 archive-3）。
- `history/lanes-landed.md` 未动（已停更，新月份文件头部注明）。

### A4 AGENTS.md
- 仅 §6.1 账本层一处：移除 `docs/hf-proof-map.md`，加一行归档注记。
  硬规则、验收口径、§1 数字链零改动。

## B. hf-proof-map 退役归档

- `git mv docs/hf-proof-map.md docs/archive/lane-archives/hf-proof-map.md`
  （sha256 逐字节同：`cd165f7f…`）；与既有 `hf-proof-map-EVIDENCE.md` 同目录。
- 原路径留 17 行 ARCHIVED 跳转页，链接归档全文、architecture、statement-fidelity、
  trust-base、priority-queue。
- `docs/statement-fidelity.md` 新增「定理范围说明（2026-12-03）」：根定理与
  Flyspeck 都只证密度上界；FCC/HCP 取等与常数最优性不在当前陈述中，不是证明债。
- `docs/architecture.md` 新增「书版叙事与形式化结构的稳定差异（2026-12-03）」：
  星=扇+hypermap；得分界 `4π−20sol0<tgt` 非 8pt；19,715 图统一走 LP/非线性排除；
  Voronoi 正确形 `vol Ω+A≥√32`；585 native ↔ HOL 对照只链接 trust-base.md。
- 引用更新：`docs/priority-queue.md` 核心阅读 → architecture + nli-campaign；
  `docs/module-map.md` 进度指针 → pq；`docs/README.md` 移入归档索引；
  `docs/archive/lane-archives/README.md` 登记；`lean/Kepler/Text/LocalAuto7.lean:4277`
  注释改归档路径（comment-only）。
- 旧 handoff / 历史日志中的 `docs/hf-proof-map.md` 引用**不回改**，由原路径 stub 兼容。

## C. nli-campaign 当前化

- 原文（3,217 行）原样保存为 `docs/history/nli-campaign-2026-12-03-pre-reorg.md`
  （仅加 4 行出处头部；去头后 sha256 与原文同：`8d9d44d2…`）。
- `docs/nli-campaign.md` 重写为 118 行 LIVE 导航：族级路线表（Ox/T11/rest·Tsk/LP·Kc）、
  已验证负结果/不要重复路线、公共工具（packed/TaylorCert/AlignKit/NLI6 kit/LP 资产/
  义务图）、下一道闸、证据索引（commit 链/快照/机读 TSV）、旧章节→历史文件映射表。
  实时数字一律「见 pq」，未手抄；未新建 `docs/nli/*.md`。

## D. 元数据与导航

- `docs/README.md` 四节：1 当前状态与下一步 / 2 数学路线与技术设计 /
  3 验收工具与复现 / 4 机读数据、历史与归档；维护规则第 1 条补 archive-4 窗口。
- 14 个主要 LIVE 文档文件头加统一标识（简洁 blockquote 一行）：
  CANONICAL = priority-queue / trust-base / statement-fidelity / hol-parity-gate；
  LIVE = nli-campaign / architecture / taylor-cert-layer / tools / compile-speed /
  nli-hol-upgrade / pitfall-register；SNAPSHOT = module-map / MIGRATION-436 /
  handoff-2026-12-01 / wt1-campaign；GENERATED+叙事 = e2e-reachability-map。
  未给历史/归档文件批量加头。

## 明确未做（按方案）

- 未拆 `statement-fix-proposals.md`（也未给它加头——该文件被 `auto_gate.sh:83`
  按路径+`^## N.` 消费，保守不动）；未批量移动 TSV；未改 archive/history 原文；
  未改 SF/DEF-FIX；未批量改 handoff；零证明/代码重构；未新建其他总览文档。

## 判断点（方案授权范围内的取舍）

1. **§1 保留行**：状态为「在飞/已发/排队/可发/已恢复/低优先级仅记录」的行保留；
   状态为「完成/暂停/收线」的行迁出（含 `lp-dat-fleet-w1`、`fhb-hybrid-full-w1`
   两条用户令暂停行——方案明文「暂停」迁出；恢复时按表头约定在 §1 重新登记）。
   5 条 2026-11 月底的「在飞」行（`nli-436-nontsk-migrate-w1`、`lean436-census-w1`
   D/Tsk、`lean436-precompile-w1` Phase 2、`tsk-l23-rung2048-w1`、
   `rest37-asset-sweep-w1`）按行内状态保留，是否仍真实在飞请编排者核对。
2. **「最近完成」区**：方案称「删除重复区」；为遵守「历史只搬不删」，其行未销毁，
   全部并入月份文件。
3. **Makefile echo 文案**：两处 `@echo` 帮助串中的旧闭包数（868）与「4.36 下验收」
   措辞随注释一并修正（行为不变：仍 exit 1 / 同一 lake build 行）。
4. **链接检查**：迁移入 `history/`、`archive/` 的文件内部旧相对链接按仓库惯例
   不回溯修复；当前文档（50 个）185 条相对链接全部有效（2 条报告项为
   `statement-fix-proposals.md` 行内代码 `` `f^[k](t+k)` `` 的正则误报，pre-existing）。

## 验证（详见 Evidence.md 与 logs/）

| 检查 | 结果 |
|---|---|
| 相对链接（50 个当前文档，185 条） | 0 真实断链（2 条 pre-existing 误报） |
| `python3 scripts/nli_debt_atlas.py --check` | PASS（365+3=368，496=324+172） |
| `python3.14 scripts/check_acceptance_targets.py` | PASS（22/22；系统 python3=3.9 需 3.11+，pre-existing 环境约束） |
| `python3.14 scripts/sorry_census.py --check --no-tsv` | FAIL，但干净主仓 HEAD 同 4 条 FAIL 逐字相同 ⇒ pre-existing pin 漂移，非本次改动引入 |
| `git diff --cached --check` | OK |
| 主仓 `git apply --check patch.diff` @ `51684747f` | PASS；主仓 `git status` 干净 |
| 归档保真 | hf-proof-map 移动 sha256 同；nli-campaign 历史副本去头 sha256 同 |

## 遗留/建议

- `sorry_census` pin 漂移（repo-token 43405≠43421 等 4 条）为 pre-existing，
  建议编排者另立工单核对口径后改 pin（脚本自身亦如此要求）。
- pq §1 保留的 5 条 11 月底「在飞」行需编排者按 wire/进程事实复核。
- 落库后 `docs/priority-queue.md` §8 应追加一条本次重组日志（编排者职责，
  本车道未代写，避免与落库 commit 号脱节）。


---

## 二审修正（round 2，2026-12-03）

按复核意见逐项修正，未扩展范围、未改历史原文：

1. **pq §0 去动态计数**：M1b/M3 行改为定性状态 + 指回文件头（不再复制 443/442/398 等
   旧计数）；§0.1 hNL 条的「443 = …」明确降级为**历史口径备查（非现役值）**；
   §2.3 删除已闭合的 `nliTskIYOUOBFsharpv2` 排队行（闭合已在本轮账本/文件头记录，
   未另造历史行）。
2. **§1 五条旧「在飞」移出 LIVE**：`rest37-asset-sweep-w1`、
   `nli-436-nontsk-migrate-w1`、`tsk-l23-rung2048-w1`、`lean436-census-w1`（D/Tsk 全量）、
   `lean436-precompile-w1`（Phase 2）原行迁入 `docs/history/lanes-2026-11.md` 表尾，
   逐行以「〔2026-12-03 二审〕按事实复核移出 LIVE」标注依据（收线/暂缓/被
   `f4b39ce9c` halfatn4 路线取代/停在 11-27 无执行证据），**未改写原判词、
   未伪造完成结论**；文件头部加二审增补说明。§1 现 10 行 = 当前真实在飞
   （含并发新增的 `ox-d4-envelope-scout-w1`）+ 排队/可发 + 两条仅记录项。
3. **`5550839403` 出队**：pq §1 `t11-batchb-quickwin-w1` 行改为 cayleytr +
   `4680581274_2x` 两条，注明 `5550839403` 已真证落库 `2fb9a8426` 并链接
   `history/lanes-2026-12.md`；`docs/nli-campaign.md` T11 行「下一道闸」同步改为
   cayleytr + `4680581274_2x` 并注明已闭记录。
4. **mono 表述收窄**（nli-campaign §2 通用条）：改为「HOL azure `try_mono` 未实现
   ⇒ HOL mono 不是可复刻资产，不能当立项依据；局部单调 / MVT / corner-collapse
   （`mvt-collapse-checker-w1`、T11 `2_2_2` 3.2× 局部收益）可逐案单独评估，
   不作全局禁用」。
5. **sol0 括注勘误**（architecture.md）：删去错误的「正二十面体立体角」，改为
   「与正四面体几何相关的立体角常数」。
6. **docs/README.md SF 行**：删去动态行数（「正文 6,121 行」），改为「体量大、
   拆分延后；行数不在此登记」。

### 并发基线事件

二审施工期间编排者向主仓 pq §1 派发 `ox-d4-envelope-scout-w1`（先未提交、随后提交为
`d9d91c23c`）。处置：把该在飞行并入本 patch 的 §1（保持编排者行文本逐字不变，
置于表首），patch 重钉到新 HEAD；最终 `patch.diff ≡ git diff d9d91c23c`
（mod index 行），对干净主仓 `git apply --check` PASS。若落库前主仓 pq 再有并发
改动，需同样重钉。

### 二审复验

- 链接：186 条 / 0 真实断链（同 2 条 pre-existing 误报）；atlas `--check` PASS；
  acceptance PASS 22/22；`git diff --cached d9d91c23c --check` OK；
  主仓 `git apply --check` PASS @ `d9d91c23c`（干净树，status 0 行）。
- `sorry_census` 未重跑：本轮零 lean 源改动（census 输入不变），round 1 的
  pre-existing FAIL 结论原样适用。


---

## 编排者应用与最终复核（2026-12-03）

- patch 已应用到主仓 `d9d91c23c` 工作树，未 commit / push。新增 5 个历史/归档文件已 `git add -N`，最终 `patch.diff` 已按当前完整 diff 重生成并反向 `apply --check` PASS；sha256 `763ab676…`。
- 应用时另修正两个 README 的 LP 定性表述：43,078 条终端记录已登记、checker 已证；剩余证书灌装债见 pq，避免误读为全部证书已核完。最终 patch 包含这两处补正。
- 主仓复验：`nli_debt_atlas.py --check` PASS（365+3=368、496=324+172）；`check_acceptance_targets.py` PASS（22/22）；186 条当前文档相对链接无真实断链（排除 SF 两处已确认 `t+k` 正则误报）；`git diff --check` PASS。
- `sorry_census.py --check --no-tsv` 仍 FAIL，4 类失败与干净基线相同（token pin、stale 仪器清单、Assembly 新债名单），属于 pre-existing 口径漂移，本次未修。
- 最终规模：29 文件；pq 349 行、§8 恰 20 条；nli-campaign 111 行；hf-proof-map 原路径 16 行 ARCHIVED 跳转页。
