# DELIVERY — sf91-taufun（SF-91 起草车道：`continuousOn_tauFun_p23` 稳定语境修复草案）

日期 2026-10-28。主仓 tracked **零改动**（HEAD 65e8e270，`git status --porcelain` 全程干净）；scratch = `/tmp/sf91/`；全部交付在本目录。

## 一句话结论

§91 草案已成：`continuousOn_tauFun_p23`（LA23:1180，叶 sorry）泛性陈述严格强于 HOL 载体 `CONTINUOUS_ON_TAU_FUN`（HDPLYGY.hl:1771-1802 的 `!s:stable_sy` 全 stable 语境；且 Lean 量程含 m≤2 未验证区）→ 修复 = 加 `(hm : 2 < m)`、`(h2 : ∀ i j : Fin m, i ≠ j → 2 ≤ aR i j)`、`(hstab : ∀ i, bR i (finNext i) ≤ cstab_p4)` 三前提（结论面逐字不动）。**极小性裁定（recon 待裁项已回）**：真极小 = {hm, h2}；hstab 被 HOL 连续性证明显式丢弃（TECOXBM.hl:252），按推荐案①保留以与 §89 kit 对齐、并为证明波兜底（两案全文见 PROPOSAL-91 (a)）。消费者恰 3 处（LA24:1500/1659/1816 CASE_4/5/6），喂料 = norm_num + 新喂桥 `age2_of_isScsV39`（isScsV39 `hage2` 合取支 LA1:377 的 `% k` 代表元平移）+ 在库 `stabAdj_of_isScsV39`。**patch（a/ b/ 双头，2 文件 5 hunk）`git apply --check` PASS；机检 8 组 PASS（%k 代表元对齐全枚举 + HOL 条款取用文本证据）；喂桥证法未经 lean 编译（车道禁令），闸为权威，退路已备。**

## 交付物（本目录）

| 文件 | 内容 |
|---|---|
| `PROPOSAL-91.md` | §91 条目全文（`## 91.` + (a)-(f) 小节；可整段并入 `docs/statement-fix-proposals.md`，`sed -n "/^## 91\./,/^### /p"` 与 `(a) HOL` grep 已验可消费） |
| `91-taufun-stable-hyp.patch` | 归档形 patch：LA23 陈述（docstring + 签名）+ LA24 喂桥与三喂点，2 文件 5 hunk，`git apply --check` PASS |
| `CONSUMERS.md` | 消费者普查（全树 grep 审计）+ 喂法表 + age2 喂桥逐字/推导路径 + SF-89 教训核对单 + 退路 |
| `Evidence.md` | HOL 考证（file:line + 逐字 + 条款取用点表）、极小性裁定、机检输出、patch 出处、诚实边界、预算 |
| `taucheck_sf91.py` / `taucheck_sf91.log` | 机检脚本与输出（8 组 PASS，RC=0） |
| `patcher.py` | patch 生成脚本（五次逐字替换，每次 assert count==1） |

## 给编排者的应用步骤（用户批后）

1. **用户批**：含 PROPOSAL-91 (a) 极小性两案裁定（默认案①三条款；改判案②需重生成 patch，通路已核）。
2. **STATEMENT-FIX 闸 LA23**（age2 桥编译在此实证；若闸要求 patch 先落库，先拷 patch 至 `docs/statement-fix-proposals-patches/91-taufun-stable-hyp.patch`）：
   `GATE_MODE=STATEMENT-FIX SF_PATCH=docs/statement-fix-proposals-patches/91-taufun-stable-hyp.patch SF_ITEM=91 THM=continuousOn_tauFun_p23 lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto23.lean continuousOn_tauFun_p23`
   - 预期：patch apply 与工作差逐行 multiset 一致；LA23 编译过（除既有 sorry 面：`continuousOn_tauFun_p23`/`bodyClosed_p23` 两件 NEEDS 原账不变，账面 sorry 数不变——陈述强化方向）。
   - 若 age2 桥证法失手：按 CONSUMERS.md §5 把桥体置 `sorry` 再过闸（债 +1，标注 SF-91 继承）；或按 PROPOSAL-91 (a) 案②改全载体前提。
3. **LA24 逐文件闸**：`lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto24.lean XWITCCN_CASE_4_IS_SCS_p24`（CASE_5/6 同式）——确认三喂点后 sorry 面不变。
4. **落库**：patch 归档 + `PROPOSAL-91.md` 条目并入 `docs/statement-fix-proposals.md`（§91；编号已核：现最大 §90，§88 已预留他用途）。
5. **债面记账**：`continuousOn_tauFun_p23` 仍 sorry（陈述修后 NEEDS 不变）；CASE_4/5/6 债面仍 = {bodyClosed_p23, continuousOn_tauFun_p23}（probe pA 口径）；后续按 fanchain-recon WORKORDER W1-W8 波闭证明（W8 终点件按稳定形式 discharge）。

## 诚实边界

- 极小性裁定为**文本级论证**（条款取用点行号 + cstab 零出现机检），未做逐条款消去形式实验；hstab 的保留/去除是用户批的裁定点（案①/真极小两可，案②全载体备选）。
- age2 喂桥与三喂点改动**静态推演**，无编译实证（车道禁 lake/lean/.lake）；闸为编译权威，退路（桥体 sorry）已写入条目 (e) 与 CONSUMERS §5。
- `continuousOn_tauFun_p23` 修复后仍为 sorry——本车道只修陈述；闭证明与 LA9/LA11 fan-连续链同批攻坚（WORKORDER 波次，勿零头派发）。
- 主干 `docs/` 未动；正式落库（proposals.md / patches/）由编排者执行。

## 预算

约 22 次工具调用（≤70），纯文本 + python 机检（stdlib）；未触 lake、未触 `lean/.lake/`、未跑 Lean、主仓零改动。
