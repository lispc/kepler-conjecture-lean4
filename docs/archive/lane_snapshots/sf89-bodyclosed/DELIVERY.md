# DELIVERY — sf89-bodyclosed（SF-89 起草车道：`bodyClosed_p23` 稳定语境修复草案）

日期 2026-10-28。主仓 tracked **零改动**（HEAD 1e5477f0，`git status --porcelain` 全程干净）；scratch = `/tmp/sf89/`；全部交付在本目录。

## 一句话结论

§89 草案已成：`bodyClosed_p23`（LA23:1207）泛性陈述丢 HOL `CLOSED_SY` 稳定语境（WJSCPRO.hl:63 正本的 `stable_system` 语境 + :258 邻接条款承重点；la23-analysis 数值反例族复跑确认现陈述大概率为假）→ 修复 = 加 `(hm : 2 < m)` 与 `(hstab : ∀ i, bR i (finNext i) ≤ cstab_p4)` 两前提；消费者恰 3 处（LA24 CASE_4/5/6 装配），喂料从 `isScsV39` 合取支 11/18 机械喂出（新 private 喂桥 `stabAdj_of_isScsV39`）。**patch（a/ b/ 双头）`git apply --check` PASS；喂桥证法未经 lean 编译（车道禁令），闸上实证，退路已备。**

## 交付物（本目录）

| 文件 | 内容 |
|---|---|
| `PROPOSAL-89.md` | §89 条目全文（`## 89.` + (a)-(f) 小节；可整段并入 `docs/statement-fix-proposals.md`，供 `sed -n "/^## 89\./,/^### /p"` 与 `(a) HOL` grep 消费） |
| `89-bodyclosed-stable-hyp.patch` | 归档形 patch：LA23 陈述 + LA24 喂桥与三喂点，2 文件 5 hunk |
| `CONSUMERS.md` | 消费者普查（全树 grep 审计）+ 喂法表 + 喂桥推导路径 + 几何账 |
| `Evidence.md` | HOL 考证（file:line + 逐字）、机检输出、patch 出处、诚实边界、预算 |
| `fancheck_rerun.log` | la23-analysis `fancheck_la23ana.py` 复跑（RC=0，结论复现） |
| `stabcheck_sf89.py` / `stabcheck_sf89.log` | 稳定前提出界验证脚本与输出（族出界 + 反平行机制在 scope 内不可达） |

## 给编排者的应用步骤（用户批后）

1. **STATEMENT-FIX 闸**（喂桥编译在此实证；若闸要求 patch 先落库，先拷 patch 至 `docs/statement-fix-proposals-patches/89-bodyclosed-stable-hyp.patch`）：
   `GATE_MODE=STATEMENT-FIX SF_PATCH=docs/statement-fix-proposals-patches/89-bodyclosed-stable-hyp.patch SF_ITEM=89 THM=bodyClosed_p23 lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto23.lean bodyClosed_p23`
   - 预期：patch apply 与工作差逐行 multiset 一致；LA23+LA24 编译过（除既有 sorry 面：LA23 两件 NEEDS、LA9/LA11/LA18 链等原账不变）。
   - 若喂桥证法失手：按 CONSUMERS.md §5 把喂桥体置 `sorry` 再过闸（债 +1，标注 SF-89 继承）。
2. **逐文件闸**：`lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto24.lean XWITCCN_CASE_4_IS_SCS_p24`（CASE_5/6 同式）——确认三装配点喂料后 sorry 面不变。
3. **落库**：patch 归档 + `PROPOSAL-89.md` 条目并入 `docs/statement-fix-proposals.md`（§89；编号已核：现最大 §87，§88 已预留他用途）。
4. 债面记账：`bodyClosed_p23` 仍 sorry（陈述修后 NEEDS 不变）；CASE_4/5/6 债面仍 = {bodyClosed_p23, continuousOn_tauFun_p23}（att3 口径）。

## 诚实边界

- 「现陈述大概率为假」为数值级判定（家族部分；极限点违 fan6 是两行 Lean 论证）——反例未 Lean 形式化。
- 喂桥 `stabAdj_of_isScsV39` 与三喂点改动**静态推演**，无编译实证（车道禁 lake/lean/.lake）；闸为编译权威，退路（喂桥体 sorry）已写入条目 (e)。
- `bodyClosed_p23` 修复后仍为 sorry——本车道只修陈述，不闭证明；闭件根（HOL CLOSED_SY sequential-lims 穿 CONDITION2）与 LA9/LA11 风扇结构章同根（条目 (e)），建议与 `continuousOn_tauFun_p23` 同批攻坚。
- 主干 `docs/` 未动；正式落库（proposals.md / patches/）由编排者执行。

## 预算

约 29 次工具调用（≤70），纯文本 + python 机检；未触 lake、未触 `lean/.lake/`、未跑 Lean、主仓零改动。
