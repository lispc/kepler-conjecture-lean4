# DELIVERY — sf92-csys（SF-92 起草车道：LA4 `constraintSystem_p4` 周期条款限域草案）

日期 2026-11-02。主仓 tracked **零改动**（机检与 patch 基线 HEAD c51f4c76；发车单 b6b62ace 已被
并行车道 56ce4223/14792127/c51f4c76 推进，行号以 c51f4c76 为准）；scratch = `/tmp/sf92/`；
全部交付在本目录。**纯文本/脚本车道：未触任何 .lean（主仓）、未跑 lake/lean、未触 `.lake/`。**

## 一句话结论

§92 草案已成：`constraintSystem_p4`（LA4:886）周期条款（:890）全域 `∀ i j,` × LA11 `liftAB_p11`
（:1455）出界补零 lift ⟹ LA11 六条 `hss` 客户**全部空洞真**（W1「已证」的
`PROPERTIES_OF_FAN_IN_B_SY_p11` :1502 在列；W2 vac.lean 机检 RC=0 留档）——**诚实纠正**：HOL
正本 dih2k.hl:57 周期条款同为全域（工单「限在 s 内」口径有误），缺陷在 def×lift 组合可满足性、
非量词转录。修复 = 周期条款限域 `∀ i ∈ s, ∀ j ∈ s`（与 :898 条款 2 同式）+ docstring 偏差注记，
**1 文件 1 hunk +5/−2，六条冻结签名零文本变更，消费者适配 = 空**（W1 证明体零 `hss.1` 投影，
机检 C6 实证仍过）。patch `git apply --check` PASS；纯 python 机检 8 组 PASS（修前不可满足复现 +
修后 witness 可满足 + 静态证明影响 + 普查）；方法学附录「前提可满足性机检」三级配方已入
Evidence §4 供 FIDELITY 审计采纳。案②（周期 lift，保全域逐字）备选在册，默认案①，用户批裁定。

## 交付物（本目录）

| 文件 | 内容 |
|---|---|
| `PROPOSAL-92.md` | §92 条目全文（`## 92.` + (a)-(f) 小节；可整段并入 `docs/statement-fix-proposals.md`，`sed -n "/^## 92\./,/^### /p"` 与 `(a) HOL` grep 可消费——格式自验见 §步5） |
| `92-csys-periodicity-domain.patch` | 归档形 patch：LA4 周期条款限域 + docstring 注记，1 文件 1 hunk（+5/−2），git 双头 a/ b/ 仓相对路径，`git apply --check` PASS |
| `CONSUMERS.md` | 消费者普查（def 面 2 代码处 + 2 注释处；hss 面 6 签名；下游零 term 消费者；平行变体 p9/p18/p23 不修的判定；vac 探针/LA9 注释的诚实清单） |
| `Evidence.md` | HOL 考证（含工单口径纠正）、空洞裁决引用与 python 复现、机检实录、**方法学附录（前提可满足性机检配方）**、诚实边界、预算 |
| `csyscheck_sf92.py` / `csyscheck_sf92.log` | 机检脚本与输出（C1-C8 全 PASS，RC=0） |
| `patcher_sf92.py` | patch 生成脚本（两次逐字替换各 assert count==1，git diff --no-index + apply --check） |

## 给编排者的应用步骤（用户批后）

1. **用户批**：含 PROPOSAL-92 (c) 案①（限域，默认）/案②（周期 lift）裁定；改判案②需重出
   patch（LA4 不动，改 LA11:1455 def 体 + W1 `hab` 步两行 + :1451-1454 docstring，通路已核）。
2. **STATEMENT-FIX 闸 LA4**：
   `GATE_MODE=STATEMENT-FIX SF_PATCH=docs/statement-fix-proposals-patches/92-csys-periodicity-domain.patch SF_ITEM=92 THM=constraintSystem_p4 lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto4.lean constraintSystem_p4`
   - 预期：patch apply 过；LA4 编译过（纯 Prop def 5 行，无逐出风险）；LA4 直接 importer 12 文件
     级联重建（标准闸承担）。
3. **LA11 逐文件闸（六客户编译面）**：
   `lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto11.lean PROPERTIES_OF_FAN_IN_B_SY_p11`（TECOXBM_p11 同式）
   - 预期：W1 证明体（只用 `hss.2.1`，零 `hss.1` 投影）与 TECOXBM_p11 透传体逐字不动仍过；
     sorry 面 6 根不变（四巨人 + 既有账）；`#print axioms PROPERTIES_OF_FAN_IN_B_SY_p11` 仍标准三。
4. **落库**：patch 拷至 `docs/statement-fix-proposals-patches/92-csys-periodicity-domain.patch` +
   `PROPOSAL-92.md` 条目并入 `docs/statement-fix-proposals.md`（§92；编号已核：现最大 §91 :5452）。
5. **账面与勘误记账**：① `PROPERTIES_OF_FAN_IN_B_SY_p11` 由「已证（空洞）」改记「已证（前提
   可满足，witness 见机检 C4）」，SORRIED 账面不变；② FIDELITY §C 的 PROPERTIES「FAITHFUL」行
   按本案勘误为「陈述逐字、组合空洞（SF-92 修）」；③ priority-queue 续185「HOL 周期条款限索引
   集内」句由 §92 在册勘误；④ W8 若需吃 S1，其喂料面 = stable 条款 2 + B_SY1 条件（周期条款
   修后对 lift 组合惰性），或走 ℕ 侧 `fw2_aper`——纪律见 PROPOSAL (d) 末段。
6. **可选清理**（非本 patch）：LA9:694「universal period clause」fw2 注记过时，随下一 LA9 波顺手改。

## 诚实边界

- 本车道未跑 Lean/lake：修后编译（含级联）由闸实证；vac.lean RC=0 与 W1 标准三为 W2/W1 留档
  引用（工单禁令），本案以纯 python 复现其导出链（C3）并静态证明修后失效（C5/C6）。
- 修后 Lean 周期条款弱于 HOL :57 全域形（universal ⟹ restricted 不反过）——「条款逐字」换
  「前提可满足」的裁定，docstring 注记 + PROPOSAL (e) 双披露；残余偏差与 §89/§91 同类已裁惯例。
- 平行变体 p9/p18/p23 同款全域条款**未修**（客户吃裸表，可满足，出题面）——已在 CONSUMERS §4
  记录其与本案的耦合条件（merge 时连带）。
- 主干 `docs/`、`lean/` 未动；正式落库由编排者执行。

## 预算

约 20 次工具调用（≤60）/ 墙钟 ≈ 25 分钟（≤1h）；纯文本 + python stdlib；主仓 tracked 零改动
（收尾 `git status --porcelain` 复核见下）。
