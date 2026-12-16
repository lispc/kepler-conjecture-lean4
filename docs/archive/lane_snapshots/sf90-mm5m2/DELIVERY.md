# SF-90 起草车道交付（sf90-mm5m2，2026-10-28）

车道：sf90-mm5m2（SF 起草，docs-only）　基线：HEAD 67db7757（tracked 零改动 ✓）
任务：将 sweep-b24 阻断发现 F1（LA24 四件 `MM_5x_IMP_MM_5M2` 结论槽成员式 vs HOL 正本
非空式）起草为 §90 提案 + 归档 patch + 机检，供用户批。

## 交付物（本目录）

| 文件 | 内容 |
|---|---|
| `PROPOSAL-90.md` | §90 条目全文（获批后并入 `docs/statement-fix-proposals.md`；闸格式已自检） |
| `90-mm5m2-nonempty-form.patch` | 归档 patch（git a/b 仓相对双头；1 文件 8 hunk；`git apply --check` PASS @67db7757） |
| `CONSUMERS.md` | 四件名全树消费者普查 + 每处机械适配 + SF-84 patch 断装勘验 |
| `Evidence.md` | HOL 正本逐字（四件 + XWNHLMD_MM + MMS_IMP_BBS + 双拷贝核对）、仓内忠实先例、机检摘要、SF-84 勘验 |
| `bbcheck_sf90.py` / `bbcheck_sf90.log` | 机检脚本与全输出（纯 python；未触 lake/lean/.lake） |

## 一句话结论

F1 成立且**有先例立案**：§84（sf84-draft-w1，2026-10-29 判 A 核准）已就同一缺陷立案但
**未落**；其「Lean term 级消费者 = 零」的判据已被 `3e6dc15f`（LA24 masters 落地，B3 BERAK
四件带 `⟨v, MM_5x…⟩` 消费）**推翻**——84 双 patch 在当前 HEAD 文本可贴（apply-check PASS）
但**贴后四 BERAK 证明必然编译断裂**。§90 = 同案的再立案 + 升版：结论槽回归 ≠∅ 形（同 84）
+ 四消费槽机械适配（84 无）+ 机检实证（BB 集分离 witness / 60°-gap 引理 / 表紧槽，84 无）。
落地时 §84 关闭为 superseded-by-§90，`84-la24-mm-nonempty{,-stack}.patch` 退役。

## 关键事实速查

- HOL 正本：OTMTOTJ.hl:223/:337/:462/:535 结论一律 `~(MMs_v39 scs_5M2 ={})`（lean/scripts/local
  与 reference/flyspeck 双拷贝逐字同）；路线 = `Ppbtydq.XWNHLMD_MM`（Ppbtydq.hl:560-563）+
  `Nuxcoea.MMS_IMP_BBS`（Nuxcoea.hl:213）+ `BB_5Ix_IS_BB_5M2`。
- Lean HEAD：LA24:344/:358/:372/:386 四件结论 `v ∈ MMsV39 scs5M2`（加强、非 HOL 内容）；
  仓内同文件 `MM_5I3_IMP_MM_5M1`（:2192-2200，已证，同 XWNHLMD_MM 路线）与 LA29 全族
  （:575/:621/:1976 等）一律 ≠∅ 形。
- 消费者：恰 4 处 term 级 = LA24:791/:823/:855/:887（B3 `SCS_5Ix_BERAK_BY_CSTAB`，已证）；
  全树（masters/pipeline/其它）零。HOL 侧四消费（OTMTOTJ.hl:733/797/862/925）全吃非空式。
- 修复闭体路线已备：B7 kit `la24xwnhlmd_mm_p24`（HEAD LA24:2138-2143）+ 四实例
  `swb_mm_5x_5M2_p24`（sweep-b24 草案 :4155-4181 已写，dTame 5 = 0.4819 ≤ 0.616）。
- 预算：约 24 次工具调用 / 纯 python 机检。

## 应用步骤（编排者）

1. **用户批**：批 §90 立案 + §84 supersede 关系（90 取代 84 的执行件地位；84 双 patch 退役）。
2. **STATEMENT-FIX 闸**（lean/ 下；scratch 生成已验，gate 直接吃快照 patch 拷入 docs 后的路径）：
   先 `cp $S/sf90-mm5m2/90-mm5m2-nonempty-form.patch docs/statement-fix-proposals-patches/`，
   然后
   `GATE_MODE=STATEMENT-FIX SF_PATCH=docs/statement-fix-proposals-patches/90-mm5m2-nonempty-form.patch SF_ITEM=90 LANE_FILES=Kepler/Text/LocalAuto24.lean THM=MM_5I1_IMP_MM_5M2 lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto24.lean MM_5I1_IMP_MM_5M2`
   （四件体仍 sorry，rule 5 白名单放行；THM 可换 5I2/5I3/5M1 复闸三次。）
3. **提交**：闸 PASS 后 patch 落库（单一 commit：LocalAuto24.lean 8 hunk + patch 归档）。
4. **文档收尾**：§90 条目（PROPOSAL-90.md 全文）并入 `docs/statement-fix-proposals.md`；
   §84 (f) 状态段追加「superseded-by-§90」标注；`84-la24-mm-nonempty{,-stack}.patch`
   头部加退役注（保留文件）。
5. **后续（另立窗，不在本案）**：四件填体（`swb_mm_5x_5M2_p24` ×4 + `swb_bb_5x_5M2_p24`，
   sweep-b24 草案基座，B7 kit 已在 HEAD）。

Scratch：/tmp/sf90/（a/b 树、patch 原件、机检件）。主仓 tracked 零改动（已复核 git status 干净）。

