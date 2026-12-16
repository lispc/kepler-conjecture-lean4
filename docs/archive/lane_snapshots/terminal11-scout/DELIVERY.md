# DELIVERY — terminal11-scout

- 基线 `4b2ca54`；主仓 tracked 零写入；零构建零锁零发射。
- 交付物（本目录）：`terminal11-inventory.tsv`（109 行）、`terminal11-scout.md`、
  本文件、中间工件 `records_109.json`（逐条盒/本体/序）、`extract_109.py`/`gen_tsv.py`、
  `id_hits.json`/`id_fams.json`/`prep_coverage.json`、`PROGRESS.md`。

## 清单

109/109 **对上**：用项目重建器 `gen_idlists.py` 重组 `!Ineq.ineqs`，按 Main_estimate
标记过滤得 109 条，与 `IdLists.lean:369-478` 逐条同序一致。构成 =
main_estimate_ineq.hl 104（含 :949-963 make_hex_ear 循环族 35 条 `7550003505 i j k`）
+ ineq.hl 5。逐条盒/本体/HOL 源行/验证 tags/Lean 重合度/处置路线见
`terminal11-inventory.tsv`。

## 重合度分布（一行）

已在 Lean 真证 0 / 证书在库待粘合 20（原形 1 + prep 形 19，全部零 sorry 零桥）/
farm 可发射 89（直发 54 + hex 模板族 35；109/109 在 prep.hl 有准备形、函数词汇
闭包清洁）/ 经 prep 降维路线 2（cayleyR 10 变元、cayleytr 9 变元）/ 需手写 0 /
需逐条陈述修正 0。

## 总量结论

机器 ≈500-700 机器时（89 个新证书发射+段建，20 个已付），人工 ≈3-6 人周；
分四波 T1-T4 接 nli farm 同一 runbook/GlueTemplate/闸序，M0 前只做 T0
（1-2 天：4717061266 粘合首例 + LA1 def 的 109 合取展开落库，数据已齐）。

## 三条关键发现

1. **聚合机制=数据不是证明**：terminal.hl:26-44 `get_main_nonlinear` 按
   Main_estimate 标记过滤 Ineq 数据库取合取、按 ID 取支消费
   （`get_main_nonlinear "<idv>"`）；与 nli farm 证书输出盒形同构——
   Lean 侧全部 109 条的"证明住处"就是发射器输入，`records_109.json` 已给出
   逐字搬运数据。
2. **接口双锚缺口**：CUXVZOZ/CJBDXXN 的几何体已真证（LA21 p21 双子）、
   discharged 桥已架（LocalConcl:1026/:1056），但桥吃两支 sorry 锚——
   `mnt11_anchor`（= terminal_v11）与 `p21_anchor`（= LA21 "∀y 盒"骨架壳），
   两形态间无桥（LA1/LA18/LA21 三胞胎待合并）；terminal_v11 证成只自动关掉
   第一支，第二支需照 HOL OWZLKVY0/EAR_DELTA_X4 的按需取支模式补一支小桥。
   触锥判定：经边紧 `dist=2` 间接触锥（contravening pair 收尾件）；
   lp_main_estimate（LA16:516 已真证的 `terminal_v11 → lp_main_estimate`）
   只通 M1 账面。
3. **20 条证书已睡在库里没人接线**：`Interval/Cases/` 已有 C4717061266
   （原形，盒=原盒）+ 19 条 prep 形证书（含 cayleytr0），全库唯一
   证书→查表接线样板 3397113841 却是 lp_ineqs 的——terminal 109 的接线数
   为 0；T0/T1 两波是纯增量活，不碰任何未知技术风险。
