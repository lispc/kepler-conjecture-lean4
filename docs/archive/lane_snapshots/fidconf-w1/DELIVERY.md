# DELIVERY — fidconf-w1（fidelity-v2 的 166 条配对冲突静态分诊）

车道基线 `8bcbfba3`。主仓零改动（零 tracked 文件写入）、零构建零锁；
shell 仅 grep/rg/ls/wc/sed -n/awk + git 只读。全部产出入本快照目录。
注：收尾时工作区出现并行车道对 `LocalAuto1.lean`/`LocalConcl.lean` 的
staged 改动（12:08 落盘, 晚于本车道末次扫描 11:51）；本车道产物经
`git show HEAD` 抽验为基线忠实, 与并行改动无关。

## 文件清单

| 文件 | 说明 |
|---|---|
| `fidconf-triage.tsv` | 165 行分诊 = conflict id / 类 / 机理·新锚·宿主 / 置信 / 抽验标记 / v1 锚 / rx 锚 / 触发指针@区 |
| `fidconf-report.md` | 重建方法 + 多重 oracle 校验 + 四类分布 + 簇归并论证 + 抽验记录（33 行实文核对）+ SF 建议 |
| `conflicts_raw.tsv` | 复刻的冲突全量原始行（lean 锚/v1 锚/rx 锚/v1 路由/触发指针/区/语境） |
| `pass1_index.awk` | HOL 索引复刻（v1 build_hol_index 语义） |
| `pass2_conflicts.awk` | 冲突/UNRESOLVED/AMBIGUOUS 检测复刻（v2 语义） |
| `triage_rules.awk` | 分诊规则（行→类/机理/抽验标记） |
| `records.tsv` | 复刻 HOL 索引（16728 条, 408 文件） |
| `oracle25.txt` / `dropped_ptrs.txt` / `hllist.txt` | 校验材料 |
| `PROGRESS.md` | 进度快照 |

## 四类计数

**ARTIFACT 160 / POINTER-ROT 5 / RESTATEMENT 0 / REAL-Q 0**

（移交口径 166，复刻 165，差 1 条在 md 从略区不可观测；全部可见 oracle
逐字通过，残差对簇级结论无影响。）

## 三条关键结论

1. **冲突清单 ≈ 纯信息性缓冲**：160/165 是"注记并列多锚"伪影——第二锚恰是
   下游要用的另一条线索（缺口清单/NEEDS/registry/concl/双正本/CI 变体），
   不应进 v3 归并规则，改规则只会丢信息。
2. **唯一实质发现是 5 条 POINTER-ROT**（PackingAuto3:2773、PackingAuto4:
   372/464/669/678）：OXLZLEZ1.hl 的 `_concl` 行号引注与实文错位（:135/:139/
   :548/:554 → 实为 :138/:145/:156/:159），最近邻容差把它们解析到邻件 concl；
   已核新锚，连同 PackingAuto4:409 名误打包为**注释级勘误 SF 候选**（不涉陈述）。
3. **cf4_etaP_box 型"内核重述"无第二例，REAL-Q=0**：对全部触发语境做了
   符号/differs/twin/core 语言的陈述级扫描并开文件排除；交接口径需修正——
   "166 条清单"并未落盘（md 截 25 条），建议 v3 把 conflicts 全量写 TSV。
