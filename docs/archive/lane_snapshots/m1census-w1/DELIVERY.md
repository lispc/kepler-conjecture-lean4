# DELIVERY — m1census-w1：M1 全库 sorry 总普查

**总数一行：全库真实 sorry 44,293 处 / 231 文件（语句级 44,255 + tactic 级 38）＝
发射产物 42,889（96.8%，173 文件）＋ 手写 1,404（M0 直源 151 + M1 独有 1,253）；
三口径对账全绿，零差异。**

## 清单

| 文件 | 内容 |
|---|---|
| `m1-ledger.tsv` | 全量逐处账：44,293 行 × 11 列（file/line/col/decl/decl_line/kind/class/group/triage_grade/triage_wave/clear_path） |
| `m1-census.md` | 分布统计 + 三口径对账 + M1=0 清理序列建议 + 口径预公告风险点 |
| `raw_occ.json` | 扫描器原始逐处数据（file/line/col/decl/kind/m0 标志 + emiss 文件表 + M0 名单） |
| `stats.json` | 分组计数/文件表/class×kind 交叉表 |
| `scan_sorry.py` / `build_ledger.py` | 只读扫描器与账本生成器（可复跑） |
| `PROGRESS.md` | 过程快照（2 次） |

基线：主仓 `63a3bbe`（main，2026-10-28 12:12 +0800），工作树实测；主仓零写入、
零构建、零锁。扫描窗口 12:15–12:30 单趟完成；收尾时并行车道落库 `f7d0a27a`/`3239281c`
（SF-75/76，PA25 填体）——本账为扫描时点快照，手写侧复算只需重跑 `scan_sorry.py +
build_ledger.py`（只读），发射侧 42,889 稳定。

## 三条关键发现

1. **债务的 96.8% 是发射产物**：LP 叶骨架 42,889 处（LPLeafHard 19,290 + Root 19,237 +
   Easy 4,362，173 文件，`gen_lp_skeleton.py` 生成、头注勿手改）——M1=0 的主战场是
   LP 证书重跑发射（socert 形）批量闭合，不是逐处填证；而 `W6Align*`（23 文件）与
   `W6Data`（21 文件含 RecordIds）grep 实测已 0 sorry。基础设施层（Interval/Graphs/
   Geom/scripts）实债也是 0。
2. **裸 grep 口径会虚高 935 处（2.1%）**：45,228 行命中中含注释假阳性，PA23（49）/
   PA24（52）/IneqClosureDefs（8）等文件实债为 0——PA24 直 sorry 已 2026-10-20
   十三发波收口 1→0，「PA24 整合 +84」若按旧口径公告将失真；CertG TM demo 亦 0 实债。
3. **e2e 151 口径即将过时**：151/151 逐处全配对、triage A3/B28/C14/E106 零差异，但
   Assembly 新增 5 个 `*Ids` 发射镜像桩（:1207-:1283）不在 2026-10-27 可达图内，
   Statement 主定理 Phase-1 占位（:116）也不在 assembly 可达集——下次重扫
   SORRIED 预期 151 → 156+Δ，需预公告。
