# DELIVERY — tamespine-pre-w1（vol1+vol2 首编译前预审，2026-10-28）

使命：编译窗队列（A2 后）第二件 = tamespine vol1+vol2 落库，首编译预期多轮
elaborator 修复——本车道把修复全部提前到窗外消化完毕。

## 一、交付清单

| 产物 | 说明 |
|---|---|
| Tame{Opposite2,Opposite3,General1,ClasDefs1,General2,Defs2a,Defs2b}.lean | **修复版七件**（可直接 cp 入主仓，跳过 fix cycle）；md5 见 MD5SUMS |
| AUDIT.md | 落库意图确认、依赖基线核查、七件结果账、分类统计、闸预演、sorry 账 |
| fixkits/（6 份） | 68 处 error 逐条施工图：文件:行 + 错误原文 + 实测替换（全部编译验证过） |
| final_chain.log | 七件按闸序复跑零 error 全录 |
| probe_all.lean + probe_result.log | 13 代表件公理探针，全标准三零 sorryAx |
| PROGRESS.md | 车道进度账 |

## 二、结果速览

- **一次通过 1/7**：TameOpposite2（快照原件零 error 零 warning）。
- **预 chew 68 处 error → 0**：Defs2a 3、Opp3 3、General1 24、ClasDefs1 6、
  General2 17、Defs2b 15；全部在主仓 HEAD 76771f7e 暖克隆 `lake env lean`
  实测修复并复跑归零。
- 残留警告：仅 TameGeneral2 三条 push_neg 弃用（全库现状，不拦闸）。
- **sorry 账：+0**（七件零 sorry token；13 探针零 sorryAx）；无 NEEDS 记账项。
- 落库意图两卷 APPLY.md 均确认：七件全落 lean/Kepler/Text/TameSpine/，
  vol1 先于 vol2，闸序 Opp2→Opp3→General1→ClasDefs1→Defs2a→General2→Defs2b。

## 三、窗上施工单（拷贝即用）

1. cp 本目录七件至 lean/Kepler/Text/TameSpine/（若窗上已 cp 快照原件，改 cp
   本目录对应件覆盖，或按 fixkits 施工）。
2. census.tsv：照 vol1/vol2 APPLY.md（快照版文件名去 docs_ 前缀落 docs/）。
3. 闸：AUDIT.md §六命令逐件过（lock 单发串行，A2 绝对优先）。
4. 闸后探针：`lake env lean /tmp/tamespine-pre-w1/probe_all.lean`（或
   probe_all.lean 已在本目录）——预期复现标准三零 sorryAx。
5. 纯 def 章三件闸后补一句自补探测声明（rule5 对零删除新文件跳过 axiom）。

## 四、记档

- vol2 工作区 build 链 12 轮 rc=1 从未修错（错误与本预审首跑逐字一致），
  本车道即其收口，vol2 DELIVERY §七的「error 者按雷区修后链自动重排」预期
  在窗上自然兑现。
- 两卷雷区（#173-#190）与 fast 清单零冲突；本波新增雷三条已写进对应 kit
  （^2 吞参、show 字面乘积不折叠、pipe 链 .sum 脱挂）。
- 主仓 tracked 零触碰；快照原件零触碰；全程 `lake env lean`/`lean -o`
  单文件 nice -n 19 于 /tmp 克隆，未取全局锁、未碰 A2。
