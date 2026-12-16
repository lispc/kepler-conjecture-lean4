# DELIVERY — sf6373debt-w1（SF-63/71/73 搬债式接线 kit 三件）

- 车道：sf6373debt-w1 ｜ 基线：主仓 `8c451a6d`（2026-10-28）｜ 状态：**kit
  备妥待裁决，未动主仓**（铁律：零 tracked 写入、仅 `nice -n 19 lake env lean`
  单文件探针、零闸零构建零锁、不碰 A2）。
- 任务：为 SF-63/71/73 三件预制「搬债式接线」完整 kit——出口陈述已按 SF 修正
  落库（正确形 + sorry 体），孪生可 elaborate 但带 sorryAx（根已被 twinprobe-w1
  追穿），故接线不转 PROVED、只把出口债搬到已知上游根。先例 = SF-69
  （`2f38b757`，「逐字孪生+标准三」净接线）；本三件与其同构，口径明确标注
  「搬债式（debt-consolidating），非 PROVED」。

## 一句话结论

三件探针全部一次通过（`[propext, sorryAx, Classical.choice, Quot.sound]`，
elaborate 零错）——接线在机制上可行、在口径上诚实：每件净消出口本位 1 处直
sorry、债分别集中到 LA15:409（63，M1）/ LA24 case bank 四根（71，M0）/ mnt11
银行三 B 件+SLICE 两枚（73，M0+M1），全部为已在账已知根，无新增债面。

## 交付文件

| 文件 | 内容 |
|---|---|
| `kits/kit-sf63-vpwshto-debtwire.md` | 63：根子对账 + 价值账 + diff 草案 + 闸/commit 草案 + 探针记录 + 成本注记 |
| `kits/kit-sf71-xwnhlmd-debtwire.md` | 71：同构六段（根 = LA24:1387/1128/1163/1196 四 case） |
| `kits/kit-sf73-oehdben-debtwire.md` | 73：同构六段（根 = mnt11 银行三 B + SLICE 两枚 + mnt11 farm） |
| `DECISION-MEMO.md` | 三选项裁决单：A 不接维持 HOLD / B 搬债式三件齐发 / C 个别件立新数学 NEEDS |
| `DELIVERY.md` | 本文件 |
| `PROGRESS.md` | 过程记档 |

## 三件预验证结果（/tmp 探针，原文见 kits 各 §5）

| 件 | 探针 | 结果 |
|---|---|---|
| SF-63 | `nice -n 19 lake env lean /tmp/kit_sf63.lean` | **过**（exit 0），axioms 含 sorryAx = 搬债口径实证（根 master `VPWSHTO_p15` LA15:409） |
| SF-71 | `… /tmp/kit_sf71.lean` | **过**（exit 0），sorryAx 纯传递自 LA24 case bank 四根 |
| SF-73 | `… /tmp/kit_sf73.lean` | **过**（exit 0），sorryAx 自 mnt11 银行三 B 件，组合子净 |

工程记档：探针的 `#print axioms` 必须放在 `namespace … end` 块之外——探针
内 `open Classical` 会使 pretty-printer 把 `Classical.choice` 缩名显示为 bare
`choice`，而闸 rule5 的白名单 sed 只剥 `Classical.choice` 全名；终版探针
输出与 twinprobe-ledger / 闸 AxCheck（不带 open）三方一致，无假阳性。

## 搬债价值账摘要

| 件 | 净消直 sorry | 债落格 | 根（文件:行） | 根归属（文件:行） |
|---|---|---|---|---|
| 63 | 1（LocalConcl:1515） | **M1**（LocalAuto 簇） | `VPWSHTO_p15` LA15:409 | m1-ledger.tsv:43197；triage 151 无 LA15（report §1.2/:90-95） |
| 71 | 1（LocalConcl:1526） | **M0**（C4/W5-C尾） | LA24 case bank 四根 1387/1128/1163/1196 | direct-source-triage.tsv:146-149；report :16/:81 |
| 73 | 1（LocalConcl:1486） | **M0（W1/W4）+ M1（SLICE 两枚）** | AQICLXA 986 / FZIOTEF 1008 / SCS_6I1_BERAK 1221；深根 SLICE 957/999；mnt11（LA1，E/W4） | triage tsv:137-139；m1-ledger.tsv:43303/43305/43307/43308；report :18/:80 |

合计：三件齐发 = M1 装配桶 30 → 27（m1-census §3 第 2 步），全库手写侧
−3；零新增 sorry、零陈述改动、零消费面破坏（三出口全树零代码消费者，grep
实证在 kits 各 §2）。闸按 sorryAx 白名单（2026-09-28）预期三件 PASS；
commit 明记「搬债式非 PROVED、根=…、待根闭合后自动转净」。

## 给用户的一句话

三件 kit 全部就绪且预验证通过：**A** 不接（零动作可逆）、**B** 三件齐发
（−3 处 M1 装配债、债全落已知根、docstring 失实文一并清理，反向 patch 即
回滚）、**C** 按件混合（但「新数学」实际都在根侧既有波次，单独立户不省）；
要点见 `DECISION-MEMO.md`。

## 移交与未决

- 执行序（裁决 B 后）：三 hunk 一次应用 → 三道闸（各出口名）→ 单 trio commit
  （或逐件 commit，commit 草案已备两用）。
- 本车道不执行闸/root build（铁律）；闸 rule5 的 sorryAx 行为已用等价探针
  实证（`/tmp/ax_tbr.lean` 对照 SF-69 出口，输出 `Classical.choice` 全名）。
- docs 侧刷新（bola1-dep-map.tsv、fidelity-audit、m1-ledger 出口行备注）不在
  本 kit 硬面内，落库时由编排者随闸批量刷新（沿 fixscout §13 惯例）。
