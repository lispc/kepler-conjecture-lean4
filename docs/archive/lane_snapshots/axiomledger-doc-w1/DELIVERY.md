# DELIVERY — axiomledger-doc-w1（2026-10-28）

车道：axiomledger-doc-w1（七快照孪生/出口 axiom 台账 → docs 级正本总表）。
主仓基线 `08348d9e`；落库 commit **`56dc2722`**。
铁律遵守：主仓唯一写操作 = 新增 `docs/axiom-ledger.md` 一个文件 + git add/commit
它；零 `.lean` 改动、零构建、零 lake 子命令、未碰 `.lake`/A2/A2QITNPEAGlue
untracked 在飞件；**零探针**（全部数据来自台账快照，缺数据标 UNRESOLVED 未补探）。

## 交付物

| 文件 | 位置 | 内容 |
|---|---|---|
| `axiom-ledger.md` | 主仓 `docs/`（commit `56dc2722`） | 正本总表：446 行、217 数据行，按四类分节 |
| `DELIVERY.md` / `PROGRESS.md` | 本快照 | 本文件 / 过程记档 |

## ① 主表行数与类别分布（217 行）

| 类别 | 节 | 行数 |
|---|---|---:|
| 注册表concl（LA1，e2e 锥内直源） | §1 | 22 |
| 装配出口（62 WIRE 已接线 + 24 未接线 + 2 anchor + 8 PackingConcl） | §2.1/2.2/2.3/2.5 | 96 |
| 孪生/链面复核（SF-63/69/71/73 已落库件） | §2.4 | 8 |
| 波件（波 1 12 + 波 2 59 + kit-check 7） | §3 | 78 |
| 根件（锥外孪生侧 SF-64~74） | §4.1 | 13 |
| （另：§4.2 (c1) 新进锥 27 行合并表 + §4.3 锥外根散文汇总，不计入 217） | | |

## ② 速览三块（§0.3）

1. **装配层不在 e2e 锥内（awaiting-user）**：出口全树零 importer、锥内零出现，
   装配接线按构造 M0 −0；唯一清零通道 = (c1) 上移装配点，切换日 151→157
   （净 +6，修正 sf78draft +2~+4 漏计），兑现序每闭一根 −1 至理想上限 130
   （= 今日 −21）；**awaiting-user = 上浮 +6 换 22 件清零通道，待编排者裁**。
2. **波 1/波 2/编译窗**：波 1 四 kit 全 /tmp 验净 −4（14→10）、kit4 funlist 降级；
   波 2 主清单 5 件链图探明（CASE_3 阻塞 = SF-80，EAPGLE 闸 = case bank + 总装双前置），
   全落 −5（10→5）、条件位（AQICLXA/FZIOTEF）再 −2（→3）；另 m1asm B 批 7 kit、
   RR C1→C4、CB HDPLYGY/CASE 体在册待窗。
3. **SF 在册未落**：77（funlist 双表化）/78（XYOFCGX，修后真 PROVED）/
   79（IVFICRK，修后搬债）/80（k=3 builder 行索引化）/81（StableSyP23.stable，
   81a 加参 / 81b 删字段两案待裁）——patch 全部在册未落、零消费者零穿参。

## ③ 冲突 / UNRESOLVED 计数（§5）

- **冲突 7 条记录**：5 条实冲突已按「最新探针为准」裁决并留痕
  （funlist REFUTED、EAPGLE 翻案①、XWITCCN2 注记作废、(c1) 净 +6、HDPLYGY 已移植），
  2 条为一致性并记/同族异件防混淆（SCS_3M1_IS_SCS 双探一致、s_init 同族异件）。
- **UNRESOLVED 7 条（U1-U7）**：行号未采集/约数 4、sfc1c2draft 无 DELIVERY 基线 1、
  LKGRQUI_faithful 未落仓 1、WKEIDFT 兑现双前置 1。全部「缺数据不补探」。

## 文档结构（axiom-ledger.md）

§0.1 口径定义（标准三/搬债式/债转移/类别四分/判词取值）→ §0.2 来源快照基线
（10 车道自报 commit + sha256 指纹 10 枚）→ §0.3 速览三块 → §1 注册表 →
§2 装配出口 → §3 波件 → §4 根件 → §5 冲突与 UNRESOLVED。
头部声明「点时快照」性质：数据以各来源快照原文为准，后续落库增补行、勿覆写历史行。

## 移交与未决

- 本车道不改任何判词；表中判词 = 各来源快照原判（沿用 TP/W2P/M1/RR/CB 措辞）。
- (c1) 切换、波 1/波 2 编译窗、SF-77~81 落地均待编排者裁决（各自车道施工图已备）。
- 后续车道落库/重扫后：请在对应节增补行或备注列记差异；151→157 精确数字以
  C2 落库后 `lake env lean scripts/e2e_reach_map.lean` 重扫为凭（RR §4 验收单）。
