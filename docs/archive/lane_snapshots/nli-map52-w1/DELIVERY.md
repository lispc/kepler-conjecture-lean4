# DELIVERY — nli-map52-w1

日期：2026-11-16。零 lean、零主仓改动；产物在 `$S/`（本目录）。

## 三行结论

1. **对账零差异**：52 条 `nli*` + 1 hLP 在 map.tsv SORRIED 段 / pq 文件头 / Assembly.lean
   债行三方逐名吻合（`Assembly.lean:402–1834` 52 条 `:= sorry` + `:7104` hLP 具名债点）；
   族分解 rest 38（含 ZTGIJCF4×10）+ tsk 5 + cell3 5 + 直挂 4。
2. **路线全判、零 UNRESOLVED**：`NLI52_MAP.tsv` 53 行（52+1 参考），route_tag 分布 =
   CERTTM2-ENGINE 31 / ZTGIJCF4-KIT 10 / MATH-REDUCE 4 / FARM-BLOCKED 3 / LP-GATED 2 / 
   CORNER-TABLE 1 / IN-FLIGHT 1；每条带 ineq.hl 锚（逐条开文件核过 idv 名）+ 成本 + gate + 排产位。
3. **endgame 两分支**：Gate-0 过 ⇒ ENGINE 波可吃 43/52（先行：XLLIPLS 收尾 + 纯 MATH 3 + 
   现行引擎 4 + audit 序 4 条，全部在 g4port 判停线内）；Gate-0 挂 ⇒ 无 gate 只能整条清 9 条
   （XLLIPLS+MATH 3+现行引擎 4+ox3q1h 角点表），其余 43 条冻结在 Gate-0/农场/LP 三类 gate。

## 覆盖率

52/52 条有 route_tag + 证据出处；判词复用 = RECOST 34 + audit 7 + g4feas/g4port 12 +
campaign/pq 在飞上下文 2（XLLIPLS、Kit A），**本车道新判 0 条、UNRESOLVED 0 条**——
52 条全部落在既有判词 ∪ 在飞上下文的覆盖内，本图的价值是把这些判词首次逐条对齐到债单本体
（含 Assembly 行号 + HOL 锚 + gate 依赖 + 排产序）。

## 最大空白点（UNRESOLVED-类风险，如实标注）

1. **CertTM2/Jet3 Gate-0 未决**（`jet3-pre-w1` 在飞）：它决定 31+10+1 条的生死；
   地图两分支都已给退化路线，但在 Gate-0 出结果前 P4/P5 共 28 条的 est_cost 只有外推口径
   （g4port s=10 采样界，全为 ESTIMATE，形式化须由 Lean 三阶 TM 重做）。
2. **`nliMainNonlinearTerminalV11` 是最粗的一条**：109 清单里 104 条 NO-CASE（无 case JSON），
   68 条 delta/geom 只是「MATH 候选」——没有任何已有判词给出逐条余量或引理模板；
   且语句级先行步（terminal.hl 本体按 109 清单展开）行数未估。建议它是下一个审计车道。
3. **cell3 wt0/wt1/wt2A 的 MATH 路线未测量**：audit 只测了 corner/sqrt8 两个子盒的三轴单调；
   剩余主盒（如 wt0 的 y4∈[2.01,2hmin]）是否同样单调无数据（当前按 FARM-BLOCKED 记）。
4. **锥外 5 条 `*Ids` sorry 不在任何债单**（Assembly:1905/1926/1961/1988/2005）：
   3 条 VACUOUS + 2 条真债清单侧形态，`nli-campaign.md` §1.1 有记，但 pq/map.tsv 均不计
   ——若未来锥扩展把它们圈进来，SORRIED 会 +5，建议编排者知悉。
