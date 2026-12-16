# DELIVERY — 车道 yclosure-w1

2026-10-28。**纯分析车道**：零主仓写、零 tracked 改动、零证书发射、零 lake
构建。唯一计算 = 一个 ~2 min 的 float 网格抽查脚本（nice 19，单次运行，
脚本与输出随本快照归档）。基线 = 主仓当前 HEAD（未做任何写操作，与
missingcert-scout 快照同源工件上分析）。

## 结论一览（回报格式 ①-⑤ 的展开）

1. **未验证命题一句话**：RUNBOOK 说的「y-空间直配闭合性未验证」精确指——
   emit_rpn 从 ineqs_tmpl_ast.json 直配出的 22 张 7 维 case，bb_arb 能否在
   64k→4M→20M 阶梯预算内 rc=0 全叶闭合（case 语义/合成忠实性/hminus 外扩
   sound 性/精确复核闸均已各有锚，唯独「求解闭合」这一步无任何先例：
   Azure 原管线从未直配求解过 y-空间 tmpl 件）。
2. **先验判断：条件成立（倾向 rc=0）**。条件 = ①网格级无真切界层成立（本车道
   6 案 × 3^7 网格实测：主支全正、无「双负」采样点，RQWUDDU 型双曲面交层
   无迹象）；②TM 旗标组合有效压叶体积（0_0_0_0 边际仅 1.2e-3、程序 21k ops
   = A2 先例的 20 倍，20M 预算对最薄案可能不够——TM 是 designated 对冲）。
   若 ①被 B0 实测推翻（残叶 4M→20M 平台期）→ 切界层型失败，纯二分无望，
   直接走 prep。
3. **首两案选型：支持 RUNBOOK 原案**（ZTGIJCF4 0_0_0_0 + QITNPEA1 1_1）。
   0_0_0_0 是全波最薄边际（最坏情况探针）兼结构最简（失败可干净归因）；
   1_1 是 QITNPEA1 族代表（舒适边际档）。两族风险同源同构（程序仅差 5%），
   「哪族先发」不构成风险对冲，混选正确。可选第三案 QITNPEA1_1_0（边际
   1.7e-3，i4=0 形代表），非阻塞。
4. **决策树关键分叉点**（DECISION-TREE.md）：T1 rc=1 全线停（case 与 bank
   冲突，比 rc=2 严重）；T2/T3 后残叶数比值 N₃/N₂ 是机理判据（>0.8 平台期 =
   切界层 → prep；<0.5 持续下降 = 体积型 → 加旗标）；T4a hit 分布含 "tm"
   → 最终 cert 改 bare 产（exact_recheck 与 Stage A 均不认 tm 叶——本车道
   新发现的接口债 F7）；T4c FAIL>0 = 不健全即作废。
5. **prep 衔接结论**：兜底就是 prep 车道的剖分/单调性双路，复用面 = 
   out/ineqs_prep_ast.json 186 条剖分件（两族 22 例全齐）+ emit_rpn/bb_arb/
   复核闸全链 + strictMonoOn_rad2X_y1（储备 K5）；**新数学缺口 = prep 件与
   bank 之间的 Lean 桥（merge_ineq.hl:1813 ztg4 / :4796）零库内先例**——
   所以最小启动包设计为「先发 2 条 split case 证明剖分可闭，再立项桥车道」。

## 交付物

| 文件 | 内容 |
|---|---|
| `ANALYSIS.md` | 命题精确化（P0-P5 + 两失败机理的可判定判据）、先验论证（数值抽查 + 四先例支撑面/缺口）、失败模式 F1-F9 清单（机理/检测/对策）、家族差异表、prep 衔接 |
| `DECISION-TREE.md` | B0 校准协议（T1-T7 步骤级命令 + 三档判据 + 铺开规则 + prep 最小启动包 + 与 RUNBOOK 的 3 处差异点） |
| `probe_tmpl.py` / `probe_output.log` | 数值抽查证据（6 案 3^7 网格：main/disj 最小值、双负点数、薄边际统计；非 sound，先验用途） |
| `PROGRESS.md` | 车道过程记录 |

## 关键新证据（本车道产出，均可在盘复核）

1. **直配发射通路对 tmpl 记录成立**：用主仓 emit_rpn.translate_record 对
   6 条记录直配重发全部 OK（ZTGIJCF4 20,941 ops/63 ite/depth 4，QITNPEA1
   19,867/60——与对照件 QITNPEA_2134082733 的 20,940/63 同形）。
2. **主支恒正（网格级）**：13,122 个采样点无一 main<0；无 main<0∧disj<0 点。
   边际表：0_0_0_0 = 1.2e-3（全波最薄）、QITNPEA1 1_0 = 1.7e-3、1_1 = 1.5e-2、
   0_1_0_0 = 2.7e-2、1_1_1_1 = 4.4e-2、2_2 = 9.6e-2。难点与 w 无关，与
   「亚临界程度」相关（修正 rest-params「1_1_1_1 最重」的直观）。
3. **A2 先例的程序规模**：QITNPEA_3725403817 仅 1,067 ops/7 atan/3 ite
   （opcount 实测）——A2 的 964,984 叶闭合经验外推到 tmpl 族要打 20 倍程序
   折扣，20M 预算紧。
4. **disj 支便宜**：rad2X−2 仅 ~230 ops 且零 atan/sqrt（纯有理函数）——
   每叶 disj 检查低成本，对 B&B 友好。
5. **F7 接口债（新发现）**：bb_arb TM 档产的 hit "tm" 叶，exact_recheck.py:246-271
   会计 FAIL（只认 main/disj/var_lt），emit_lean Stage A（FillParams）对不能
   重推导 hit 的叶 die「refusing stage B」（emit_lean.py:1048-1088）——TM 档
   cert 不能直接进 A4/A5；协议已改为「TM 档作探针、最终 cert 用 bare 产」。
6. **2-goal 发射形有落库先例**：C6096597438bGoals = 2 条 pos（Base.lean:50-51）；
   7 维先例 = A2（BBTreeG）。7 维 + 2-goal 的组合本身无先例（小风险，首次
   发射时 Canary）。
7. **盒比 rest-params 心智模型宽**：hminus 是自由维 [1.2,1.3]，0_0_0_0 的
   y2 实际 ∈ [2,2.6]（非 [2,2.51]）——case 证更强的语句，边际消耗更大。

## 移交编排者的三件事

1. B0 两校准案按 DECISION-TREE.md 执行（发射窗口即可直接跑）；
2. F7 若 TM 档最终不可避免：exact_recheck.py 补 hit=="tm" 支 + emit_lean TM
   叶通路核实，列为发射波前置债（车道级小改，非本车道范围）；
3. 直配任一案判失败 → 按 DECISION-TREE §4 最小启动包先证「剖分可闭」，
   再决定是否开 prep 桥车道（与 nli-prep-w1 协同，勿重复立项）。
