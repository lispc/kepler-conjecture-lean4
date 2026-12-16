# DELIVERY — 车道 fidelity-v1（Lean 陈述保真静态扫描器 v1）

- 基线: `e21a568e969837178e02f42be5acde3213dff40f`（BASE_COMMIT.txt）。主仓零改动、零 git 操作；全部工作在 /tmp/fidelity-v1/repo 克隆内完成。
- 交付物: `lean/scripts/fidelity_check.py`、`docs/scouts/fidelity-audit-v1.md`、`docs/scouts/fidelity-audit-v1.tsv`（本目录三份为主本拷贝；`selftest-transcript.txt` 为运行原文）。
- 闸门: `python3 lean/scripts/fidelity_check.py --selftest` 退出码 0 = PASS（无闸要求，见 APPLY.md）。

## 1. 自检结果（原文见 selftest-transcript.txt）

**PASS**。TASK.md 要求的两例：

1. **SF-53 live（必须抓到）**: `PackingAuto4.lean:197`（`ccRealModelP4`）与 `:519`（`CARD5_1074_LE_QYI`）都以 **H/RANGE** 抓到， HOL `0..cc_card_v11 cc - 1` vs Lean `Icc 0 (ccCardP4 cc)`，报告行号即误植行，逐字对上 SF-53 提案。
2. **SF-49（如实报告）**: HEAD e21a568e 处 `bank_BIXPCGW9455898160` 已被 SF-49 修复（PA21:606 现为 `> -0.00569`，与 HOL ineq.hl:985 `> -- #0.00569` 一致），live 扫描**正确不报**。为证明检测能力，`--selftest` 把该行回置为历史误植 `> 0.00569` 重放整条管线，扫描器以 **H/NUM_SIGN「同值反号: Lean `0.00569`×1 vs HOL `-0.00569`×1`」** 抓到（CAUGHT）。
3. 附带发现: 该行 docstring 自述「`-- #0.00569` 双重负号 = 0.00569」符号说明写反（HOL `--` 是一元负号，字面值是 -0.00569），陈述已修对但注释误导后人 → 进 Top-5 建议 5。
4. 校准副产品: HEAD 全量扫描的 H 级**恰好只有** SF-53 两处已知真误植，再无其他 H。

## 2. 覆盖率

| 项 | 数 |
|---|---|
| HOL 索引 | 16,728 条记录 / 408 个 .hl（packing + reference 全语料） |
| Lean Text 文件 | 136 |
| 扫描的 Lean 声明（theorem/lemma 全量 + def/abbrev 的 Prop/数值体） | 11,201 |
| 其中 sorry 桩 | 1,376 |
| **配对成功** | **7,779 / 11,201 = 69.4%**（无正本多为派生件/辅助件） |
| 报告总数 | 6,720 = H 2 + M 3,274 + L 3,024（按类: NUM_SIGN 2,641 / DIR 2,805 / RANGE 234 / PREM 612 / NO_HOL 8） |
| 运行时间 | 全量 ~28s，selftest ~3s（限 < 5min ✓）；纯 Python 3 标准库 ✓ |

方法与已知误报类型的完整版在 `fidelity-audit-v1.md`（方法/覆盖率/误报/Top 30/自检/v2 六节齐全）。

## 3. Top 30 可疑项（人读表；完整注解版 = fidelity-audit-v1.md §Top 30）

| # | 级/类 | 位置 ← HOL 正本 | 一句话判读 |
|---|---|---|---|
| 1 | H/RANGE | PA4:197 `ccRealModelP4` ← OXLZLEZ1.hl:80 | **真误植(SF-53)**: azim 和取 `Icc 0 card` 应为 `card-1`，强于 HOL 互不蕴含 |
| 2 | H/RANGE | PA4:519 `CARD5_1074_LE_QYI` ← OXLZLEZ2.hl:2527 | **真误植(SF-53)**: `_hsum` 同上，前提行比正本多一项 |
| 3 | M/NUM_SIGN | SphereKit.lean:144 `num1` ← test_flyspeck.hl:95 | **疑似真错**: 重建体与语料唯一正本差交叉项 `8(b2-c2)(e2-e3)` 且整体符号布局不同；docstring 声称来源 Terminal.hl 但该文件无 num1 |
| 4 | M/NUM_SIGN | ConformingAuto23:207 ← jordan/float.hl:1553 | 误报（float.hl 证书类） |
| 5 | M/NUM_SIGN | ConformingAuto4:255 ← float.hl:1553 | 误报（同上） |
| 6 | M/NUM_SIGN | ContraFan.lean:72 `two_h0` ← pack_defs.hl:147 | 误报（docstring 辅助引用 h0 定义行；2·1.26=2.52 本身自洽） |
| 7 | M/NUM_SIGN | ContraFanDeep.lean:57 `two_h0` ← 同上 | 误报（同上） |
| 8 | M/NUM_SIGN | ContraFanDeep:3598 `cf4_etaP_box` ← tame/Inequalities.hl:356 | **需人审**: Lean 是 `[4,6.3504]³`+`11/…` 形态，正本行却是 eta_y≤2.2 的 `[2,2h0]³` 盒子——引错行或拿错条目（etaP/etaY 混淆） |
| 9 | M/NUM_SIGN | ContraFanDeep:3697 `cf4_etaY_box` ← 同上 | 需人审（etaY 与 8 的关系同 8） |
| 10-12 | M/NUM_SIGN | EulerDerivCore 117/124/131 ← float.hl | 误报（float.hl 证书类） |
| 13 | M/NUM_SIGN | LocalAnchors:53 `MainNonlinearTerminalV11` ← terminal.hl:2239 | 编码差（HOL `200` 在 Lean 由 anchor 常数承担），低危 |
| 14-16 | M/NUM_SIGN | LocalAnchors 87/107/119 ← appendix/ARDBZYE | 编码差（Lean 多 6/0.9/4 系数来自 anchor 包装前提），低危 |
| 17 | M/NUM_SIGN | LocalAuto1:641 `JEJTVGB_concl` ← appendix.hl:180 | 合取指针聚合（Lean 引 6 个 _concl 桩，HOL 为全式），结构差非误植 |
| 18 | M/NUM_SIGN | LocalAuto1:824 `la1csAdj_diag6` ← appendix.hl:455 | 误报（mod-6 算术 vs HOL psort 定义） |
| 19 | M/NUM_SIGN | LocalAuto11:192 `dartStd4_p11` ← lp_details.hl:1431 | **需人审**: HOL 侧 0.206/0.7573/1.433 三常数在 Lean 陈述中缺失——疑移植截断或配对到更大合取 |
| 20-25 | M/NUM_SIGN | LocalAuto11 quad 系列 ×6 ← lp_details | 大多误报（HOL 以标识符写 `1/17` 类系数, Lean 用字面 17） |
| 26 | M/NUM_SIGN | LocalAuto18:203 `mainNonlinearTerminalV11_p18` ← terminal.hl:37 | 编码差（6 的来源同 13） |
| 27 | M/NUM_SIGN | LocalAuto18:363 `SUM_NUMSEG4_p18` ← IUNBUIG.hl:53 | 疑似工具残余: `range 5`≡`0..4` 项数应相等，见 TSV 复核（若复现请报 v2） |
| 28-30 | M/NUM_SIGN | LocalAuto19 mu6X/taudP19/taudD1numX ← nonlin_def.hl | 编码差（`2*h0-2`≡`0.52`、`mu6` 展开位置不同），语义核对过等价 |

## 4. 最值得立 SF 的前 5 项（附理由）

1. **批准并执行已立案的 SF-53**（PA4:197+519）。扫描器独立复现两处 off-by-one，与提案逐字一致；这是唯一成对的「真误植 + 已知阻塞面」——不修则 PA4 §2 的 20 枚 CC4P4 桩结构性无法闭合，修后 PA4 sorry 29→9。
2. **SphereKit `num1`/`dnum1` 重建体核对 SF**（SphereKit.lean:141-150）。重建体与语料唯一正本（test_flyspeck.hl:95）在 `8(b2-c2)(e2-e3)` 交叉项与符号布局上不同，且 docstring 声称的来源 Terminal.hl 并无 num1——「重建自用途」的定义一旦建错，下游 tau-kit 证明的是别的命题。建议以 test_flyspeck.hl:95 为正本重写或改引 provenance。
3. **`cf4_etaP_box` 正本行核对**（ContraFanDeep.lean:3598）。docstring 指到 tame/Inequalities.hl:356 的 eta_y 盒子，而 Lean 陈述是完全不同的盒子/系数形态——5 分钟人审可裁决「引错行」vs「拿错条目」；若拿错条目即是新的 SF-49 类误植。
4. **`dartStd4_p11` 常数缺失核对**（LocalAuto11.lean:192）。正本侧 0.206/0.7573/1.433 三常数在 Lean 陈述中完全不存在，疑似截断移植；lp_details 同族引理密集，值得顺带核对该文件的 docstring 指针质量。
5. **PA21 `bank_BIXPCGW9455898160` docstring 一行修正**（PackingAuto21.lean:599-600）。注释把 HOL `-- #0.00569` 解释成「双重负号 = +0.00569」，与已修复的陈述（-0.00569）自相矛盾，会误导后续 nli 车道复检。零风险、一行、注释级。

## 5. 已知误报类型（复核前先排除；完整机制见 fidelity-audit-v1.md）

1. `reference/**/jordan/float.hl` 机器生成证书引理（`#36.1` 类直接嵌在目标里）；
2. docstring **辅助引用**指针（如 `two_h0` 引到 h0 的定义行）；
3. ineq-box 前提折入 Lean `≤` 链（ineq 记录已跳过 DIR/PREM，数值只比结论部分）；
4. 恒等式重述/内联（`2*h0-2` ≡ `#0.52`；`÷24` vs 乘系数展开）；
5. 标识符 vs 字面（HOL `sqrt8`、`1/17` 系数标识符 vs Lean `sqrt 8`、`17` 字面；sqrt 参数已去重，`17` 类残余）；
6. 结构性重写（HOL 前提 `a IN 0..n-1` → Lean binder `a ≤ n-1`；`Icc 0 (n-1) = range n` 引理本身即在比较两形态）；
7. 指针 ±6 行容差近邻错配；
8. Lean 拆分/合并求和导致 RANGE「个数不等」（M）；
9. `-(…)` 括号负号移位（小整数反号 M，已附 caveat 注记）。

## 6. v2 建议

1. 全量解析 881 条 `-- NEEDS …` 注记的 `文件.hl:行` 指针参与配对（v1 只用 docstring），配对率 69%→90%+；
2. 标识符常数展开一层（`aSpine5P4` 追其 `def` 体抽数字），消「仅HOL/仅Lean」大半；
3. RANGE 上界表达式词形映射（`card`↔`cc_card_v11 cc`）+ 把「个数不等」降为形态评分；
4. `prove(N_concl)` 之外再解析 `NHANH`/`REWRITE_RULE[…] (ISPECL …)` 链；
5. 同名多正本时输出歧义标注（num1 案例即 test_flyspeck/terminal 两处候选）；
6. `--json` 输出与 `--filter kind,sev,file` 供编排者管道消费；对 H 增加自动生成 patch-draft 的可选模式。
