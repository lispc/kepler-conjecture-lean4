# DELIVERY — `829-coarse-prep-w1`：829 粗预处理/减箱零 Lean A/B（2026-12-04）

> 用户 2026-12-04 明批：「起个 sub agent 尝试下」。零 Lean、零 lake、主仓 tracked
> 零改动；**NUMERICAL_ONLY 引擎 A/B，不是证书**。PARITY CARD（跑前定格）：
> `PARITY_CARD.md`。资产来源（只读）：`829-sparse-hessian-w1` 快照。
> 本实例为 fresh 实例（前实例 agent-5 三次平台失败、零数据），全部从快照重建。
> 平台 2h 中断一次，按 checkpoint 恢复续跑，未重跑已完成箱。

## 0. 一句话结论

**333 个起始箱「可以」减到 246（深度 10 截断）且叶数不升反微降（−0.86%），
但收益在噪声级（≤1%）；再粗（≤147 箱）就有箱撞 CAP=30k 无法完成；
完全取消预处理（根盒）在 30k evals 预算下只覆盖 9.9% 体积；自底向上合并
0/332 可行。总叶数对起始粒度不变（≈224k，±1%）——HOL 的 333 箱预处理对
M4b 引擎的价值是「每箱规模控制」（CAP 合规/调度粒度），不是省功。**
最优策略 = **维持现有 333 箱**（或等价的 d10/d12 截断，无实质差别）。

## 1. 配置与总表（`out/ab_summary.tsv`；引擎=基线同款 M4b/widest/CAP 30k）

| 配置 | 起始箱 | DONE | EXHAUSTED | 总叶数 | 总 evals | 引擎 CPU·s | vs 基线叶 |
|---|---|---|---|---|---|---|---|
| A0 = 333 基线 | 333 | 333 | 0 | **224,317** | 448,301 | 5,478 | — |
| A1 根盒（无预处理） | 1 | 0 | **1** | 14,996（仅 9.86% 体积） | 30,002 | 368 | BUDGET_EXHAUSTED |
| A2 深度 4 截断 | 16 | 13 | **3** | 123,276（部分） | 246,570 | 3,083 | 未完 |
| A2 深度 6 截断 | 62 | 58 | **4** | 174,496（部分） | 348,955 | 4,585 | 未完 |
| A2 深度 8 截断 | 147 | 146 | **1** | 215,468（部分） | 430,796 | 5,334 | 未完 |
| A2 深度 10 截断 | 246 | **246** | 0 | **222,386** | 444,526 | 5,703 | **−0.86%** |
| A2 深度 12 截断 | 302 | **302** | 0 | **223,547** | 446,792 | 5,573 | −0.34% |
| A3 自底向上合并 | 333+332 测试 | — | — | 224,317（0 合并） | 448,633 | +332 evals | +0%（负结果） |

- 叶数 ≡ B&B 满二叉树叶；evals ≈ 2×leaves；CPU 单价恒定 ≈24 ms/叶
  （Python float 研究引擎），故时间列与叶数列同构。
- **A1 根盒**：30,002 evals 撞 CAP，闭 14,996 叶仅覆盖根盒体积 **9.86%**
  （guards 2,773，depth_max 25，open 9）。只报 BUDGET_EXHAUSTED，
  不判数学（§7.2）；未覆盖 90.1% 体积。
- **8 个 EXHAUSTED 箱**（全部因 CAP，非数学）：d4: RLLL/RRLL/RRRL；
  d6: RLLLLL(98.4% 覆盖)/RLLLLR/RRLLLR/RRRLLR(98.8%)；d8: RRLLLRRR。
  逐箱覆盖分数见 `out/ab_perbox.tsv`。

## 2. 关键发现

### 2.1 总叶数对起始粒度不变（±1%）

每个 DONE 粗箱与其所替代子树的基线成本逐箱对照（`out/subtree_baseline.json`
+ 逐箱比率）：**765 个内部节点起始箱，叶数比率中位数 = 1.0000，
p5 = 0.983，p95 = 1.000，极值 [0.933, 1.073]**。即引擎从粗箱重新 B&B
所花的功，与 HOL 树替它预切后再 B&B 几乎完全相同——预切不省功。

### 2.2 预处理的真实价值 = 每箱规模控制

- 完全 DONE 的最粗配置是 **d10（246 箱）**；d8（147 箱）开始有 1 箱
  撞 CAP；d4（16 箱）有 3 箱撞 CAP（最大子树基线 147k evals ≫ 30k CAP）。
- 333 基线每箱 ≤3,161 evals（最大 idx 246）；d10 每箱 ≤~26k evals。
  越粗 → 单箱越可能超 CAP、越不利于并行切片与断点恢复。
- 粗配置在 DONE 箱上 −0.9%~−2% 的叶数优势（如 d4 DONE 箱合计 −1.91%）
  来源：少数facet切点把 M4b 本可一整叶闭掉的区域切开了。但量级太小，
  不改变结论。

### 2.3 若放开 CAP 的外推（明确标注：投影，非实测）

用「EXHAUSTED 箱若完成，叶数 ≈ 其基线子树叶数」（由 §2.1 的 ±1% 不变性
支持）补全：d4 ≈ 222,796（−0.68%）、d6 ≈ 223,464（−0.38%）、
d8 ≈ 224,017（−0.13%）——全部 ≈ 基线。**即使预算无限，粗化也不省叶。**

### 2.4 A3 自底向上合并：0/332（干净负结果）

332 个内部节点逐一双通道单 eval 闭合测试（f1 kit jet / m4b f2 上界，
同引擎同盒表示）：**0 个接受**（f1 闭 0、f2 闭 0；全部至少一个通道
不闭或 guard）。HOL 树的内部盒对它自己的切分动机（facet 验证条件）
太粗，M4 单点判据无一能直接闭。合并后 = 基线 + 332 次浪费的测试 eval。

### 2.5 与 HOL 锚的关系（聚合级）

HOL output 批 457.215 CPU·h / urban 批 598.305 CPU·h（333 subs 同对象）。
本 A/B 全部配置的研究引擎成本（≤1.6 CPU·h/配置）与 HOL 不可直接比
（引擎不同）；结论只涉及「我方引擎下预处理粒度 vs 总功」，不改变
`829-sparse-hessian-w1` 的 0.26–0.41× packed 投影口径。

## 3. 验证（`logs/validate_ab.log`，两轮合并）

- **族覆盖（跑前 assert，全过）**：7 个族每个都两两内部不交、⊆ 根盒、
  有理体积和 = 根盒（恰 1，无重复无缺口）——`make_families.py` 输出。
- **A0 引擎一致性**：9 箱（0,2,3,4,27,100,246,278,332）重解与基线
  **逐位一致**（`out/a0_repro.tsv`，PASS 9/9）。
- **DONE 箱体积守恒**：全部 1,098 个 DONE 起始箱 |covered_frac−1| < 1e-9
  （analyze_ab 硬断言，volbad=0）。
- **V1 确定性**：随机 14 个跨配置 DONE 箱重解，leaves/evals/f1/f2/guards
  **逐位一致**（14/14 PASS，含 18.5k evals 的 d6 RRLLRR）。
- **V2 50-dps 外包**：20 个 DONE 起始箱重收集 3,662 个 m4b 闭箱，抽样
  **400 个**逐一过 mpmath 50-dps 独立 oracle（185 点/箱：随机+中心+64
  角偏），**0 违例**。
- **V3 负控（不sound上界）**：取真实闭箱（ub=−0.028566），伪造
  ub_bad=−0.534128（低于采样真 max）⇒ oracle 抓获（fresh 200 点中
  91 点违例）——比较 harness 有鉴别力。
- **V4 负控（错盒）**：把 d4 族首箱平移 +1 出根盒 ⇒ 覆盖谓词
  （⊆根盒 ∧ 两两不交 ∧ 体积和=根盒）拒绝（inside=False、disjoint=False）。
  勘误：体积和单独不能抓平移（宽度不变），谓词必须含前两项——首轮
  V3/V4 判据写错（中点公式仍在真 max 之上 / 只查体积和），引擎无碍；
  修正后重跑 PASS，两轮日志都保留在 `logs/validate_ab.log`。
- **checkpoint**：逐箱 JSONL append+flush；平台 2h 中断一次，恢复后续跑
  恰好补齐缺口（d6 30-41/43-61、d10 142-180），无重跑、无重复行
  （唯一性由 analyze_ab 的 box_id 键断言）。

## 4. 判词边界

- NUMERICAL_ONLY（float64 + nextafter 外向舍入 + 50-dps 抽查）；非证书。
- 不外推 Lean/packed 成本；不量产；不扫其它 332 个不等式。
- 撞 CAP 一律 BUDGET_EXHAUSTED（预算事件），不构成任何数学 NO-GO；
  A1 的「9.9% 覆盖」同样只是当前预算下的工程事实。
- 零新公理/sorry/native_decide；未触碰 certtm/Mono*/D hold；
  主仓 tracked 零改动（只读 `reference/flyspeck/`）。

## 5. 复现

```
cd /tmp/829-coarse-prep-w1            # 或快照副本
python3 scripts/tree_dump.py          # 树重建 + 333 终端核对
python3 scripts/make_families.py 4 8 12; python3 scripts/make_families.py 6 10
python3 scripts/run_family.py --family A2_d10 --from 0 --to 245 --shard 0
python3 scripts/merge_test.py         # A3
python3 scripts/analyze_ab.py         # 汇总（硬断言）
python3 scripts/validate_ab.py        # V1-V4
```

产物：`out/ab_summary.tsv`（配置级）、`out/ab_perbox.tsv`（1,107 起始箱
逐箱）、`out/run_*_shard*.jsonl`（原始记录）、`out/merge_test.jsonl`
（332 节点逐一 accept/reject）、`SHA256SUMS`。
