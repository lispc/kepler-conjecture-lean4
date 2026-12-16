# DELIVERY — math5-w4（math5 战役收官车道：nb18_axis_deriv 去 sorry + Assembly 接线）

日期：2026-11-17。工件目录：`~/c17_backup/lane_snapshots/math5-w4/`。

## 0. 结论（验收口径：AGENTS §1 唯一语言 = `#print axioms`）

| 件 | 验收命令 | 输出 |
|---|---|---|
| `Kepler.NliBanks18.nb18_bank` | `#print axioms Kepler.NliBanks18.nb18_bank` | `[propext, Classical.choice, Quot.sound]`（零 sorryAx） |
| `Kepler.NliBanks18.nb18_bank_of_mono` | 同上 | `[propext, Classical.choice, Quot.sound]` |
| `Kepler.Assembly.nliCell3QZECFICwt0corner` | `#print axioms Kepler.Assembly.nliCell3QZECFICwt0corner` | `[propext, Classical.choice, Quot.sound]` |

- **w3 遗留的 `nb18_axis_deriv` 内唯一 sorry 已真证关闭**（§8 全量重写，零 `set`、
  15 个独立引理、每件独立 maxHeartbeats 预算）。
- **单文件整编验收**：`lake env lean /tmp/math5-w4/lean/Kepler/NliBanks18.lean`
  **RC=0、error 计数 0**（compile31.log；axioms 审计在文件尾 §11 自带，双检通过）。
- **主仓 tracked 文件零改动**；产物全在本目录。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `patch.diff` | 合并 patch（git apply --check **PASS**，编排者可直接应用） |
| `patch_nlibanks18.diff` | 单件：`lean/Kepler/NliBanks18.lean` **新文件**（2970 行，w3→w4 全量；HEAD 无此文件，new-file diff） |
| `patch_assembly.diff` | 单件：`lean/Kepler/Assembly.lean` +2 行（`import Kepler.NliBanks18` + corner 接线 `:= Kepler.NliBanks18.nb18_bank`） |
| `NliBanks18.lean` / `sec8_part1..6.lean` | 工作区源文件（part1-6 为 §8 分段源，拼接关系见 §2） |
| `Assembly.lean` | 接线后整编（岛协议编译过） |
| `logs/compile*.log` | 整编 1–31 全程日志（31 = 首个 RC=0） |
| `logs/assembly*.log` | 接线岛协议编译日志（7 = RC=0） |
| `logs/nb18olean*.log` | NliBanks18.olean 岛构建（3 = RC=0，含 axioms 审计输出） |
| `logs/probe*.lean` | 验收 probe（probe8 = corner 合格证明）+ 排障 probe |

## 2. 技术要点（供 review / 后续车道）

- **§8 = 六段源拼接**（sec8_part1..6 → 主文件 §8 标记处），编排者侧如需复编译：
  `lake env lean /tmp/math5-w4/lean/Kepler/NliBanks18.lean`（~100s，RC=0）。
- **证明架构**：`nb18_axis_deriv` = solA/solB/solC 三 Euler 槽 + dihA/dihY×2 三 dih 槽
  （solB/solC 为 (y6²,y5²,w²)/(w²,y6²,y5²) 排布、经 `nb18_solB_eq`/`nb18_solC_eq` 桥；
  dihY(y6,y5) 经新增 `nb18_dihZ`-swap 引理 `nb18_dih_swap23` 传到 term3 排布）→
  六槽 HasDerivAt 和 → comb → pc3 unfold → 单调下界 0.0094。
- **数值证书**：全部 companion-show 模式（`linarith [h, show X*Y ≤ Z from by norm_num]`）。
- **关键坑（新入档建议，见报告正文）**：
  ① 该 import 闭包**无 `Filter.eventually_gt_nhds`/`Filter.nhds`**（`nhds` 裸名可用）：
     用 `filter_upwards [Ioi_mem_nhds ht] with w hw`（ht : 0 < t）替代；
  ② `refine ⟨_, ?_, ?_⟩` 对 `∃ d, HasDerivAt .. ∧ ..` 在本闭包内 anonymous-constructor
     自然占位符合成失败（probe1 复现）：witness 必须显式写出（导数项 verbatim）；
  ③ `by`-block 内多 tactic 禁止 `;` 后换行缩进（parse 断裂）——单行或统一缩进；
  ④ linarith 不吃未投影的 ∧-假设/∧-目标：`⟨by linarith[..], by linarith[..]⟩` + `.1/.2`；
  ⑤ mul_le_mul 第3/4参 = (0≤c)(0≤b)，ascription 内嵌 `(by tac : X ≤ 0)` 会把 c 钉成
     字面量——符号事实一律先 `have hcX : .. := by ..` 再传参；
  ⑥ 槽 witness-term 必须与 hchain 推断项逐字同源（solC 用 kA **y6** 非 y5）。

## 3. 遗留与排产

- `nliCell3QZECFICwt0` / `nliCell3QZECFICwt0sqrt8`（Assembly 相邻两件）仍 sorry，
  不在本工单范围；sqrt8 可按本车道同配方复用（dihY/sol 槽已全部就绪）。
- 编排者验收三件套：① 上表 #print axioms 亲跑；② `git apply --check patch.diff`；
  ③ 一笔 commit（NliBanks18 新文件 + Assembly 接线）。

---

# 件 2 交付（2026-11-17 续：`QZECFIC wt0 sqrt8` 停轮报告）

**结论：停轮（§7.2 止损）。该件不是 corner 配方回放——是区域分裂 + eta 对偶的新结构件。**
本轮完成：结构分析（eta ⟺ deltaX 对偶）、Python 数值证据（c3Main 全盒正、min=角点）、
零 sorry 基石引理三道（NliBanks18 §12，compile39 RC=0/0 err、axioms 恰标准三、
patch_nlibanks18.diff vs 83144d4d apply-check PASS）。

详见 `sqrt8_route_map.md`（银行结构 / 对偶恒等式 / 证书缺口量化 / 三条路线选项）。
Assembly:416 的 `wt0sqrt8 := sorry` 保持原样（未新添 sorry）。请编排者对 §5 三条
路线做决策后排专班。

## 件 2 停轮补充（联合 nlinarith 首探 UNRESOLVED）

路线 (a) 首探在 cell1 处失败：a2 分母的矩形下界（7.65，远角）与 S2-atom 上界反相关，
per-cell 链 −0.0423（真值 +0.0037）。联合 nlinarith（ΔT ≥ 0 三次假设喂入）在
probe10（抽象语境）未闭合；真实语境（NliBanks18 内）待测——见
`sqrt8_route_map.md` §7–8（工作量重估：(a1) hd-耦合单点试探 → (a2)/(a3) 分叉）。
**件 2 转待路线决策**；Assembly:416 sorry 保持。

## 件 2 停轮补充 2（(a1) 实测裁决：败 → 升级用户）

(a1) 真实语境实测（probe_a1.lean，坐标变量+hd 全量+乘积提示全喂）：nlinarith
未找到 hd-耦合组合，a2 ≥ 8.1 未闭合。失败根因（probe_c3k.py 定量）：cell1 的
a2 分母矩形下界 7.65 出现在 ΔT≈0 的 D≥0 邻域，该处 matan(θ2)≈1 使
S2 ≈ 1/7.65 ≈ 0.13 —— 矩形界是紧的；缺口源于 S1/S3 与 S2 的反相关联合
（矩形损失 0.046 >> 角点余量 0.0037）。

**对 (a3) 的预判：按原规格亦败**——matan 级数下界收紧 dih 项（0.9076→0.9199），
但缺口在 S2/a2 切片（a2 = 7.65 处 matan ≈ 1 已紧），级数不触该切片；
nb12 对 SOL 上界的收紧增益 ~0.0009 亦不足。**数学结论：任何 matan 括弧
收紧都不可达；缺口是 S/a 联合结构性的。**

按止损帽规则**升级用户裁决**（前置 (a3)，因数值已证其必败）：可行路线
(a1′) 逐 cell 联合 nlinarith 链（绕过分项矩形，可行性未知，0.5 节试探）/
(c) certtm 解冻 / 挂起 sqrt8 改排产。本轮 §12 基石 + 全部分析文档已交付
（零 sorry，compile39 RC=0）。

## 件 2 最终裁决（(a1) 败 + (a3) 预判亦败 + 分项矩形数学不可行 → 停轮升级）

(a1) 真实语境 nlinarith 实测败（probe_a1）；(a3) matan 级数预判亦败（数值定量：
级数只收紧 matan 因子，不触 a-矩形损失）；**a-公式纠错后的最终定量分析证明
分项矩形证书在该盒上数学不可行**：仅 a-矩形损失 = K1·(Σ1/a_lo − Σ1/a_角点)
= 0.6444·(0.1959−0.1505) = 0.0293，**超角点余量 0.0037 约 8 倍**；压到余量以下
需每坐标切 5–8 段即 125–512 cell，Lean 逐 cell 不可写。

**升级用户三选项**：(i) certtm 解冻（原版 Clusterlp 区间细分路线即为此存在）；
(ii) S·a 联合乘积证书新数学（研究性）；(iii) 件 2 挂起改排产。
数学事实已入档 续1218+：c3Main > 0 全盒为真（min = 角点 0.003745，扫描证实）——
**是证书构造瓶颈，非数学问题**。本轮 §12 基石 + 全部分析文档零 sorry 已交付
（compile39 RC=0/0 err）。
