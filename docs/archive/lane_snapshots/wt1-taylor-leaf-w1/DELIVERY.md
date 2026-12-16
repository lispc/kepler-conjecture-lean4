# DELIVERY — wt1-taylor-leaf-w1

派单 HEAD：`9c1fbfe7`（基线）。状态：**BUDGET_EXHAUSTED（agent 预算耗尽，按 §7.2 口径；
非数学 NO-GO、非方法判死）**。已覆盖/未覆盖逐项列明；全部数据与方法可复跑
（`scripts/`、`out/`、`CHECKPOINT.md`）。

## 1. 三数（本车道唯一缺口数字）的现状

**未取得完整单叶定理的编译三数**（见 §5 未覆盖）。已取得的 Lean 侧实测数：

| 项 | 实测 | 口径 |
|---|---|---|
| import+基础 tactic 基线（Probe1：import LeafContract+Gamma4Val+ArctanSeries + 6 组区间/级数探针） | **162.5 s 墙钟 / 5.59 GB 峰值**（首次全量）；复编 7–16.5 s / 5.59–5.61 GB（olean 缓存热） | 三槽 guard + memlim 12GB + `/usr/bin/time -l`，2026-11-24 |
| 岛 | 98 oleans / 552,733,992 B，复制式零 symlink | `sync_island.py` |
|  tactic 结论（探针实证） | ①`norm_num` 可闭**小** ℚ interval 树（单 op/字面量目标）；②~20 op 深树一击 `norm_num` **卡死**（"typeclass instance problem is stuck"）；③`decide` 不能 delta-展开普通 def（`m12.hi.blt` 卡住）；④**生成器范式 = 每节点「归约分母字面量 + 等式引理」**，子节点等式作 simp 重写——本车道已写明，唯字面量归约形与 `norm_num` 输出的逐位一致尚差一步（探针 20:29 residual，见 §5） | `logs/Probe.log` 三轮 |

## 2. 规格发现（已采纳）

1. **冻结 LeafContract 不可居住**：`selectedLo` 两分量坐 `Wt1C2Data.box` 闭域边界
   ⇒ 开 U 矛盾 ⇒ `SelectedLeafEvidence` 全类型族空。编排者亲验定案，
   DEF-FIX `wt1c2-opendomain` 已获用户批并开工（章程
   `docs/def-fix-charters/wt1c2-opendomain/CHARTER.md`）。本车道上报触发。
2. **两处底座件用法的实质发现**（供修复车道/Phase B 用）：
   - 冻结合同消费的 `second[1][1]` 若用 `Bounds.lean` 组合子传播（interval jet 全盒
     传播），D11 上端**无法过零**（最松 [+5.29]；修 antitone 相干后仍 [+0.0068]）——
     组合传播的 dependence-loss 是结构性的；
   - **可行路线 = 塔式显式 `w1F2` 公式的扁平区间求值**（本车道已数值打通，
     见 §3），配合 2³ 子盒划分取 hull。这正是原版 taylor_bound 的形态
     （中心点 + Hessian 包络），Phase B 应按此形态建 Lean 链。

## 3. Python 侧精确镜像（已闭环、可复跑）

`scripts/leaf_mirror.py`（`PYTHONHASHSEED=0`，全精确 Fraction）：

- **W1 重跑复现**：15873 = 60 pass/59 glue/depth 9/178 evals，15874 = 57/56/15/169
  （与归因车道逐 eval 一致）；全部终端盒（精确有理 x 空间）+ pass margin 落盘。
- **matan 紧 enclosure**（全部精确分母+精确余项符号）：antitone 端点相干
  （`nb12w_matan_strictAntiOn`）+ 交变级数 direct/w/u 三形式
  （arctan(√t)=π/4±arctan(w) tan-subtraction 恒等式；π 括号 `g4v_pi_bounds_d8`）。
- **单调角点收紧**：Δ、d4A、d4B、d4C、aA、aB、aC 在 (y4,y5,y6) 上符号单调
  （塔内 `w1aA_pos` 同款 nlinarith 模式），角点精确求值。
- **结构化二阶导 + 展开式取交**：t/g/W 二阶导按乘积形式（u = A^-2 等）求值，
  与展开单商式各取交（不同 phantom 相互剪枝）。
- **转录 bug 修正 3 处**（d4AD 多乘 3、g-slot u' 多乘 A、t-slot v'' 项 64→128），
  修正后全 slot 对中心点数值微分逐点验证 OK。
- **D11 结果**（扁平 w1F2 + 2³ 子盒 hull）：
  - 15874/LLLLRLRLR（depth 9，**pre-fix 可居住**）：**[−0.07788, −0.02340]** ✓
  - 15874/LLLLRLLRLLRLLL（depth 14）：[−0.06453, −0.04333]
  - 15874/LLLLRRLL（depth 8，**D11 margin 最薄 0.0154**，y5=2 贴面）：
    [−0.08521, −0.01542]（**post-fix** 可居住）
  - 20/117 终端 post-fix 可居住且 D11 < 0（`out/interior_ranking.json` 全表）。

## 4. 附录 A —— 内叶余量（修复章程供料）

15874 的 4 片 **pre-fix 内叶**（selectedLo−域界 精确余量；y4 余量全部 =
2hminus−2.4635 = 8.844e-06，即域边界间隙本身）：

| path | y4 余量 | y5 余量 | y6 余量 |
|---|---|---|---|
| LLLLLRR (d7) | 8.844e-06 | 1.806e-02 | 3.207e-02 |
| LLLRLR (d6) | 8.844e-06 | 3.596e-02 | 3.207e-02 |
| LLRRL (d5) | 8.844e-06 | 3.596e-02 | 6.364e-02 |
| LLLLRLRLR (d9) | 2.841e-02 | 1.806e-02 | 1.610e-02 |

显式 U（生成器 `scripts/gen_c2data.py` 半成品）：叶盒 ±1e-6 有理开盒，
严格内缩于域盒（LRLRLRLR 例：u4∈(2.491913507, 2.5059976)、
u5∈(2.018058914, 2.035960636)、u6∈(2.016097303, 2.032068079)，
cut 余量 0.0140，域界余量全部为正）。y5=2 贴面叶（如 LLLLRRLL）pre-fix 不可居住、
post-fix 由「U 外扩 ε」覆盖——章程 §3.4 一致。

## 5. 附录 B —— 597 终端可居住比（Phase B 架构输入）

**m4=1 区（本车道全量重跑）**：f1 终端 117（60+57）；pre-fix 内叶 8（6.8%）；
Δ>0 114（97.4%）；post-fix 可居住（U±ε 三正性 + cut + Δ>0）117 之 20 且其中 20/20
D11<0（2³ 子盒扁平求值）。**贴面叶占比 ~93%（pre-fix），修复后基本全部可居住**——
与编排者「修复紧迫级」判断一致。m4=0 区（15866–15872，未在本车道重跑范围内）
按同一判据需另跑 `scripts/dump_terminals.py --leaves 15866,...,15872`（脚本已就绪，
~100 s CPU），**未跑**（预算）。

## 6. 未覆盖（按 §7.2 列明）

1. **单叶 Lean 定理未落地**——需要：matan enclosure kit（arctan 级数正侧伴随引理
   ~2 个 FTC 一页纸 + w 形式桥 ~60 行）+ ~40 slot 区间等式引理（生成器范式已探明，
   唯「字面量归约形 == norm_num 输出形」细节未闭，探针 20:29 residual）+ 2³ 子盒
   链装配 + 编译迭代。全部设计、数据、范式已在本快照，接手即可续。
2. SelectedLeafEvidence 完整记录（loose slots 组合 jet + UnaryBox 套件）未开工
   （§2 发现其非 D11 路径必需；D11 定理可经 `partial2_w1F3_eq_w1F2_of_data` 桥
   直达）。
3. 第二片叶（典型/margin 最薄片）未编译——候选与数据齐（§3/§4）。
4. m4=0 区 597 统计未跑（脚本就绪）。
5. c2data 生成器 `gen_c2data.py` 半成品（U/角点/引理骨架已写，三步下降引理
   `sorry` 未闭——**该文件未进 patch**）。

## 6b. 探针落库件（唯一 Lean 交付）

`lean/Probe1.lean` → `Kepler.Text.TaylorSecond.Probe1`：**RC=0、error=0**、
`#print axioms m12_eq = [propext, Classical.choice, Quot.sound]`（恰标准三，2026-11-24
编排者可亲跑复核）。内容 = 生成器范式实证：`norm_num [子 def, QInterval.mul]`+`rfl`
闭归约分母字面量等式（interval-op 等式引理）。复编实测 **5.4–7.7 s / 5.59–5.71 GB**
（time -l，含 lake env）。三数里「行数」：探针 66 行（热）+ 首编 import 基线 162.5 s。

## 7. 复核方式

```bash
cd ~/c17_backup/lane_snapshots/wt1-taylor-leaf-w1
shasum -a 256 -c SHA256SUMS
PYTHONHASHSEED=0 python3 -I scripts/leaf_mirror.py        # 排名表复跑 (~2 min)
PYTHONHASHSEED=0 python3 scripts/dump_terminals.py --leaves 15873,15874  # 重跑复现
```

零新增 axiom/sorry/native_decide；patch.diff 唯一 Lean 文件 = 探针诊断模块
（RC=0、恰标准三、`git apply --check` 可过；纯新增 diff，无既有模块改动）；主仓 tracked 零改动；
冻结件零改动；未跑 lake build/auto_gate/全树；未派 subagent；未设超时；
memlim 12GB + guard 三槽协议全程（两次撞满均按协议报编排者，未杀他车道进程）。
