# DELIVERY — `wkguesb-guard-split-w1`（WKGUESB centered order-2 TM · G2 复测）

日期：2026-12-02。车道：`wkguesb-guard-split-w1`。工作目录 `/tmp/wkguesb-guard-split-w1/`；
快照 `~/c17_backup/lane_snapshots/wkguesb-guard-split-w1/`（DELIVERY / Evidence / lane_scripts.diff /
scripts / data / lean / leanbuild / logs，0 symlink）。
主仓 tracked 文件零改动（起止 `git status --porcelain` 为空；HEAD `973df4151`）；certtm 未触碰；
无 `lake build` / `auto_gate.sh`；零新增 `axiom`/`sorry`/`admit`/`native_decide`；无 `exec` 起 lean。
**patch.diff：无（主仓零源码改动，无可 apply 的 lean/ 补丁）；车道侧源码差异 = `lane_scripts.diff`
（a/scripts/… b/scripts/…，仅供审阅，不对主仓 apply）。**

## 0. 判词

**G2 strict FAIL → 按 PARITY_CARD「G2 两轮不达 ⇒ WITHIN-BAND + ERRATA」降级（不写成数学 NO-GO）。**

| 闸 | 结果 | 关键数字 |
|---|---|---|
| **G1 正确性** | **PASS（并修复了 pilot 的 C 侧缺陷）** | 两片真实叶证书 `#print axioms` = `[propext, Classical.choice, Quot.sound]`、0 `sorryAx`；修正 atan 二阶系数后，batch 中 **7,913/7,913 个 F2b 叶全部闭合**（7,915 盒 = 2 根 + 7,913 叶；根盒 0 开、4025 invalid，预期）；B1/B2 重剖树全部叶 C/tm3 闭合判定 **17/17、18/18 一致** |
| **G2 紧度** | **FAIL（strict）→ ERRATA 降级** | 19 盒复现：16 盒 fat 32.5–33.8 / λ 0.375–0.393（hull+div-slack），3 盒 clean-marginal fat 2.007–2.067。div 修复消 slack（ns 3→0）但 hull 仍在，fat 64–78 / λ 0.30–0.39；**hull 守卫盒的 guard 曲面真实穿过盒子**（B1 条件真区间 [−12.77, +0.4835]，2/2128 采样点为正；B2 [−12.2, +2.056]，14/2128 为正），轴对齐盒分裂无法判定该 guard；实测分裂使 fat 33→137.7（8 次 peel）→270–273（6 轴 shatter），**方向相反**；C G2 模式单盒 G2MAX=8 爆到 256 叶、255 叶 fat 2.8–6.7，仍无 ≤2。分支级（析取）证书原型把每 case fat 压到 1.41–2.20、全部 case lb>0.087，但 λ 双 case 呈 trade-off（负 case λ≈0.006 但 fat 1.9–2.2；正 case fat 1.4–1.7 但 λ≈0.24–0.29），无 case 同时满足两闸 |
| **G3 叶数/墙钟** | **PASS（大幅优于闸）** | 修正后重剖：B1 F2b 4,024 → **17 叶（0.0042×）**，B2 3,889 → **18 叶（0.0046×）**，合计 35/7,913 = **0.0044×**（闸 ≤0.6×）；C 重剖 0.71/0.72 s，batch 151.3 s，RSS ≤1.59 GB |
| **G4 单叶 olean** | **PASS（探针回填）** | 真实叶 olean **167,648 B / 168,488 B**（修正后数据；共享 checker 141,768 B）；叶编译 0.85–1.20 s、669 MB RSS。证书内容 37 有理 ≈0.7–1.2 KB → olean 开销 ≈150–240×，D4/SD-1 结构性差距不变 |

## 1. 19 盒复现（`data/outliers_g2.json`，与 pilot `measure_cl.json` 逐值一致）

pilot 的样本 = B1/B2 centered recut 在绝对 depth 18/20 的叶（37/45 个），>2 共 19 个：

| # | 树 | recut 行 | 绝对深 | fat_c | λ_c | nh | ns | 类别 |
|---:|---|---:|---:|---:|---:|---:|---:|---|
| 1 | B1 | 64 | 18 | 32.841 | 0.382 | 3 | 3 | hull+div-slack |
| 2 | B1 | 66 | 18 | 33.103 | 0.375 | 3 | 3 | hull+div-slack |
| 3 | B1 | 67 | 18 | 2.045 | 0.006 | 0 | 0 | clean-marginal |
| 4 | B1 | 74 | 18 | 32.721 | 0.379 | 3 | 3 | hull+div-slack |
| 5 | B1 | 75 | 18 | 2.007 | 0.006 | 0 | 0 | clean-marginal |
| 6 | B1 | 84 | 18 | 32.865 | 0.376 | 3 | 3 | hull+div-slack |
| 7 | B1 | 87 | 18 | 32.506 | 0.376 | 3 | 3 | hull+div-slack |
| 8 | B1 | 100 | 18 | 32.730 | 0.377 | 3 | 3 | hull+div-slack |
| 9 | B2 | 76 | 18 | 33.807 | 0.386 | 3 | 3 | hull+div-slack |
| 10 | B2 | 78 | 18 | 33.445 | 0.388 | 3 | 3 | hull+div-slack |
| 11 | B2 | 79 | 18 | 33.204 | 0.392 | 3 | 3 | hull+div-slack |
| 12 | B2 | 86 | 18 | 33.699 | 0.387 | 3 | 3 | hull+div-slack |
| 13 | B2 | 87 | 18 | 33.456 | 0.387 | 3 | 3 | hull+div-slack |
| 14 | B2 | 89 | 18 | 33.109 | 0.391 | 3 | 3 | hull+div-slack |
| 15 | B2 | 100 | 18 | 33.553 | 0.388 | 3 | 3 | hull+div-slack |
| 16 | B2 | 101 | 18 | 33.309 | 0.386 | 3 | 3 | hull+div-slack |
| 17 | B2 | 103 | 18 | 32.972 | 0.391 | 3 | 3 | hull+div-slack |
| 18 | B2 | 116 | 18 | 32.837 | 0.393 | 3 | 3 | hull+div-slack |
| 19 | B2 | 117 | 18 | 2.067 | 0.006 | 0 | 0 | clean-marginal |

**人口修正（ERRATA 2）**：全树另有 **4 个 closed 叶在 d19 带同型 ns=3**（B1 行 62/63 fat 35.45/35.12、λ 0.467/0.473；B2 行 74/75 fat 41.96/40.88、λ 0.436/0.450）。它们不在卡的 d18/d20 抽样闸内，但属同一缺陷，本文一并处理（共 20 个 hull+div-slack）。

## 2. 根因与修复

### 2.1 div-slack 的真实成因（ERRATA 3：pilot 的“theta^4 尾在 g0→0 爆炸”判断有误）

- 每个 outlier 有 3 个 division 落入 range fallback。trace 显示失败分母 **g0 = −66.567（负）**、`U(Ps)+eps = 4.03`、**S/|g0| = 0.061**；即级数本身收敛，是 `tm_unary` 要求 `g0 > 0` 而拒绝。
- 修复（保持 Makino–Berz 语义）：`1/B = −1/(−B)`。C 侧与 Python 侧同改；`S < |g0|` 由已有的“值域不跨零”检查蕴含。
- 效果：ns 3→0；hull 证书 eps B1 0.1618→0.1309（−19%）、B2 0.1649→0.1418（−14%）；但 fat 由 33 升到 **64–78**（因 div 修复同时改变了 f0/g，使采样 rem1 变小），λ 0.375–0.393→**0.297–0.386**，仍远大于 1/30。**div 尾不是 G2 的堵点。**

### 2.2 hull 守卫：guard 曲面真实穿过盒子，轴分裂不可解

- 3 个 reachable undecided guard（B1 id 03/30/41；B2 id 06/24/45，各为同一条件表达式在三处 summand 的副本）。
- 条件真值域（2,128 点：128 角 + 2,000 随机）：B1 **min −12.77 / max +0.4835（2 个点为正）**；B2 **min −12.2 / max +2.056（14 个点为正）**。零集确实穿过盒子，**任何轴对齐子盒的闭包只要含零集就无法判定 guard**。
- 实测分裂方向与目标相反：
  - Python peel（div 修复开，8 次 guard-sensitive 单轴）：eps 0.1163→0.0505、fat **33.1→137.7**（真实 rem1 缩小得比 hull eps 快）。
  - 残余曲面 cell 的 6 轴 shatter（64 子盒）：58 个 clean（eps≈2.4e-6，fat **1.69**），**6 个曲面 cell fat 270–273**。
  - C G2 模式（reachable-hull/ns/fat 触发 + 全 7 轴打分选轴）单 outlier、G2MAX=8：**511 节点 / 256 叶，255 叶 clean 但 fat 2.8–6.7，1 叶 rh>0**；预算耗尽仍无 ≤2。
- 结论：**单多项式 hull 证书下，guard-cut 叶的 fat 不可能压到 ≤2**；唯一可行方向是支级（析取）证书。

### 2.3 guard-sensitive 分裂与支级证书原型

- C 侧新增 `G2=1` 重剖模式：触发 = closed ∧ (ns>0 ∨ 可达 hull>0 ∨ fat>1.9)；选轴 = 对 7 轴各评两个子盒（score：clean 优先，再最小化最坏 eps）；`G2MAX` 限额外层数（默认 8）；同时把“可达 hull”与“不可达 hull”分开（pilot round-2 的 4,407 叶爆炸根源是 `nh` 把不可达 hull 也计入）。诊断 fat 用 128 角 + 512 确定性内点的 double 采样，与 Python 定义同型。
- **支级（析取）证书原型**（`scripts/branch_cert.py`，tm3 Python 参考）：对 k 个 reachable undecided guard 枚举 2^k case，每 case 强制分支、仍用同一盒求 order-2 证书；逐点 `f = case_σ`，故 `f ≥ min_σ lb_σ`；fat 用各 case 自己的 (f0,g) 与平滑 case 函数的采样 rem1。
  - 20 个 hull+div-slack 盒 × 8 case：**全部 case 闭合**（min lb 0.0873–0.1197）；
  - 每 case fat **1.41–2.20**（中位约 1.6–1.7）；正 case fat 1.4–1.7、λ 0.24–0.29；负 case fat 1.9–2.2、λ 0.0060–0.0065；
  - 3 个 guard 条件相同 ⇒ 6/8 case 实际为空，需再做区间可行性过滤（本轮未实现，计入 UNRESOLVED）。
- 3 个 clean-marginal 盒沿最宽轴一次二分即达标：子叶 fat **1.78–1.85**、closed、eps 3.7e-4–4.6e-4。

### 2.4 **重大 ERRATA：pilot `centered.c` 的 atan 二阶系数缺陷（被复现并修复）**

- `tm_unary` atan 的 d2 写成 `−1/(g0·t²)`，正确为 **`−g0/t²`**（t=1+g0²）。最小探针 `atan(x), x∈[0.25,0.35]`：Q1 实测 **2.8056**，真值 **0.2525**（g0=0.3）；复数盒 node1 的 P2 对角/双线性系数整体错 10–11×，与 Python tm3 不符。
- 影响：pilot 的 C 证书（含两片 Lean 叶的 Q/B）全部携带错误二次块，eps 被放大 ~10×（LeafRecut1 eps 0.0210→7.1e-5，296×）；pilot 的 708/1,255 叶树与“50 个硬盒不闭”均建立在此缺陷上。
- 修复后：batch 7,915 盒 closed **7,863→7,913**（50 盒新闭，0 回归；7,799 盒 eps <0.5×，无一 >1.5×；只剩根盒 0 开、4025 invalid）；B1/B2 重剖 **17/18 叶**（原 708/1,255）；两片 Lean 叶已按修正数据重生成并重编译。
- **这是 G1 正确性修复，不是 tightness 修饰**；pilot 的 C 侧结论按本 ERRATA 作废（Python tm3 一侧一直正确）。

## 3. G1/G3/G4 回归（实测）

- **G1**：`CenteredCheck.olean` 141,768 B；`LeafBox1`/`LeafRecut1` 重生成后 `#print axioms` 均为
  `[propext, Classical.choice, Quot.sound]`，0 `sorryAx`；olean **167,648 / 168,488 B**；
  墙钟 1.20/0.85 s、RSS 669 MB。C↔tm3 判定：B1 17/17、B2 18/18 全部一致（含 guard 决策）。
- **G3**：修正后 B1 4,024→17（0.0042×）、B2 3,889→18（0.0046×）；全部叶 C 闭合，B1/B2 重剖 0.71/0.72 s。
  原闸 ≤0.6× 大幅满足；按此比例全盒外推远低于 1,045 CPU·h 闸（但 G2 未过，不外推为交付结论）。
- **G4**：见 §0 表；数据源 = 修正后 `cert` 输出（50 位十进制），Python 转精确有理回检。
- **边界（必须连读）**：kernel 证明的仍是地面算术闭包 `leafOK = true`（f0 − env − eps > 0）；
  TM 语义/ite 析取语义的健全性桥未形式化（与 pilot 相同的 UNRESOLVED，见 §6）。

## 4. 预算与合规

- 计算：C batch 151.3 s / 1.58 GB RSS；固定重剖 0.71/0.72 s；Python 测量（19 盒复现 52 s、20 盒×8 case 支级证书 97 s、div 后测 ~60 s、peel 85 s、6 轴 shatter 38 s）；Lean 3 次编译 <3.2 s。合计 <15 CPU·min，无 PAUSE_COST/BUDGET_EXHAUSTED。
- 并发：全程 ≤1 lean（本车道）；主仓 `.lake` 只读、未建 60 GB 池（磁盘仅 3.4 GiB 可用；主池 5 条 pre-existing symlink 未触碰，见 Evidence §1）；工作目录/快照 `find -type l` = 0。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；无 `exec` 起 lean；certtm 未触碰；585 基座零改动；不复算 `bb_arb` 农场（只读 recon dump）。

## 5. ERRATA（本车道实测）

1. **`centered.c` atan d2 缺陷**（§2.4）：pilot C 证书二次块错误；影响 pilot 的 G1(b)、G3 叶数、两片 Lean 叶数据。已修复+重生成；pilot 的 C 侧数字作废，Python tm3 数字不受影响。
2. **19 盒人口**：全树还有 4 个 d19 closed 叶同型 ns=3（§1），卡的 d18/d20 抽样漏计；本文按 20 个 hull+div-slack 处理。
3. **div-slack 成因**：不是 theta 尾爆炸（实测 S/|g0|=0.061），而是负常数分母被 `tm_unary` 拒绝；`1/B=−1/(−B)` 修复。
4. **G2 的 hull 盒不可达**：guard 曲面真实穿盒（B1 2/2128、B2 14/2128 正点），轴对齐分裂只会把 fat 推向 137→273；卡设想的“guard-sensitive 分裂”在单多项式 schema 下不可实现，必须走支级/析取证书。
5. **G2 阈值与自然底噪**：3 个无 guard 的 clean 盒 fat 2.007–2.067，本身已略高于 2.0；fat_c 是 640 点采样诊断，边界值 2.0–2.2 处于采样/盒形不确定性内。卡的 ≤2.0 目标略低于该方法在 d18 的自然比值。
6. **pilot 的“50 个硬盒不闭”主要是 atan 缺陷**，不是 hull/div 的固有困难；修正后 7,913/7,913 个 F2b 叶单盒闭。

## 6. UNRESOLVED / 下一步

1. **支级证书落地**：把 `branch_cert.py` 的 2^k case 证书写进 C emitter + Lean checker（每叶多份 f0/A/Q/B/eps，闭包 = min_c lb_c）；先加 guard 区间可行性过滤（同条件 ⇒ 2 个 case），再处理正 case 的 λ 口径（按 case 活跃子域计账）。
2. **λ_c 口径**：hull 证书 div 修复后 λ 0.30–0.39；支级负 case λ≈0.006（过）、正 case λ≈0.24（不过，但该 case 只在曲面附近小片活跃）。需要卡/编排者裁定“支级 λ_c”定义（整盒 vs 活跃子域）。
3. **G2 的最终判定仍建议按严格口径 FAIL**：本轮（第二轮）未达 fat≤2 ∧ λ≤1/30；若接受支级 schema + 一次盒分裂，预计可将负 case fat 压到 ≤2、正 case λ 需重新定口径后再评。
4. **语义桥**（pilot 遗留）：order-2 TM 与 ite 析取语义的 Lean 形式化未做；kernel 只证地面算术。
5. **D4 打包**：单叶 olean 167–168 KB vs 证书内容 ≈1 KB，仍需多叶打包/共享模块。
