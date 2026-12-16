# DELIVERY — `ox-leaf-checker-cost-w1`

> 车道 2026-12-04（编排者派发；用户「发」）。目标：**在真实 Ox 叶上实测 per-leaf
> 内核检查器成本**，回答「107 的 CPU 能否落 3× 带」。
> 工作目录 `/tmp/ox-leaf-checker-cost-w1/`；主仓 tracked **零改动**（patch 不落、不 commit）。
> 快照 `~/c17_backup/lane_snapshots/ox-leaf-checker-cost-w1/`（`SHA256SUMS`、0 symlink）。
> Lean 4.32.2（`lean/.lake` 池只读）；单 lean、`nice -n 19`、无 `lake build` /
> `auto_gate.sh` / 地图仪器；未设 agent 超时；未动 certtm / D 层 / 585 基座 / 已落库 checker。

## §0 判词：**CONDITIONAL（PASS，但 per-leaf 27.9–56.5 s ≫ 7 s；107 不在 3× 带）**

1. **两条表示都在内核里 PASS**（真实叶、非退化 y 盒、标准三终端），但 landed packed 栈里
   **只有 tag-11 wide（delegated `dAtanWide` 精确 QI）路径能出值证书**：
   - `half4`（HOL `halfatn⁴`，737 节点）：`slackX_c00_half4 = some true`、
     `slackX_c01_half4 = some true`（最差角点）；
   - `pi4`（kit 补丁，449 节点）：`slackX_c00_pi4 = some true`、
     `slackX_c01_pi4 = some true`。
   （内核给的是 `some true`；slack **数值**由 exact-kit Python 镜像给出——`pi4` 与切树记录
   逐位一致；`half4` c00 slack `+5.51354e-4`、c01 `+1.29359e-4`。）
2. **决定性新负结果（3 条 packed atan 规则里 2 条是"包含性 stub"）**：
   - tag-11 **tight**（`pCheckXT`）：值 7 阶多项式 + **常量导数 caps**
     （`pUnit=[0,1]`、`pPM1=[-1,1]`；`PackedAtanTight.pAtanTightJet`）⇒
     `slack_c00_half4 = slack_c00_pi4 = some false`（内核对）。实测 `c00_pi4` 的
     packed 根 `v.lo=0.012916`（精确 0.013435）、`infl=0.069536`（精确 0.012667，
     **5.5×**）；`slack = −0.0566` vs exact `+7.684e-4`；
   - tag **10**（`pAtanJet`）：值 = **常量 `[-1,1]`**、梯度 `[0,1]`、二阶 `[-1,1]`
     （`PackedJetX.lean:182-186`）⇒ `slackX_*_t10 = some false`（内核 4 条）；
   - 只有 **tag-11 wide（delegated）** 保留真实值/导数通道。
   因此 `ox-ribcyxu` 的「`pCheckXT` 10.96 s/叶」是**包含性检查**，不是值证书成本。
3. **实测 per-leaf（宽路径，check + 值决策两遍）**：
   **`half4` 54.59 s（c00）/ 56.45 s（c01）**；**`pi4` 27.87 s（c00）**。
   107 投影（§5）：`half4` @1.30× 叶数 = **19,676 CPU·h = 19.5× HOL**；
   `pi4` = **10,045 h = 9.95×**。3× 带 per-leaf 预算 8.40 s（@1.30×）/ 4.84 s（@2.27×）
   ⇒ **不在带内**。
4. **pCheckXT vs AtanN wide 的答案**：**AtanN wide（delegated）是 landed packed 栈里唯一
   能出值证书的路径**；`pCheckXT`（tight）与 tag-10 都只是包含性 stub（导数/值通道被
   常量 caps 取代）。`halfatn⁴`（HOL 对齐）把 `|u|` 压到 ≤0.05，但 **wide 分支不因
   自变量小而变便宜**（仍走精确 QI），且多出 288 节点 ⇒ 比 `pi4` 贵 2×；它换来的是
   值余量（c01 slack `+1.29e-4` vs `pi4` 的 `+8.55e-6`，15×）与 HOL 结构对齐。
   `pi4` 的 `|u|≤0.50000661` 越过 tag-11 tight 的 1/2 线（2 节点，
   `tight_c01_pi4 = false`），wide 分支无此限制。

## §1 对象与叶

`nliOx3q1h_n1_i30` 的 HOL 规则 + best2 切树（`hol_split.py`，与
`ox-hol-split-parity-w1` 同源）重跑；y 盒 = x 端点外向开方（1e-30）：

| 叶 | 深度 | kit best2 slack | y1 | y4 | y2/y3/y5/y6 |
|---|---|---|---|---|---|
| `c00` 中深度典型 | 23 | `+7.68416e-4` | [2.52, 2.528189] | [2.6181, 2.626315] | [2, 2.0161] |
| `c01` 最差角点 | 30 | `+8.54856e-6` | [2.52, 2.524097] | [2.646735, 2.65] | [2, 2.008067] |

两叶均在陈述盒 `[2.52,2.53635] × [2,2.46352]^4 × [2.6181,2.6508]` 内；`c01` 是四角中的
全局最小角点（valuedag pilot 点值 `4.1757e-4`）。`pi4` 复现的 kit slack 与切树记录
**逐位相同**（`7.68416e-4` / `8.54856e-6`）。

## §2 三条 atan 表示（全部逐点恒等式）

| 表示 | dih 节点 | 依据 | 节点数 | max atan 自变量 |
|---|---|---|---:|---|
| `half4`（HOL 对齐） | `π/2 + 16·atan(halfatn⁴ t)` | `AtanHalf.atan_halfatn4_eq`（`trig/atn.hl:9-11,57`） | 737 | c00 0.04820 / c01 0.04974 |
| `pi4`（kit 补丁） | `π/4 + atan((t+1)/(1-t))` | 本车道新证 `arctan_pi4_shift` | 449 | c00 0.44859 / c01 **0.50000661**（2 节点） |
| `plain`（负控） | `π/2 + atan(t)` | landed wide | 411 | c00 0.97077 / c01 1.01962 |

节点直方图（c00）：half4 `{0:19,1:6,2:219,3:127,4:229,5:61,6:61,7:2,atan:13}`；
pi4 `{0:19,1:6,2:124,3:136,4:122,5:18,6:9,7:2,atan:13}`；
plain `{0:18,1:6,2:115,3:127,4:112,5:9,6:9,7:2,atan:13}`。
`half4` 比 `pi4` 多 288 节点 ≈ 13 条 halfatn 链（每条 6 节点：sq/add/sqrt/add/inv/mul）：
**+52 sqrt、+43 inv、+107 mul、+95 add**（−9 sub，CSE 后）。

## §3 checker 路径

见 §0.2。补充：wide 分支 `dAtanWide` 在**已 pack 的 QR 端点**（分母 `2^256-1` 量级）上做
19/17 阶 QR 多项式与 QI Hessian 乘积，分母逐步相乘到数千 bit —— 这是 per-leaf 成本的主体
（13 个 delegated atan 节点占主要份额）。

## §4 实测 per-leaf 成本（真实叶，wide 路径）

`bench` = 数据 + 事实（无 checker）基线扣除；每个 bench 文件 = base + 一个叶的
`checkX`（包含性，`pCheckX`）+ `validX`（标准三终端）+ `slackX`（值通道，`pSlackX`）。
`/usr/bin/time -l`，单 lean：

| bench | real s | user s | peak RSS | errors | per-leaf (bench−base) |
|---|---:|---:|---:|---:|---:|
| `base`（555 行数据+事实） | 5.62 | 5.27 | 5.42 GB | 0 | — |
| `one_c00_half4_x`（737） | 60.21 | 59.36 | 10.35 GB | 0 | **54.59 s** |
| `one_c00_pi4_x`（449） | 33.49 | 32.93 | 7.74 GB | 0 | **27.87 s** |
| `one_c01_half4_x`（737，最差叶） | 62.07 | 61.18 | 10.38 GB | 0 | **56.45 s** |
| `one_c00_plain_x`（411，负控） | 28.99 | 28.42 | 7.32 GB | 0 | 23.37 s（`slackX=false`） |

主文件全矩阵（27 个内核判定 + 40 条 `#print axioms` + 数据）：
**471.42 s wall / 469.60 s user / 13.46 GB peak / 0 errors / 0 sorryAx**
（`logs/compile5.time`、`logs/compile5.out`、`logs/axioms_compile5.txt`）。

**成本分解**：每遍 ~28–37 ms/节点（737 节点 ≈ 42 s/两遍、449 ≈ 25 s）。
`half4 − pi4 = +26.7 s/叶` 对应 +288 节点（其中 52 sqrt、43 inv —— sqrt/inv 是
packed 28 通道里最贵的类，每个 ~5–8× 算术节点）。13 个 delegated wide atan 是单点
最贵项（QR 分母膨胀）。两遍（check + value）各算一遍整图 ⇒ **融合可省 ~45%**。

**降本路线（按杠杆排序，均为可执行的数据层/checker 层件）**：
1. **融合 check+slack 单遍**（同一个 `pRuleXWith` fold 同时做 shape/wf 与 root 收集 +
   末端 `dSlackOk`）：~1.8–1.9×（54.6 → ~29 s，π/4 → ~15 s）；
2. **packed 原生 atan（真一阶/二阶括号，`pInvFirst`/`pInvSecond` 风格）**：消掉 delegated
   精确 QI；`pCheckXT` vs `pCheckX` 的 1.69× + 分母膨胀 ⇒ 预期 ≥1.7×（是 3× 带的关键缺件）；
3. `halfatn²` 替代 ⁴（`|u|≤0.25`，值窗余项 `u^20/20 ≈ 4.5e-14` 仍远小于 slack）：−78 节点；
4. 只保值+一阶通道、二阶用每叶证书常量（28→13 通道）：~2×。
1+2+3+4 合计 ≈ 5–6× ⇒ `pi4` 27.9 s → ~5–6 s（可达 8.4 s 带内）；`half4` 54.6 → ~10 s
（仍须在 2 上再省或改用 `pi4` 表示）。

## §5 107 投影

投影因子（split parity 账本）：107 open = 995,048 HOL 叶 / 1,009.58 CPU·h；我们叶数
1.304×（`n1_i30`）… 2.265×（`n1_i7` prep-mirror）⇒ 1,297,542 / 2,253,783 叶。
3× 带 per-leaf 预算：**@1.30× = 8.40 s/叶；@2.27× = 4.84 s/叶**。

| X s/叶 | 4 债 CPU·h | ×HOL | 107 @1.30× | ×HOL | 107 @2.27× | ×HOL |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 6.96 | 2.89 | 2,523.0 | 2.50 | 4,382.4 | 4.34 |
| 8.40 | 8.35 | 3.47 | 3,028.7 | 3.00 | 5,259.0 | 5.21 |
| **27.87**（pi4 实测） | **27.69** | **11.50** | **10,045** | **9.95** | **17,448** | **17.28** |
| **54.59**（half4 实测） | **54.24** | **22.53** | **19,676** | **19.49** | **34,176** | **33.85** |
| 60 | 59.62 | 24.77 | 21,626.4 | 21.42 | 37,563.1 | 37.21 |

（4 债 = n1_i7 1072 + n1_i30 660 + n2_i44 900 + n3_i30 945 = 3,577 叶，HOL 2.407 h。）
逐债 @54.59 s：n1_i30 10.01 h、n1_i7 16.26 h、n2_i44 13.65 h、n3_i30 14.33 h；
@27.87 s：5.11 / 8.30 / 6.97 / 7.32 h。脚本 `logs/projection3.txt`、`logs/bench_table.txt`。

**结论**：实测 per-leaf 是 3× 带预算的 3.3–6.5×（pi4）与 6.5–11.6×（half4）。
`aware` 锥的 2.69×（13,797 叶）按 pi4 实测重算也要 ~9.95× HHOL —— **换表示/换 checker
是唯一杠杆**（§4 的 1+2+3+4）；叶数侧已经没有空间。

## §6 纪律核对

- 主仓 tracked 零改动（`git status` 仅车道前既有 3 个 ` M docs/...`）；patch 不落、不 commit。
- 零新增 `axiom`/`sorry`/`admit`/`native_decide`；未改任何陈述/定义/已落库 checker。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；编译全程单个 lean、`nice -n 19`；
  峰值 RSS 13.46 GB（加 2 条 LP 车道 ≈ 17 GB < 24 GB），pressure 全程 1。
- 池：所有 `lean <file>` 均无 `-o`，未写任何 olean（`find … OxLeafCost*` = 0）。
- 未设 agent 超时；未动 certtm / D 层 / 585 基座。

## §7 交付物

| # | path | 内容 |
|---|---|---|
| 1 | `lean/Kepler/Text/TaylorCert/OxLeafCostHalfatn.lean`（788 行，纯新增） | 2 叶 × 3 表示 DAG + tag10 变体 + `pCheckXT`/`pCheckXTNo`/`pCheckX`/`pSlack`/`pSlackX` 内核判定 + 标准三终端 + `arctan_pi4_shift` |
| 2 | `patch.diff` | `a/lean/... b/lean/...`，`git apply --check` PASS @`57a5230d9` |
| 3 | `probe/` | 叶选取（`dump_paths.py`/`hol_split.py`）、DAG 发射器（`emit_ox_leaf.py`/`emit_lean_leaves.py`）、kit 只读副本 |
| 4 | `bench/` | base + 5 个单叶 bench（复现 §4 的命令与源码） |
| 5 | `logs/` | 全部原始输出（叶路径、DAG 统计、compile5、bench、patch-check） |

## §8 复现

```
python3 -I probe/dump_paths.py c00 && python3 -I probe/dump_paths.py c01
python3 -I probe/emit_lean_leaves.py
cd lean && /usr/bin/time -l nice -n 19 lake env lean \
  /tmp/ox-leaf-checker-cost-w1/lean/Kepler/Text/TaylorCert/OxLeafCostHalfatn.lean
sh /tmp/ox-leaf-checker-cost-w1/run_bench.sh
python3 make_bench_table.py
```
