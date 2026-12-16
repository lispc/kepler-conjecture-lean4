# DELIVERY.md — lp-recipe-pilot-w1

> 车道：`lp-recipe-pilot-w1`（2026-12-01 收线）。任务 = R1 recipe 路线首发 Lean pilot
> （按 `~/c17_backup/lane_snapshots/lp-r1-recipe-recon-w1/RECON.md` §4.2–§4.4，
> 相 A + 相 B，用户明批）。Lean 4.32.2（`.lake-432` 池口径）、/tmp 岛、主仓 tracked
> 零改动（收尾 `git status --porcelain` 为空）、零 `lake build`/auto_gate/certtm/
> 地图仪器、零新增 axiom/sorry/native_decide、永不设超时。
> 快照：`~/c17_backup/lane_snapshots/lp-recipe-pilot-w1/`（DELIVERY.md + Evidence.md +
> patch.diff + gen/ + src/ + scripts/ + logs/ + SHA256SUMS；0 symlink）。

## 0. 一句话结论

**相 A 全闸 PASS**：sample_00（easy_4.dat #58 t0000）的 95 行 recipe 在公共规模
（约束行 ×10^p、界/目标行原样、lnsum 行 10^{3p}）下，150 列全归零 + rhs 和 = −51,786,948 < 0，
内核 `farkasCheckCol` decide 通过（decide 核心 ≈ 6.4 CPU·s），`#print axioms` =
标准三、零 sorryAx；`checkRecipe_sound` 应用与 rowsValid-假设组合定理同面。
**相 B（G5 spike W1/W2/W3）真证落件**：156 行 Lean（零 sorry），W1 list 层 +
W2 常数近似层 + W3 外向取整桥 4 族全部标准三。**STOP-EVENT 一枚（RSS 维度）**+
**D5 原始 CPU·s 5.1×（超 3× 带，判定交编排者）**+ **D3 字节 33×（设计差记录）**——
均只记数据点不判数学（§7.2）。**勘误一枚**：azim_sum(_neg) 的 .dat 实例下标语义
（sample_00 上代数强制 index 0 → node 4；builder 侧根因 UNRESOLVED，量产前须 ex1 复验）。

## 1. 相 A 结果（对象 = sample_00：easy_4.dat #58 t0000，p3，95 实例行）

### 1.1 闸状态

| 闸 | 结果 |
|---|---|
| decide PASS | ✅ `sample00_check : checkRecipe sample00 = true := by decide`（rc=0） |
| wall ≤ 60 s | ✅ 全文件 54.24 s（含 Mathlib.Tactic import ≈ 3.58 s + olean 装载 + elaboration）；decide 核心 ≈ 6.4 s（见 Evidence §2.2） |
| `#print axioms` | ✅ `sample00_check` / `sample00_unsat` / `sample00_contravening_false` 全部 = `[propext, Classical.choice, Quot.sound]`、零 sorryAx（logs/probe_final.log） |
| 假设变量不进 axiom 面 | ✅ `hrows` 是 `sample00_contravening_false` 的显式假设变量（∃ w, MainRowSat ∧ RowsSatisfy），axiom 面仍标准三 |
| 主仓 tracked 零改动 | ✅ 收尾 `git status --porcelain` 空；patch.diff `git apply --check` PASS |
| 位宽对账（PARITY 数据点） | ✅ 实测最大操作数 33 bit ≪ 理论 B_own = 75 bit（RECON §3.1 上界式）；残差 26 bit；见 Evidence §4 |

### 1.2 实测记录（wall / RSS / olean）

| 项 | wall | CPU | RSS | 产物 |
|---|---|---|---|---|
| 全文件（import+elab+decide） | 54.24 s | 53.24 s | 6.25 GB | LpRecipePilotW1.olean = 6,621,568 B |
| decide-only（import olean + 新 decide） | 10.02 s | 8.18 s | 5.88 GB | probe_decide.olean = 5,984 B |
| import 地板（import + #print） | 3.58 s | 1.80 s | 5.47 GB | — |
| **decide 核心（扣除 import 地板）** | **≈ 6.4 s** | **≈ 6.4 CPU·s** | ≈ 3 GB（边际） | — |

### 1.3 STOP-EVENT（RSS 维度；照工单口径只记数据点）

工单闸线「decide 超 60 s **或 RSS 超 3 GB** → STOP-EVENT 记数据点，不判数学」。
实测：**RSS 维度触线**（全文件 6.25 GB、decide-only 5.88 GB > 3 GB；其中
Mathlib.Tactic import 基线即 2.9–4.6 GB——对照 logs/compile_b_* 同池基线 2.9 GB；
decide 边际 ≈ 3 GB）。**wall 维度未触线**（54.24 s ≤ 60 s；decide 核心 6.4 s）。
数据形状判读：RSS 超闸主要是 import 常驻（池口径固有），非行系统本身；
decide 核心的边际 RSS ≈ 3 GB（150 列 × 96 行 = 14,400 cells 的内核 Int 求值 +
List.getD 游走）。消除候选（复测点，不承诺）：① 探针只 import `Kepler.Text.LP.LPFarkas`
（不拖 Mathlib.Tactic 全家）；② 行字面量按稀疏存（26/150 非零密度 ≈ 20%）；
③ decide 前先 `norm_num`-free 的恒等预化简。**数学维度零影响**（§7.2）。

### 1.4 D5 原始对账（PARITY CARD 回填；判定交编排者）

- HOL 参照：1.25 CPU·s/终端 @2005（formal_lp/README.txt:67 ÷ 43,078）。
- 我方 decide 核心 ≈ 6.4 CPU·s（Apple Silicon 2023 级，单 lean）。
- 原始比 ≈ **5.1×**（> 3× = OVER-BAND 按卡片口径原文）；硬件非同代
  （RECON D5 注记 [EST 10–25×/核]），硬件折算后方向不定——**不自批任何带级判定**，
  数据交编排者裁决。消除计划候选（上节 ①②③）+ 复测点（decide 内核单独计时 harness，
  下一车道）；「单调不恶化」未触发（本车道为首测基线）。

### 1.5 D3 源码字节（STRUCTURAL-DIFF 记录）

本 pilot 的 Lean 字面量 = **展开后的行系统**（96 行 × 150 列稠密列存，50,912 B），
vs HOL 参照 ~1.5 KB/终端的 **稀疏 recipe**（族,下标,int64）×refs + bounds + p。
设计差异非成本差异：HOL 侧行系统由 `compute_all` 现算不落盘；我方量产形态 =
recipe 字面量（≈KB 级）+ G5 桥代码（共享，摊销）——本 pilot 为了算术探针先行
展开了行。D3 判 `STRUCTURAL-DIFF`（可实现下界 = recipe 字面量本身，≤1.2× 满足），
量产口径不展开行。

## 2. 相 B 结果（G5 spike：W1/W2/W3 最小切片；零 sorry）

`src/LpRecipeG5W1.lean`：156 行，编译 2.39 s / 2.99 GB / olean 652,040 B，
9 个声明 `#print axioms` 全 = 标准三（logs/probe_final.log）。

### 2.1 W1/W2/W3 行数实测表（回填 RECON §1.4）

| 工作项 | 实测（本切片） | 内容 | RECON [EST] | 口径注 |
|---|---|---|---|---|
| W1 list 函数层 | **56 行 / 15 声明**（函数层 ≈24 代码行，图无关；图字面量 + decide 结构事实 ≈31 行/图） | list_pairs/list_of_darts/list_of_faces/list_of_elements/darts_k/节点 dart 过滤 + faces00 全部结构事实（54/36/8/10 darts、13 节点、node dart 表） | 400–800 | 函数层一次性摊销全库；EST 含语义变量组（azim_list 等）——那部分归 G5 语义层（未测，见 §3 U2） |
| W2 常数近似层 | **33 行 / 4 声明**（p=3 所需全常数） | π 6 位界（Mathlib pi_gt_d6/pi_lt_d6）+ sol0 精确十进制 ⇒ 2π/π/sol0/π+sol0 的全部 floor/ceil 事实（乘积/加法形，零除法引理） | 300–600 | 实测 ≪ EST：Mathlib 现成 π 界使「近似层」退化为有理界算术；×5 精度 + 其余常数（h0/sqrt8/rho218/tgt）外推仍 ≪ 300 |
| W3 head 桥（外向取整） | **42 行 / 6 声明**（4 族桥） | rho_def 桥（15 行，最复杂：恒等式+ln 界+t 界）、azim_sum(±) 桥（各 4 行）、tau4 桥（3 行） | 300–600（W3 项）/ W5-W8 另计 | **关键定标**：算术桥层每族边际仅 3–15 行；G5 的真正 bulk = 桥的语义实例前提（`computeRow_sound` 的内容：fan 恒等式每族一条）= G5 语义层，未移植未测（U2） |

### 2.2 对 RECON §1.4 的回填建议（交编排者）

1. W2/W3 下修：常数近似层 + 算术桥层实测 ≈ 75 行（p3 切片），量产 ×5 精度
   ×常数面 ≈ 数百行，仍在 EST 带内偏下沿。
2. W1 拆两层：**函数层**（实测 ≈24 行，一次性）+ **语义变量层**
   （azim_list 等在 fan/iso 上的定义与恒等式——HOL lp_ineqs_defs.hl 的实质），
   后者 = G5 真正成本驱动，并入 W5–W9 的语义层计价（本次未测）。
3. W9 每族实例绑定：本切片未测（桥以假设形参数化，未接线 95 行）——
   绑定层行数待下一车道把桥接到 `sample00.core` 的具体行号后实测。

## 3. UNRESOLVED / 勘误清单

| # | 项 | 限定 | 收口路径 |
|---|---|---|---|
| U-1（勘误） | azim_sum(_neg) 的 .dat 实例下标 → node 映射：sample_00 上 `azim_sum_neg[0]` 代数强制解析到 **node 4**（`azim_sum[8]` → node 8 正常）；identity 读法下 7 列不归零、与「HOL 已验证该证书」矛盾 ⇒ 唯一自洽读法 = node 4 | 本车道路径：列归零唯一性 + 每乘子精确配对（235000/235 = SC 比、87+234913 = 235000 等）；builder 侧根因（LP-HL FindElementIndex/DartList.Equals 无长度检查的前缀匹配语义？或 glpk 行标签映射）**UNRESOLVED** | 下一侦察车道用 `glpk/ex1/bb1_out.hl`（azim_sum_neg [0,4,6,8,10,11] 等 15 节点图）复验本车道 family 库 + 归零判据；量产前逐族对账 |
| U-2 | G5 语义实例层（桥的前提 `computeRow_sound` 内容：fan/list-iso 层上的 azim/rho/tau 恒等式）未移植未测 | 本切片只测到算术桥形 | 语义层车道（W1 语义变量组 + W6 求和规则 + lp_main_estimate 接线） |
| U-3 | main 行语义侧（contravening ⇒ 12 ≤ Σln；HOL lnsum_ineq 是定义性改写）未接线 | 仓库 `Contravening`（TameLp.lean:324）在库；桥以 `MainRowSat` 假设形参数化 | 量产接线时走定义展开（近似件零取整漂移：±10^{3p}、−12·10^{3p} 全精确） |
| U-4 | ex1 全证书 Python 复放（15 节点、含 y-变量/RHA/RHB/sol_sum/edge_sym/y-defs/ineq107-120）未跑 | family 库代码就绪 | 下一车道 1 件 |
| U-5 | W9 绑定层行数未测（见 §2.2.3） | — | 下一车道把桥接 `sample00.core` 行号 |

## 4. 落库件（patch.diff）

- 新文件 `lean/Kepler/Text/LP/LPRecipePilot.lean`（297 行；namespace
  `Kepler.Text.LP.LPRecipePilot`；RecipeCert/checkRecipe/RowsSatisfy/MainRowSat/
  sample00 探针三定理）。纯新增（无既有模块改动）。
- 闸状态（车道侧等效 ①②，③ 归编排者）：① 单文件编译 rc=0（logs/compile_repo.log，
  同一文件仅 namespace 不同）；② 岛协议同路径（本车道全程即岛协议编译）；
  ③ `#print axioms` 由编排者亲跑（车道探针输出见 logs/probe_final.log，标准三）。
- `git apply --check` PASS（主仓收尾 status 干净后复核）。

## 5. 复放路径

```bash
# 数据发射（零第三方依赖；自动做列归零自检）
python3 -I gen/emit_rows.py          # 需要 logs/hypermap_58.txt（随快照）
python3 -I gen/emit_lean.py          # 生成 src/LpRecipePilotW1.lean
# 编译 + 探针（4.32.2 池；guard 3 槽）
bash scripts/compile_a.sh            # 54.24 s；产 out/LpRecipePilotW1.olean
bash scripts/compile_b.sh            # 2.39 s；产 out/LpRecipeG5W1.olean
bash scripts/probe.sh                # #print axioms 全标准三
```
