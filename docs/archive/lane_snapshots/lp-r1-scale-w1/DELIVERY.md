# DELIVERY.md — lp-r1-scale-w1

> 车道：`lp-r1-scale-w1`（2026-12-01 收线）。任务 = R1 量产前置 ①③ 步（用户明批
> 「都发」之三之二）：任务 1 = U-1 复验（pilot 遗留悬案，最高优先）；任务 2 =
> 全量数据发射器原型；任务 3（可选）= 第 2 终端 Lean 探针。零 Lean（任务 1/2）+
> 1 Lean 探针（任务 3）；主仓 tracked 零改动（收尾 `git status --porcelain` 空）；
> certtm 未触碰；零 `lake build`/auto_gate/地图仪器；永不设超时。
> 快照：`~/c17_backup/lane_snapshots/lp-r1-scale-w1/`（DELIVERY.md + Evidence.md +
> gen/ + scripts/ + src/ + logs/ + SHA256SUMS；0 symlink）。

## 0. 一句话结论

**U-1 钉死（勘误转正）**：`.dat` 节点族下标 = `flatten L` 的 **keep-last-occurrence**
序位置——HOL `undup`（list_conversions2.hl:729-731）与 C# `removeDuplicates`
（ListMethods.cs:94-112）两侧逐点同构，**均保留最后一次出现**；pilot 的
「FindElementIndex/DartList.Equals 前缀匹配」疑因被否证（nodes 集上不可能触发，
Evidence §1.4）。sample_00 在 keep-last 读法下 **150 列全归零**、rhs 和
−51,786,948 与 pilot 逐字节一致。**发射器 + 全库精确总账**：42,889 可行终端 /
31,993,824 行 / 444,256,554 B recipe 源（38+1 文件全扫，图/终端数与 recon 逐位
对账）；10 终端证书发射全过全列归零自检，sample_00 与 pilot 交叉验证逐位一致；
**多终端树装配**已验证。**任务 3 PASS**：全库第 2 小终端（easy_14#690 t000，
171 行 p4）`farkasCheckCol` decide PASS、`#print axioms` = 标准三零 sorryAx。

## 1. 任务 1：U-1 复验结论（G5 桥量产直接引用）

**正确解析（替代 pilot 的代数放置法）**：

1. 节点族（azim_sum(_neg)、rhazim_sum(_neg)、rho_def(_neg)、ln_def(_neg)、
   ln/rho/yn 界族）：下标 k = 节点 label 在 `undup (flatten L)`（**keep-last**）中的
   位置；
2. 面/大理石族不变：face 族 = 面序、dart 族 = 面拼接序、darts3/4/5 = size-k 面
   拼接序（无去重，keep-last 不影响）；
3. 证据链 file:line 与 Python 复算 = Evidence §1.1–§1.2；可重放脚本
   `scripts/u1_verify_sample00.py`（`python3 -I scripts/u1_verify_sample00.py`，
   两种读法对照 + 全列归零自检）。

**U-4（ex1 全证书复放）状态更新**：本档做了 azim 子系统部分对账（已钉形族下
37/68 dart 列未平，缺口 = ineq107-113/119 + y 子系统 + edge_sym，
Evidence §1.3）；keep-last 语义已由 sample_00 独立钉死，ex1 复放降级为加强证据。

**新钉形族 25 个**（G5 直接复用）：y1-y6_def(_neg)（e_dart→darts 位置，y1=yn(tail)/
y2=yn(head)/y3=yn(prev-tail)/y4=ye(next)/y5=ye(prev)/y6=ye(self)，head.mod:243-260）、
y1-y6 界族、edge_sym(_neg)（ye[d]−ye[opp d]）、ineq106-113/119（body.mod:374-445
显式 LP 空间行，含 signed-floor 系数：LHS = floor(10^p·c) 对带号 c、RHS =
ceil(10^p·b) 对带号 b——**ln_def_neg 的 yn 系数 = −1924 = floor(−1923.0769)，
非 −1923**，首个版本错成后者被自检抓住，残差恰 = 多路器 48×10^3）。

## 2. 任务 2：发射器 + 精确总账

- 发射器 `gen/emit_recipes.py`（stats/emit/tree 三模式；零第三方依赖）。
- **10 终端 RecipeCert JSON 全 PASS**（全列归零 + rhs<0；p3/p4；96–749 行）：
  `gen/cert_easy_*.json`；41 族全部经自检验证。
- **交叉验证**：sample_00 的 mults/rhs/row_tags/rhs-和与 pilot 产物**逐位一致**
  （列集 104 vs 150 = 只建被触及列，未触及列全零语义等价——Evidence §2.3）。
- **全库精确总账**（39 .dat + hard_7 成员，`logs/library_stats_combined.json`）：
  19,715 图 / 43,078 终端 / **42,889 可行** / 189 不可行（三数与 recon 逐位对账✓）；
  可行 recipe 行 **31,993,824**（含 42,889 lnsum；全部终端 refs 31,986,091 = recon
  精确值✓）；canonical 稠密格 **32,525,288**；recipe 源 **444,256,554 B**
  （≈10.4 KB/终端——D3 口径从「KB 级」钉成精确数）。
- **成本对账**：实测两点（9,984 格→decide ≈6.4 CPU·s；25,284 格→≈105.8 CPU·s）
  ⇒ 线性-格模型 5.8 / 37.8 CPU·h 括号（recon 粗估 76 CPU·h）。超线性证据在案
  （Evidence §2.5），代表性分桶采样留 U-6'。
- **split 树装配**：family 无关的全树 JSON + 逐终端 pin/覆盖/skip 记录
  （`logs/tree_easy_1_0.json`，13 终端 quad 路径）；easy 多终端图 463 张
  （最大 107 终端，logs/easy_multi.json）。
- **覆盖率**：已钉形 41 族对全库可行终端覆盖 3,890/42,889（9.07%；easy 内
  16.5%，全部 depth-0）；缺口 ~25 族全在 body.mod 显式可钉（U-7）。

## 3. 任务 3：第 2 终端 Lean 探针——PASS

- 对象 = **easy_14.dat #690 t000**（全库第 2 小可行终端：171 recipe 行，p4；
  第 1 小 = sample_00 95 行）。
- `src/LpRecipeScaleW1_39049290631_t000.lean`：RecipeCert + `checkRecipe` +
  `farkasCheckCol_sound` 应用 + hrows 假设组合（结构照 pilot 相 A；
  importer = 在库 `Kepler.Text.LP.LPFarkas/LPSchema`）。
- 编译 rc=0（guard_wait、nice、岛协议）：110.49 s / 109.41 CPU·s / 6.81 GB /
  olean 17.7 MB；**`cert_check … = true := by decide` PASS**；
  **`#print axioms` = `[propext, Classical.choice, Quot.sound]`（三定理同面，
  零 sorryAx）**（logs/probe_run3.log；run1/run2 的 unknown-module = olean 文件名
  与模块名错位，已更名重跑，非编译失败）。

## 4. 勘误与对账

1. **lp-recipe-pilot-w1 U-1 关闭（本档）**：根因 = undup/removeDuplicates
   keep-last（两侧 file:line，Evidence §1.1）；DartList.Equals 前缀匹配疑因排除
   （nodes 扇首分量互异，Evidence §1.4）。pilot 的「代数强制 node 4」结论保留
   ——它是 keep-last 读法的必然结果，但机制换写。
2. **lp-r1-recipe-recon-w1 §3.1 位宽口径补充**：rhs 残差实测 26–46 bit
   （10 证书；Evidence §2.2），recon 的 n≥1 论证不受影响。
3. 无 ERRATA 级错误发现于 recon §1–§4；19,715/43,078/42,889 三数逐位复验✓。

## 5. 复放路径

```bash
cd /tmp/lp-r1-scale-w1   # 或任意工作目录（脚本内绝对路径）
# U-1：两种读法对照 + 全列归零
python3 -I scripts/u1_verify_sample00.py
# 发射样例（emit 模式；任意 FILE.dat:GI 列表）
python3 -I gen/emit_recipes.py emit easy_4.dat:58 easy_14.dat:690
# 全库总账（stats 模式；39 .dat + hard_7 解包 /tmp/lp-r1-scale-w1/hard7/）
python3 -I gen/emit_recipes.py stats <dat…>
# Lean 探针（4.32.2 池；guard 3 槽）
python3 -I gen/emit_lean.py          # 生成 src/LpRecipeScaleW1_39049290631_t000.lean
bash scripts/compile_probe.sh        # 110.49 s；产 out/LpRecipeScaleW1_39049290631_t000.olean
bash scripts/probe.sh                # #print axioms 全标准三
```

## 6. UNRESOLVED（收窄后余项）

| # | 项 | 收口路径 |
|---|---|---|
| U-4' | ex1 全证书复放（本档部分对账） | 补缺口族后整证 |
| U-6' | decide 成本模型分桶采样（5.8–37.8 CPU·h 括号） | 小型测点车道 |
| U-7 | 多终端 split 终端行发射（树装配已通） | G5 前置按 body.mod 钉 ~25 族 |
| U-8 | `lpRecordId` 规范形逐字对表 | G5 接冻结签名时 |
