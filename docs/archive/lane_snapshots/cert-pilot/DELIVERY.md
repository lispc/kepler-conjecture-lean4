# DELIVERY — `cert-pilot`（证书链测速，1 条银行）

- 车道 `cert-pilot`；基线 HEAD `da8c2df2`（2026-11-06 10:14）；本车道对主仓 tracked **零改动**。
- 目标：`nliRestQITNPEA1_2_0`（**Assembly.lean:1570**，不是工单写的 1561）
  = `bank_QITNPEA1_2_0` = `bank_QITNPEA1tmpl 2 0`（PA21:681-696）。
- **结论一句话：这是 sqrt/trans 类，且不是"慢"而是"plain 区间 B&B 在 rad2X=2 边界面上不收敛"；
  v1 直发被工具链硬拒（两条 die 已实测）。按此实测，28 条银行的外推是 ≥414 机时
  （≥17 天，且每条都超 4 h 闸 3.7 倍以上，还是在"已闭合叶数下界"上算的），不值。**
- 全链**停在第 2 步（probe）**：没有 cert → 没有 emit → 没有 Lean 编译 → 没有 glue / axioms。
  下面把"为什么停"和"停在哪"全部给出可复现证据。

---

## 1. 银行表达式类别（第 0 步）——**sqrt/trans**

| 项 | 内容 | 来源 |
|---|---|---|
| 盒 | y1∈[2hmin,2hplus]，y2,y5,y6∈[2,2hmin]，**y3∈[2hplus,√8]**，y4∈[2,2hmin] | PA21:681-689 |
| 结论 | `gamma4fgcy y1..y6 lmfun / (1+mid 2+mid 0) > 0.0057 ∨ yOfX rad2X y1..y6 > 2`，w=**1** | PA21:687-689, 696 |
| 主支（分支 A） | `gamma4fgcy = volY - vol4f`；`volY = Real.sqrt (deltaX …)/12`；`vol4f` = 4·solY + 6·lmfun·dihY；`solY = dihY+dihY+dihY-π`；`dihY = π/2 + atn2(sqrt(4·x1·deltaX), -(deltaX4))`，`atn2` 用 `Real.arctan`+`Real.pi` | PackingAuto20:103-124, SphereKit:96-111 |
| 逃逸支（分支 B） | `rad2X = rhoX/(4·deltaX)`，rhoX/deltaX 均为多项式 ⇒ **纯有理**（无 sqrt/atan） | IneqClosureDefs:542,628 |

**生成出来的 case JSON 的机械计数**（不是眼看，是遍历 RPN 程序）：

- `stats = {"ops": 19867, "ite": 60, "depth": 4}`；vars=7（含 choice 维 hminus）。
- 主支：`sqrt` 79 个（其中 **73 个 radicand 含变量** = 73 个待填 sqrt 槽）、
  `atan` 143 个（其中 **54 个参数含变量**）、`div` 148、`abs` 18、`ite` 60。
- 逃逸支：**0 sqrt / 0 atan**，1 个 `div`（纯有理）。
- 盒角 128 个采样：主支在**全部 128 角**都 >0，最小余量 **1.71e-2**（与工单 1.63e−2 同量级）；
  逃逸支在 **2 个角**为负（最差 rad2−2 = −0.0846），该角为
  `y1=2.4, y2=y4=y5=2.0, y3=2.6508, y6∈{2,2.6}` ——即 **主支（sqrt/trans）在盒的非空部分必须用到**。

> 对照 M4 #3：那条是 6 个 sqrt 槽 + arctan，stage-A 14m16s 仍遗留 163 个硬叶。
> 本条是 **73 个变量 sqrt 槽 + 54 个变量 atan**（约 12× / 19×），比 M4 #3 更重。

## 2. case JSON 构造（第 1 步）——**能造，而且不用手写**

工单原假设"银行没有 prep 记录 ⇒ 大概率手写 case JSON"是**错的**（勘误）：
`~/c17_backup/lane_snapshots/missingcert-scout/ineqs_tmpl_ast.json` 已有 22 条 y-空间 AST
（`gen_tmpl_ast.py` 合成，PA21 机器锚自检过），`emit_rpn.py` 直接出 case：

```sh
python3 pipeline/interval/emit_rpn.py \
  --ineqs ~/c17_backup/lane_snapshots/missingcert-scout/ineqs_tmpl_ast.json \
  --defs  pipeline/interval/out/defs.json \
  --outdir /tmp/certpilot/cases --no-xcheck \
  --ids "QITNPEA1 2 0 9063653052 A"
# 0.14 s -> cases/QITNPEA1_2_0_9063653052_A.json  237,191 B
# 自检: 全部通过；EMIT ... vars=7 ops=19867 ite=60 disj=1 eval=OK
```

产物已存 `case.json`（本目录）。**case 构造成本 ≈ 0.14 s，不是瓶颈。**

## 3. bb_arb 在银行上的状态（第 2 步）——**rc=2，边界面上不收敛**

工具：`~/c17_backup/tools/prep-p2/bb_arb`（2026-10-23 编，构建日志在同目录），
全部 `nice -n 19`，`--prec 64`。逐档（详见 `TIMING.tsv`、`logs/`）：

| 运行 | nodes | wall | rc | 未闭叶 | 说明 |
|---|---|---|---|---|---|
| plain 64k | 65,536 | **24.34 s** | 2 | 21 | 0.37 ms/node |
| plain 256k | 262,144 | **106.69 s** | 2 | 21 | 0.41 ms/node |
| plain 2M（工单上限） | 2,000,000 | **986.63 s (16m27s)** | 2 | 21 | **仍不闭** |
| TM 4k（`--ite-hull2 --tm-div2`） | 4,096 | 19.83 s | 2 | 13 | 4.84 ms/node |
| TM 64k（同上） | 65,536 | **340.96 s (5m41s)** | 2 | 13 | TM att 65,527 / valid 65,428 / invalid 99（97 div0、2 sqrt）/ **closed 32,762** |

**根因（机器证据，不是猜）**：未闭叶不是"算不完"，是 **rad2X = 2 这张界面**。

- 对 256k 的 21 个前沿叶子做单盒探针：只有 2 个最小的能 1 节点闭合（都是 `disj:0`），
  其余 19 个需要继续二分 —— 即前沿是"待处理"的界面，不是硬卡死的叶。
- 精确有理区间复算（`emit_rpn.eval_rpn`，Fraction）：
  - leaf 18（宽 2.2e-2）：逃逸支 lo=**−0.0165**（rad2 lo=1.983），主支 lo=**−0.288** ⇒ 两支都不能闭合；
  - leaf 20（宽 1.1e-2）：逃逸支 lo=**+0.0323** ⇒ 闭合。**y3 再对折一次就闭合**。
  - 主支之所以救不了界面：`gamma4fgcy` 在 2e-2 宽盒上的区间包络约 [−0.39,+1.49]（依赖问题，
    真实余量只有 1.6e-2），要闭合得把宽度压到 ~1e-5 —— 6 维下不可行。
  - 结果就是：**界面两侧一侧可闭、另一侧不可闭，二分只把界面推来推去**。
    64k→2M（32 倍节点）前沿仍是 21 个、宽度同量级，这是**非收敛**的直接证据。
- TM 能救界面叶：对 5 个最深前沿盒 `--probe`，全部 `valid=1 closed=1`，
  `f0 ≈ 0.573–0.583`、余项 ~1e-16 ⇒ **TM 在 w≈1e-2 就闭合，plain 区间不能**。
  但 TM 在根盒 INVALID（reason=5：sqrt 底非正——deltaX 的区间包络跨 0，不是真退化，
  随机采样 2 万点 deltaX 最小 +149.8），且 TM 贵 12 倍（4.84 ms/node）。

**所以"bb_arb 在银行上的状态"= 能跑、不崩、但 plain 在 2M 节点/16.4 min 内不闭合；
TM 梯能闭合界面叶，但到 64k 节点时已经产出 32,762 个闭合叶、仍有 13 个未闭未完成。**

## 4. 发射（第 3 步）——**v1 直发被硬拒（两条 die 均已实测）**

用假 1 叶 cert（只为走到发射器的判定点）实测（日志 `logs/emit_v1_*.log`）：

```
$ emit_lean.py <case> <cert> out.lean
emit_lean: op sqrt: not supported without --fill (see module docstring)      rc=1

$ emit_lean.py <case> <cert> out.lean --disj-dummy
emit_lean: hit branch main has 222 parameterised node(s) (sqrt/trans):
           use --bbg --disj-gd, not --disj-dummy                            rc=1
```

- v1 的 sqrt 直接 die（`emit_lean.py:496-497`）。
- v1 唯一的 disj 修路 `--disj-dummy` 也被拒（`emit_lean.py:4112-4127`）：
  因为主支 222 个参数化节点（79 sqrt + 143 atan）会被内核按 dummy 参数核验。
  **这条路必须走 v2：`--fill --stage-a` + `--bbg --disj-gd --params`**，
  即 M4 实测的"按 rung 扫全叶的第二遍编译器"（133k 叶 14m16s 仍有 163 硬叶）。
- 即 **工单第 1 步的预判成立：银行属 sqrt/trans 类 ⇒ v1 直发不够，必须 `--fill --stage-a`。**

## 5. 编译 / 粘合 / axioms（第 4–5 步）——**未进入（N/A）**

- 没有拿到 rc=0 的 cert（plain 2M 与 TM 64k 都是 rc=2），因此：
  - shard 数 / 源行数 / 源字节：**N/A（未发射）**
  - Base/shards/top 墙钟、olean 体积：**N/A（未编译）**
  - glue 行数、`#print axioms`：**N/A（未粘合；没有可验收的定理）**
- 需要说明的**编译成本下界**（用已有数据算，不是猜）：
  - 本 case `ops=19,867`，代入 M4 拟合 `T ≈ L × (0.032 + 8e-5·ops)`：
    **1.621 s/叶**（M4 两条是 229/598 ops，即 0.050/0.080 s/叶；本条贵 **20–32 倍**）。
  - 仅 TM 64k 跑已闭合的 **32,762 叶**（这是最终叶数的下界）：
    **≥ 53,119 s = 14.8 h**；按 M4 的 sqrt/trans 加权 ×1.5 ≈ **22 h**；
    olean ≥ 393–491 MB。
  - 而这条树的最终叶数 **> 32,762**（64k TM 节点还没闭完），所以 14.8 h 只是下界。

## 6. 28 条外推 / 值不值

- 按上表：**每条 ≥14.8 h（sqrt/trans 加权 ≥22 h），28 条 ≥ 414–620 机时（17–26 天）**，
  且这是**在"一条都还没闭合"的下界上算的**；真正数字只会更大。
- 单件 4 h 闸：本条的**叶数下界**就已经超 3.7–5.5 倍。
- **结论：不值。** 银行路线不是"排期问题"，是当前工具链/表达式规模下的方法级不收敛 +
  每叶成本高 20–32 倍。继续铺 28 条只会烧机时。

## 7. 本次试点最有价值的两个副产品（建议编排者看）

1. **case 构造不是瓶颈**：22 条 tmpl 族的 case 已能从
   `missingcert-scout/ineqs_tmpl_ast.json` + `emit_rpn.py` 一次生成（0.14 s/条）。
   真正卡的是求解收敛与逐叶编译。
2. **2_0 的逃逸支（纯有理 rad2X>2）只在一个小角上失败**（2 个盒角，最差 −0.0846；
   200k 随机采样最差 −0.0595，集中在 y1≈2.4、y2/y4/y5/y6≈2.0–2.1、y3≈2.65–2.67）。
   而已有的 `nliRestQITNPEA1_2_2` / `_2_1` 正是用 **rad2 支 + nlinarith** 闭的
   （`NliBanks3.lean:268/325`，`right` 分支），不是证书。
   ⇒ **一个更便宜的候选：把盒在小角处切开，大片用纯有理 rad2 支（可走 v1 `--disj-dummy`，
   不需要 stage-A），小角用 nlinarith/W2-1 式单调性引理。**
   本次未做（超出测速范围），标 **UNRESOLVED**，建议单开一条侦察车道验证。

## 8. 勘误（与工单/上游文档冲突处以本机证据为准）

| # | 原文 | 实测 |
|---|---|---|
| E1 | 工单：`Assembly.lean:1561` | 定理在 **1570**（1561 是 docstring 起始行） |
| E2 | 工单：银行"大概率要手写 case JSON" | **不用**；AST 已有，`emit_rpn.py` 0.14 s 出 |
| E3 | 工单：探针上限 2000000 节点 | 已跑到上限仍 **rc=2**；plain 非收敛，不是"再多节点就行" |
| E4 | M4 成本模型的两点 ops=229/598 | 本条 ops=**19,867**；银行族的 `ops` 比 M4 试点高 1.5–2 个量级，成本模型要按 ops 重算（见 §5） |
| E5 | EMISSION-RUNBOOK A5：sqrt/atan 案走 `--fill --stage-a` | 与实测一致；但该 runbook 未记录"stage-A 对 73 槽 + 边界面的残留失败率"，本条与 M4 #3 都指向**高残留风险** |

## 9. 复现命令（全部只读主仓）

```sh
# case
cd ~/repos/kepler-conjecture-lean4
python3 pipeline/interval/emit_rpn.py \
  --ineqs ~/c17_backup/lane_snapshots/missingcert-scout/ineqs_tmpl_ast.json \
  --defs pipeline/interval/out/defs.json --outdir /tmp/certpilot/cases --no-xcheck \
  --ids "QITNPEA1 2 0 9063653052 A"
# plain / TM 探针
B=~/c17_backup/tools/prep-p2/bb_arb
nice -n 19 $B /tmp/certpilot/cases/QITNPEA1_2_0_9063653052_A.json --prec 64 --max-nodes 2000000 \
  --cert /tmp/certpilot/certs/r2m.cert.json
nice -n 19 $B /tmp/certpilot/cases/QITNPEA1_2_0_9063653052_A.json --prec 64 \
  --ite-hull2 --tm-div2 --max-nodes 65536 --cert /tmp/certpilot/certs/tm64k.cert.json
# v1 发射硬拒（用任何能过格式检查的 cert 都行）
nice -n 19 python3 pipeline/interval/emit_lean.py \
  /tmp/certpilot/cases/QITNPEA1_2_0_9063653052_A.json /tmp/certpilot/certs/fake1.cert.json /tmp/out.lean
nice -n 19 python3 pipeline/interval/emit_lean.py \
  /tmp/certpilot/cases/QITNPEA1_2_0_9063653052_A.json /tmp/certpilot/certs/fake1.cert.json /tmp/out.lean --disj-dummy
```

## 10. 资产

- `case.json`（237,191 B，ops=19,867）
- `TIMING.tsv`（逐段墙钟，含全部 bb_arb 运行）
- `logs/`（bb_arb plain 64k/256k/2M、TM 4k/64k、emit v1 两条 die、`probe5_boxes.json`、
  `fake1.cert.json` = 复现 v1 die 用的 1 叶格式 cert，1,099 B）
- `patch.diff`（本车道零改动；见文件头说明）
- `glue.lean`：**未创建**（第 3–5 步未进入，不做空壳冒充交付）

## 11. 纪律自检

- 主仓 tracked 零改动（本车道只读；`git status` 里的 `docs/priority-queue.md` 是他车道的改动，
  11:00 时还见到 `lean/Kepler/Text/PackingAuto22.lean`，11:17 已被他车道处理掉 —— 本车道未碰）。
- 未 commit、未 `lake build`、未 `auto_gate.sh`、未地图仪器、未 Lean 编译（因此也没有并发争用）。
- 证书 JSON：本车道**没有成功证书**；单叶探针的 1.3 KB cert 与假 cert 已在收尾时删除。
- 单条 probe 总墙钟 1478 s < 3600 s；本条全链 24.6 min < 4 h（停在 probe，符合止损）。
- 未造任何边：没写 axiom/sorry/admit/native_decide，没改陈述/定义。
