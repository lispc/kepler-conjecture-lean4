# DELIVERY — `wkguesb-branch-cert-w1`（WKGUESB 支级/析取证书落地）

日期：2026-12-02。车道：`wkguesb-branch-cert-w1`（Lean/C）。
工作目录 `/tmp/wkguesb-branch-cert-w1/`；快照
`~/c17_backup/lane_snapshots/wkguesb-branch-cert-w1/`（DELIVERY / Evidence / scripts / data /
lean / leanbuild / logs / SHA256SUMS，0 symlink）。
主仓 `git status --porcelain` = 空，HEAD `41e6a1c6`；**主仓 tracked 文件零改动**。
零新增 `axiom` / `sorry` / `admit` / `native_decide`；certtm 未触碰；无 `lake build` /
`auto_gate.sh` / 地图仪器；无 `exec` 起 lean；本车道同时 ≤1 lean。
**patch.diff：无**（主仓零源码改动）。车道侧源码差异 = `lane_scripts.diff`
（a/scripts/… b/scripts/… 与 a/lean/… b/lean/…，仅供审阅，不对主仓 apply）。

## 0. 判词（限定 WKGUESB / 支级 / 当前表示）

| 闸 | 结果 | 关键数字 |
|---|---|---|
| **支级 schema + 覆盖** | **PASS** | atom = 可达未定 guard 按条件 AST 去重；20 盒 K=2 → 4 case；tag 覆盖 2^K 全向量（Lean `tagsOK`），并集=原盒（排中律）；40/80 case 非空（tag 0/3），40 空（混合 tag 1/2） |
| **G1 正确性** | **PASS（并修复 C 侧 atan d3 缺陷）** | 两片真实叶 `#print axioms` = 标准三、0 `sorryAx`；batch **7,913/7,915** closed（与 prior 逐盒标签一致，0 回归）；80/80 case closed，min lb **0.2414** |
| **G2 §9 紧度（逐 case）** | **λ PASS / fat FAIL（marginal）** | **λ_case ≤1/30：80/80**（max **0.00666**）；**fat_c ≤2.2：34/40 非空 case PASS**，6/40 FAIL，max **2.271**（box 8/9/17，超出 0.006–0.071）；整盒 λ_c 并列报告 **0.375–0.473**（按 §9 次要指标，未隐藏） |
| **G3 叶数/墙钟** | **PASS** | 修正后重剖 B1 **17→9** 叶、B2 **18→11** 叶（prior 17/18 → 本轮 9/11），全 C；0.91/0.43 s、14.6/13.6 MB；20/7,913 = **0.0025×** |
| **G4 单叶 olean** | **PASS（探针回填）** | 单 case 叶 olean **167,648 / 168,488 B**；支级 4-case 叶 **241,616–327,448 B**；共享 checker **119,784 B**；叶编译 0.23–0.36 s、413–435 MB |
| **production 重投影** | **BUDGET_EXHAUSTED（部分）** | 整库根盒 recut 截断于 20,866 节点/10,421 叶：C 7,975 + O 1,752 + L 694；支级 overlay 后 certified 9,658 + L 694、open ≈69（99.34% certified）；不以 pilot 的 27,223 叶/0.88× 为准 |

**总判词：支级证书本身 PASS（schema/覆盖/soundness/λ），G2 的 fat 子闸 marginal FAIL
（6/40 非空 case，max 2.271，超出 ≤0.071）；production 投影部分完成（BUDGET_EXHAUSTED，
已覆盖/未覆盖见 §6）。不写成数学 NO-GO；不接线 bank、不减 SORRIED。**

## 1. 支级证书格式

### 1.1 atom / tag / 活跃子域

- **atom**：基盒 eval（不强制任何决策）后，满足 `dec[i]==0 && reach[i]` 的 ite id
  集合（`reach` = 该 ite 在本次 eval 中实际被求值到）。按**条件 AST 结构相等**
  （`prog_eq`，忽略 ite id）去重；同条件的多个 summand 副本合并为一个 atom。
- 20 个 outlier 盒：`ids={03,41}`（结构相同）+ `ids={30}` → **K=2**。
  （`30` 是 03 的变量置换写法；2128/2128 采样点上二者符号一致，但无形式化证明，
  故不合并——见 UNRESOLVED。）
- **case 标签**：`tag` 是 K 位 bitmask；bit i = 1 ⇔ atom i 的 cond ≥ 0（走 else），
  bit i = 0 ⇔ cond < 0（走 then）。**活跃子域谓词**：
  `A_tag(x) = ⋀_i (bit_i ? cond_i(x) ≥ 0 : cond_i(x) < 0)`。
- **覆盖证明**：对任意 x，每个 atom 的 cond 取唯一符号，故 x 恰属于一个 tag 的
  `A_tag`；`⋃_tag A_tag = 盒`（排中律），**不需要对 guard 做区间判定**。Lean
  侧 `tagsOK k cs` 检查 case 标签恰为 `0..2^k−1`（覆盖的组合部分）。
- **可行性过滤（诊断，非 soundness 依赖）**：emitter 附带每个 case 的活跃采样
  统计（`nactive/frac`）。20 盒全部只有 tag 0/3 非空；混合 tag 1/2 的活跃点为 0
  （3 个 guard 符号联动 ⇒ 混合赋值不可实现）。空 case 仍保留在证书里（其证书也
  closed，含空 case 无 soundness 代价；但不计入指标分母）。

### 1.2 C emitter（`scripts/centered.c`）

```text
./centered branchcert <case.txt> <box>
  BRANCH k=<K> ncases=<2^K>
  ATOM a n=<n> ids=<id,id,...>
  BOX lo0 hi0 ... lo6 hi6           (精确有理)
  CASE mask tag=<mask> status=<1/0/<0> lb=.. eps=.. cubic=.. nh=.. ns=.. rh=..
       nactive=.. ndraw=.. frac=.. rem_all=.. rem_active=.. nonlin=..
  CERT mask
    f0lo ..  A0..A6  Q0..Q6  B0_1..B5_6  EPS ..  (每行 40 位十进制)
    f0mid .. G0..G6  (诊断)
    DEC i d  (该 case 的完整决策图)
  ENDCERT
```

每个 case 的证书就是单盒 centered order-2 hull 证书（`f0 - env(A,Q,W) - bil(B,W) - eps > 0`），
只是决策图被 case tag 强制。证书对整个盒的 **case 函数** 有效；只在 `A_tag` 上被使用。
`branchfile <case> <recut>` 对 recut 文件的每个 O 叶试 `branch_closed`（K≤6，全部
case closed），用于 production 投影。`BRANCH=1 recut` 把支级闭合的节点记为 B 叶。

### 1.3 Lean checker（`lean/KeplerPilot/BranchCheck.lean`）

```lean
structure CaseCert where tag : Nat; k : Nat; f0 eps : Rat; A Q B W : List Rat
def lbOf (c) := c.f0 - (env c.A c.Q c.W + bil c.B c.W) - c.eps
def caseOK (c) := decide (0 < lbOf c)
def branchOK (cs) := cs.all caseOK
def tagsOK (k) (cs) := (List.range (2^k)).all (fun v => cs.any (fun c => decide (c.tag = v ∧ c.k = k)))
theorem caseOK_iff, branchOK_imp, tagsOK_mem
theorem branch_sound (hb : branchOK cs = true) (ht : tagsOK k cs = true)
    (hbridge : ∀ c ∈ cs, lbOf c ≤ f c.tag) (hv : v < 2^k) : 0 < f v
```

`hbridge` 是 TM/ite 语义桥（case 函数在 `A_tag` 上给出 f 的下界），与单盒 checker
同一边界：kernel 只证地面算术 + 组合覆盖，语义桥未形式化（UNRESOLVED）。
`#print axioms`：四条定理全部标准三 / 无 `sorryAx`（`tagsOK_mem` 只用
`[propext, Quot.sound]`）。

## 2. 重大 ERRATA：C 侧 atan 三阶系数

`tm_unary` 的 atan d3 写成 `(3g0²−1)·t³/3`，正确为 `(3g0²−1)/(3·t³)`
（t=1+g0²）；g0=1 时偏大 **64×**（t⁶）。最小探针 `atan(x), x∈[0.9,1.1]`：

```text
修复前 C: c3 = 5.333333333333333   (错)
修复后 C: c3 = 0.0833333333333333  (= 1/12，正确；Python tm3 一直正确)
```

- 影响：C 侧 cubic 通道 ~100× 偏松；修复后 batch eps **median 0.351×**、5,620/7,914
  盒 <0.5×、0 盒 >1.5×、闭包标签 **0 变化**。
- 支级 case：box0 tag0 eps 0.00802→**0.00086**、nonlin 0.00988→**0.00272**；
  这直接消掉了 guard-split 的 λ/fat trade-off（λ_case 全部 ≤0.00666）。
- Python prototype（tm3）不受影响；prior lane 的 C 侧 eps 数字偏松但 sound。
  两片 Lean 叶已按修正版数据重生成并重编译。

## 3. 20 盒 × case 结果

逐 case 全表：`data/branch_table.tsv`（80 行，含 tag/lb/eps/nonlin/rem/fat/λ）。

**8 case → 4 case 的对应**：prior prototype 对 3 个 guard id（03/30/41）枚举 2³=8；
其中 03 与 41 条件 AST 结构相同 ⇒ 合并为一个 atom；30 结构不同（变量置换写法），
保留为第二 atom ⇒ 2²=4 case。8-case 里的 4 个混合赋值（01/03/04/06，03 与 41
符号矛盾）在 4-case 里对应 tag 1/2 的“空活跃域”情形；可行子集 = 原 00/02/05/07，
与本轮 tag 0/1/2/3 一一对应。本轮 80/80 case 全部 closed；**min lb = 0.2414**
（prior Python prototype 的 0.087–0.120 是其 atan 尾/该 case ε=0.0966 下的值；
C 侧 d3 修正 + 更紧的 atan 尾把同一 case 的 ε 压到 8e-4，lb 抬到 0.24+——不是矛盾，
是 C 实现的收紧）。

逐盒摘要（非空 case 为 tag 0/3）：

| box | 树/行 | min lb | fat_whole max | fat_active max | λ_case max | 整盒 λ_c |
|---:|---|---:|---:|---:|---:|---:|
| 0 | B1 L64 | 0.2506 | 2.192 | 2.261 | 0.00636 | 0.382 |
| 1 | B1 L66 | 0.2493 | 2.168 | 2.252 | 0.00629 | 0.375 |
| 2 | B1 L74 | 0.2564 | 2.122 | 2.194 | 0.00630 | 0.379 |
| 3 | B1 L84 | 0.2577 | 2.077 | 2.167 | 0.00626 | 0.376 |
| 4 | B1 L87 | 0.2666 | 2.010 | 2.113 | 0.00623 | 0.376 |
| 5 | B1 L100 | 0.2577 | 2.093 | 2.195 | 0.00627 | 0.377 |
| 6 | B1 L62 | 0.2414 | 2.001 | 2.076 | 0.00658 | 0.467 |
| 7 | B1 L63 | 0.2500 | 1.936 | 1.970 | 0.00659 | 0.473 |
| 8 | B2 L76 | 0.2494 | **2.236** | 2.287 | 0.00633 | 0.386 |
| 9 | B2 L78 | 0.2489 | **2.271** | 2.322 | 0.00635 | 0.388 |
| 10 | B2 L79 | 0.2576 | 2.184 | 2.233 | 0.00634 | 0.392 |
| 11 | B2 L86 | 0.2573 | 2.144 | 2.194 | 0.00629 | 0.387 |
| 12 | B2 L87 | 0.2662 | 2.070 | 2.165 | 0.00625 | 0.387 |
| 13 | B2 L89 | 0.2656 | 2.102 | 2.175 | 0.00629 | 0.391 |
| 14 | B2 L100 | 0.2578 | 2.152 | 2.200 | 0.00630 | 0.388 |
| 15 | B2 L101 | 0.2659 | 2.079 | 2.181 | 0.00623 | 0.386 |
| 16 | B2 L103 | 0.2661 | 2.108 | 2.185 | 0.00629 | 0.391 |
| 17 | B2 L116 | 0.2569 | **2.218** | 2.261 | 0.00635 | 0.393 |
| 18 | B2 L74 | 0.2415 | 2.055 | 2.142 | 0.00659 | 0.436 |
| 19 | B2 L75 | 0.2514 | 1.986 | 2.025 | 0.00666 | 0.450 |

- **min lb 0.2414–0.2666**（prior prototype 0.087–0.120；d3 修正后大幅抬高）。
- **λ_case 0.00623–0.00666 ≤1/30：80/80 PASS**；整盒 λ_c 0.375–0.473
  （按 §9 并列报告，明确 **不满足** 1/30，属 guard-hull 整盒证书的已知 trade-off）。
- **fat_whole 1.902–2.271**（median 2.093）；**6/40 非空 case >2.2**（box 8/9/17，
  max 2.271，超出 0.006–0.071）；**fat_active 1.936–2.322**（median 2.166），
  10/40 >2.2。§9 的 fat 阈值 2.2 是按 prior prototype 的 640 点诊断定的；本轮的
  640 点口径与 prior 一致，3 个 B2 盒仍略超。密集抽样（6×100k）给出 2.39–2.58，
  说明该诊断的 sup 依赖样本（case 函数在非活跃区近奇异，真 sup 无界）；活跃域
  平滑量 2.26–2.32 是更诚实的收敛值，仍略高于 2.2。

## 4. Lean 交付与负控

- `BranchCheck.lean`（通用 checker/soundness）→ `BranchCheck.olean` 119,784 B。
- `BranchBox0..19.lean`（每盒 4 case + `branch_ok`/`tags_ok`）→ 20× 241,616–327,448 B。
- 40/40 定理：`[propext, Classical.choice, Quot.sound]`，0 `sorryAx`。
- 负控（BranchBox0，真实数据）：`bad_f0`（f0=0）、`bad_A`（A×1000）、`bad_cases`
  （删一个 case）分别使 `caseOK = false`、`caseOK = false`、`tagsOK = false`，
  全部 `by decide +kernel` 编译通过。
- 两片真实叶（d3 修正数据重生成）：`LeafBox1` / `LeafRecut1` 标准三，olean
  167,648 / 168,488 B，0.23/0.24 s，413 MB。
- 语义边界：kernel 只证地面算术 + 组合覆盖；`branch_sound` 的 `hbridge` 未形式化
  （UNRESOLVED，和单盒 checker 一致）。

## 5. G1 / G3 / G4 回归

- **G1**：batch 7,915 盒 = 7,913 closed + 1 open（B1 root）+ 1 invalid（B2 root），
  与 prior 逐盒标签一致（0 回归、0 新闭）；eps median ratio **0.351×**。
- **G3**：修正版重剖 B1 4,024 F2b 叶 → **9 叶**（0.0022×）；B2 3,889 → **11 叶**
  （0.0028×）；两树合计 20/7,913 = **0.0025×**（闸 ≤0.6×）。C 重剖 0.91+0.43 s，
  RSS 14.6/13.6 MB。
- **G4**：单 case 叶 olean 167,648/168,488 B；支级 4-case 叶 241,616–327,448 B；
  checker 119,784 B；分支叶编译 0.30–0.36 s、427–435 MB。证书内容 37 有理/case
  （4 case ≈ 148 有理）→ olean 开销 ≈150–220×（SD-1 结构性差距不变）。
- **边界（必须连读）**：本轮所有 Lean 定理仍是地面算术闭包；TM/ite 语义桥未形式化。

## 6. Production 重投影（修正版 centered.c + 支级证书）

**不沿用 pilot 的 27,223 叶 / 0.88× 数字。** 做法：整库根盒（case JSON 的 `root`
盒，原样搬进 `data/prod_root.txt`）用修正版 centered.c 做同规则（最宽轴+精确中点，
MAXDEPTH=34）真实 recut；再对 recut 的每个 O 叶跑 `branchfile`（支级证书）。

### 6.1 标准 centered recut（单盒 hull 证书，无支级）

```text
data/recut_prod_d3fix.txt（DFS 在 20,866 节点 / 10,421 叶处按 ~7.5 min 单核预算截断：
BUDGET_EXHAUSTED，见 §6.4）
leaves 10,421 = C 7,975 (76.5%) + O 1,752 (16.8%) + L 694 (6.7%)
leaf depths {17:4, 18:5, 19:30, 20:35, 21:30, 22:41, 23:32, 24:50, 25:114,
             26:216, 27:492, 28:881, 29:318, 30:335, 31:417, 32:1,606, 33:2,939, 34:2,876}
RSS ≈ 2.0 GB；墙钟 ~7.5 min（单核，1 进程）
```

C = 单盒证书 closed；O = 开（含 base eval invalid 的盒，`branch_closed` 仍可尝试）；
L = `var_lt` 约束命中（bank 析取层处理，不属叶证书）。O 叶的未定 guard 数
`rh∈{3:101, 6:1,556, 9:68, 12:27}`（rh 为 3 的倍数：3 个 summand 副本；不同 atom 数
K=rh/3=1–4，全部 ≤6 的支级上限）。

### 6.2 支级 overlay（`branchfile`，K≤6，全部 case closed 才算）

分层抽样 205 个 O 叶（rh=3 全 101 中取尾 30；rh=6 全 1,556 中取尾 80；rh=9 全 68；
rh=12 全 27；deep 优先，`BRANCHSTRIDE=7 BRANCHMAX=250` 的早期样本作废，最终表见
`data/branchfile_strat.txt`）：

```text
rh=3 : 30/30 closed    (100%)      → 外推 101/101
rh=6 : 80/80 closed    (100%)      → 外推 1,556/1,556
rh=9 : 26/68 closed    (38.2%)     → 外推 26/68
rh=12:  0/27 closed    (0%)        → 外推 0/27
branchfile: O_leaves=205 branch_closed=136 open_still=69
```

外推（按 rh 分层）：

```text
B ≈ 101 + 1,556 + 26 + 0 = 1,683 个 O 叶被支级证书闭合（96.1% of O）
certified = C 7,975 + B 1,683 = 9,658 叶（+ L 694 走 bank var_lt 层）
open      = 1,752 - 1,683 = 69 叶（3.9% of O；0.66% of all leaves；全部 rh=9/12）
```

即 **在当前表示下，支级 overlay 把中心证书的 O 叶从 1,752 压到 ≈69（96.1% 的 O 叶
被闭合）**；剩下的是 rh=9/12（K=3/4，8/16 case 里有 case 不闭）。**这是 partial DFS
的下界投影，不是完整树/不是 bank 已闭。**

### 6.3 六维卡（`docs/hol-parity-gate.md` §4 格式；用户 2026-12-02 §9 修订适用）

```markdown
## PARITY CARD — wkguesb-branch-cert-w1（对象：WKGUESB centered order-2 + 支级证书）
HOL 参照：reference/flyspeck/formal_ineqs/verifier/m_verifier.hl（check_cell）；
          taylor/m_taylor.hl:769-782；ineqs.txt:13269-13502（234 prep cells）
卡片版本 / 日期：v1 / 2026-12-02；我方基线 commit：主仓 41e6a1c6（车道零改动）
判定：D1 STRUCTURAL-DIFF（单位不可比；下界比 4.4× = OVER-BAND，需用户批）|
      D2 DIFFERS (SD-2) | D3 PARITY | D4 STRUCTURAL-DIFF (SD-1) |
      D5 PARITY | D6 PARITY（语义桥 UNRESOLVED）

| 维 | HOL 原值（出处） | 我方实测 | 倍率 | 判定 | 消除路径 / 下界依据 |
|---|---|---|---|---|---|
| D1 义务数 | 234 prep cells（ineqs.txt:13269-13502） | ≥10,421 check-cell 叶（partial DFS：C 7,975 + O 1,752 + L 694；支级后 certified 9,658 + L 694，open ≈69） | 44.5×（单位不可比）；对 err-zero 下界 2,361 叶 = 4.09× | STRUCTURAL-DIFF（单位）；下界比 OVER-BAND | 下界 = recon err-zero 地板 2,361 叶（λ=0）；要 ≤1.2× 下界需 λ→0 的收紧（未达）。需用户明批或继续收紧 |
| D2 证书单位 | 每 prep cell `Result_pass(int,bool)`+pp；磁盘 0 数值（certificate.hl:18-36） | 每叶 1 个 centered 证书（37 有理）+ 支级叶 4×37 + atom/tag；kernel 逐项重放 | 新方法 | DIFFERS（SD-2） | 内容下界按字段位数（≈0.74 KB/单 case，≈3 KB/4-case）+ 1 叶 olean 标定；已实测 |
| D3 源码字节 | 145,262 B（m_taylor 62,801 + m_verifier 73,597 + certificate 8,864） | centered.c 60,783 B + BranchCheck.lean 4,000 B + emitter/analyze/boxmap ≈25,000 B = ≈90 KB（不含生成数据） | 0.62× | PARITY | 生成数据（20×13 KB）计 D2/D4 |
| D4 产物字节 | LCF ≈0（定理内存值） | 单 case 叶 olean 167,648 / 168,488 B；支级 4-case 叶 241,616–327,448 B；checker 119,784 B；9,658 叶 ≈1.9 GB | 结构性 | STRUCTURAL-DIFF（SD-1） | 内容下界 ≈0.74–3 KB/叶；olean/内容 ≈110–227×；量产需打包/共享（未做） |
| D5 计算成本 | 256.8 CPU·h / 234 叶（nli-campaign:1762） | recut ~0.13 h（partial）+ branchfile ~0.1 h + kernel 9,658×0.24–0.36 s ≈0.70 h → ≈0.9 CPU·h | ≈0.0035× | PARITY | 实测 0.24–0.36 s/叶（含 `decide +kernel`）；语义桥/glue 未计 |
| D6 信任类别 | HOL LCF 内核 | 标准三 + 0 sorryAx（地面算术/组合覆盖）；`branch_sound` 的 hbridge 未形式化 | 同类 | PARITY（桥 UNRESOLVED） | 与单盒 checker 同边界 |
```

### 6.4 预算与覆盖

- **BUDGET_EXHAUSTED**：整库 recut 在 20,866 节点 / 10,421 叶截断（~7.5 min 单核，
  RSS 2.0 GB）；**已覆盖**该 DFS 前缀的全部叶（C/O/L 分类、rh 分布、支级 overlay
  抽样 205/205 O 叶）；**未覆盖**：完整深度-34 树的剩余子树（叶数只会更多）、rh=9/12 的
  ≈69 个开叶的进一步分裂、L 694 叶的 bank `var_lt` 层处理、完整 recut 的墙钟。
- 该预算只产生 BUDGET_EXHAUSTED，**不判**数学 NO-GO；不得把 partial 投影写成 bank 已闭。
- G3 的两棵真实子树（B1/B2）另行实测 9/11 叶（完整树，非 partial）。

## 7. 预算与合规

- 计算：C batch 153 s（07:41:13→07:43:46）/ 1.6 GB；重剖 0.91+0.43 s；
  prod recut 见 §6；Lean 22 次编译合计 <8 s（单次 0.23–0.36 s，≤435 MB）；
  Python 测量（20 盒 × 4 case 指标、密集抽样）≈3 min。全程 ≤1 lean、无 `exec`、
  无 `lake build`、certtm 未触碰；585 基座零改动。
- 池：未建池（只读 pilot oleans）；工作目录/快照 `find -type l` = 0；主仓
  `.lake` 未触碰。
- 止损：单文件均 <450 行（BranchCheck 110 行；centered.c 为本车道既有 1,191 行文件的
  增量修改，新增 ~260 行；20 个数据文件为生成物）。无 3 轮结构性卡死。
- production recut 若触预算，只报 `BUDGET_EXHAUSTED` 与已覆盖/未覆盖，不据此判数学。

## 8. UNRESOLVED / 下一步

1. **fat 口径**：§9 的“按活跃子域测”与卡定的 640 点诊断口径不完全一致。本轮同时报
   `fat_whole`（640 点，§9 阈值 2.2 的来源）与 `fat_active`（活跃点，收敛值
   2.26–2.32）。3 个 B2 盒在两种口径下都略超 2.2（≤0.071/≤0.12）；要真正压到
   ≤2.2 需要**活跃子域约束的 TM**（在 guard 符号约束下收紧相关子表达式区间），
   本轮未实现。
2. **语义桥**：`branch_sound` 的 `hbridge`（case 函数下界 = f 下界）未形式化；kernel
   只证地面算术 + 覆盖。与单盒 checker 同一 UNRESOLVED。
3. **atom 30 的函数等价**：03/41 结构相等合并；30 是变量置换写法，采样符号一致但
   无形式化对称性证明，未合并（故 4 case 而非 2）。合并需 bank 对称性引理。
4. **production 投影**：见 §6 的 BUDGET_EXHAUSTED 说明；完整整库 recut 需要更长
   窗口（当前表示下 O 叶在 depth 34 仍未闭，支级证书能闭一部分，见 §6）。
5. **D4 打包**：支级 4-case 叶 olean 327 KB vs 证书内容 ≈2 KB；量产需多叶打包/共享
   checker 模块。

## 9. ERRATA

1. **C atan d3**（§2）：pilot/guard-split C lineage 的 atan 三阶系数偏大 t⁶（g0=1 时
   64×）；修复后 batch eps median 0.351×、支级 case eps ~10× 更紧、闭包不变。prior
   的 C 侧 eps/fat 数字偏松（sound），Python prototype 数字不受影响。
2. **guard-split 的 λ trade-off 非本质**：其 Python prototype 的正 case λ 0.24–0.29
   来自该 case 的 ε（0.0966）；C 侧 d3 修正 + 分支求值后同 case ε=0.0008，λ=0.0063。
   Python 与 C 的 atan 尾实现差异记录在 Evidence §7.2（两侧都 sound）。
3. **production 数字**：pilot 的 27,223 叶/0.88× 不再引用；以 §6 的实跑为准。
