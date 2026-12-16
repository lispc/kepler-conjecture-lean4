# DELIVERY — `t11-mono-search-w1`
## T11 parity：复刻 HOL `try_mono` 单调剪枝 / 角点限制（零 Lean 叶数探针）

> 车道：`t11-mono-search-w1`（2026-12-02；**零 Lean、只读**；主仓 tracked 零改动，
> `git status --porcelain` 为空）。工作目录 `/tmp/t11-mono-search-w1/`，快照
> `~/c17_backup/lane_snapshots/t11-mono-search-w1/`（0 symlink）。
> 引擎：`t11-755-decomp-audit-w1` 的已验证 T11 镜像（`expr.py`/`f200.py`/
> `jet6_v2.py`/`data/const_literals.json` 字节同一，SHA256 见 `SHA256SUMS`）。
> 对象：`7550003505` 族首析取 `taum > 0.712`，x-space（x_i = y_i²），
> `F_NEG = 0.712 − taum`，149 节点 taum DAG，同 split / 同 `roundQI`/guarded 语义。
> **本车道没有跑任何 Lean / lake / auto_gate / 地图仪器；没有采样估计证书界——
> 单调性判定全部来自区间 Taylor 偏导界。**

---

## §0 一句话结论

**`try_mono` 的效果高度依赖样本：纯 `taum` 的 `1_1_1` 上 0 次触发（0×）；
D 槽样本 `2_2_2` 上 1 次级联触发（x4,x5 → x3），把一棵 1,753 叶的子树换成
10 叶，整体到同一 depth-64 屏障的叶数 2,527 → 784（3.22×），evals 5,115 →
1,631（3.14×）。**

- `1_1_1`：`mono_depth = 50/200` 与 `0` 的搜索树**逐字节相同**（2,292 叶 /
  4,622 evals / 2,329 internal / abort 同格同 pending=37）。1,546 次 `try_mono`
  调用**全部** `Not monotonic`，restrict 成功 **0 次**。原因不是实现缺陷，而是
  结构性的：mono 只在 value bound 未过（`upper ≥ 0`）的 cell 上被调用，而**这些
  cell 上 6 个偏导区间全部跨零**（100 个采样 cell 中离单调最近的一维 deficit
  仍 ≥ 0.0766，0/100 在 1e-2 内）；能判单调的小 cell 早已被 value bound 关闭。
  严格 HOL depth 口径（entry）同样 2,291 → 2,291；把 value bound 收紧到 HOL
  单侧形式（vhol）同样 0 次触发（1,554 → 1,554）。
- `1_1_2`（taum + 1 个 D 槽）：同样 0 次触发（1,947 → 1,947，0/1,201）。
- `2_2_2`（taum + 3 个 D 槽）：唯一有效样本，见上；两次 abort 落在**完全相同的
  depth-64 cell**（lo/hi 逐字相同，pending 60），故叶数差可归因于 mono 子树。

**判词：不为 `1_1_1`/`1_1_2`（当前 T11Pilot 可发射的纯 taum 类）集成
`try_mono`；`2_2_2` 类的 D 槽条目上实测有 3.2× 收益，但 T11Pilot 目前不发射
D 槽条目——若后续扩到 2_2_2 类，再按 §6 清单评估集成成本。**

---

## §1 对象、引擎与基线复现

### 1.1 对象

`mainEstimate_7550003505_1_1_1` 的首析取（D 槽全 0）：

```
taum y1 y2 y3 y4 y5 y6 > 0.712
y ∈ [2,2.52]^3 × [3.01,3.915]^3
```

x-space 引擎（`x_i = y_i²`，盒 `[4, 3969/625]^3 × [90601/10000, 15327225/1000000]^3`）：

- `TAUM_X` 逐字镜像 `SphereKit.taum`（`solY`/`lnazim`/`ly`/`const1`）与
  `LocalAuto1` 的 `dihY`/`deltaY`（`targets.py`；`float_check.py` 对
  `taum_mirror.taum` 400/800 点对表，max |diff| 4.9e-14）。
- 叶判据：`up = Jf.v.hi + Σ w_i|g_i| + err/2 < 0`（`jet6_v2` = Lean kit 的
  `dVB` 语义；与 landed 引擎一致）。
- split：最宽维（half-width 最大、首个并列）、中点二分。

### 1.2 基线精确复现（fidelity gate）

`mono_depth=0 / max_depth=64 / leaf_cap=20000 / depth_mode=eval-first`：

| 指标 | landed `t11-755-decomp-audit-w1` | 本车道 `logs/mono0_111_stats.json` |
|---|---|---|
| leaves | **2,292** | **2,292** |
| internal | **2,329** | **2,329** |
| evals | – | **4,622** |
| max construct depth | 64 | 64 |
| ABORT | MAX_DEPTH=64，37 pending | max_depth=64，**pending=37** |
| wall | 512.77 s | 470.09 s |

**逐项相同**（含 pending=37；见 Evidence §E1）。这保证 mono 对比不是引擎差异。

---

## §2 `try_mono` 复刻：HOL ↔ 代码逐行对照

HOL 源：`reference/flyspeck/formal_ineqs/`。

| HOL | 行 | 本车道实现（`scripts/mono_search.py`） |
|---|---|---|
| `check_cell`（taylor → upper<0 pass → lower≥0 false → mono） | `informal/informal_search.hl:102-149` | `Searcher.construct`：`build_cell` → `up<0` leaf / `lb>=0` false / 否则 mono |
| mono 分支（`opt.mono_depth > 0`；`{opt with max_depth = opt.mono_depth}`） | `informal_search.hl:137-143` | `if self.mono_depth > 0 ... try_mono`；子搜索 `construct(lo2,hi2,0,self.mono_depth)` |
| 单函数 catch → `check true rest` | `informal_search.hl:140-141, 144-145` | `except ConstructionError` → 回滚 committed leaves → 正常 split |
| `try_mono` | `informal_search.hl:151-179` | `Searcher.try_mono` |
| `mono` 递归（`zip (1--ti.n) dom.w`，`gt0_float w`） | `informal_search.hl:153-170` | `for i in range(6): w=(hi-lo)/2; if w>0: ...` |
| decr：`upper < 0` → `decr_flag=true`；incr：`lower ≥ 0` → false | `informal_search.hl:157-168` | `U_i < 0` / `L_i >= 0`（下） |
| 无单调变量 → `failwith "Not monotonic"` | `informal_search.hl:173-175` | `ConstructionError('not_monotonic')` |
| 同时 restrict 全部单调变量 + 递归 | `informal_search.hl:176-179` | 逐维 collapse 到端点后递归 |
| `restrict_domain`（decr=左端点 lo，incr=右端点 hi；w=0、y=端点） | `informal_search.hl:51-62` | `hi_i←lo_i` / `lo_i←hi_i`；`mk_ctx` 重算 y/w（w=0） |
| `construct_certificate0`（depth guard、pass、false、split） | `informal_search.hl:181-205` | `Searcher.construct` |
| `split_domain`（`t = domain.y` 中心；`find_max` 首个最大 half-width） | `informal_search.hl:42-49` | `widest_dim` + 中点 |
| 默认 `mono_depth = 0` | `informal_search.hl:236` | `--mono-depth 0`（基线） |
| 生产 `mono_depth = 200` | `informal_search.hl:266`；`verifier/m_verifier_main.hl:561`（`allow_derivatives` → 200） | `--mono-depth 200` |
| 偏导上界 `df_hi + Σ_j w_j·dd_ij_upper` | `taylor/m_taylor.hl:1421-1484`（upper/lower） | `partial_mode='hol'`（默认）：`U_i = g_i.hi + Σ_k w_k·e_ik.hi`，`L_i = g_i.lo − Σ_k w_k·e_ik.hi` |
| 值上/下界 `f_hi + b + err/2` / `f_lo − b − err/2`，`b=Σw·df_hi`，`err=Σw_i(w_i dd_ii+2Σ_{j<i}w_j dd_ij)` | `taylor/m_taylor.hl:1179-1258` | （a）默认 = landed 引擎 `Σw|g|` + `Σw|e|`（**与 2,292 基线同源**）；（b）ablation `--value-mode hol` = 逐字 HOL 公式 |

### 2.1 语义备注（逐条对齐，不把 mono 当启发式）

1. **偏导界是区间/Taylor 界，不是采样**：`U_i/L_i` 来自与 value bound 同一个
   cell jet 的 `g`/`e` 通道；`partial_mode='hol'` 用 m_taylor 的单侧 `dd_hi` 误差
   （`L_i` 也用 `Σ w·dd_hi`，与 HOL lower 一致——不是 `dd_lo`）。
2. **restrict 端点**：decr（对 f 递减）→ 左端点 `lo_i`（HOL `left_flag=true`）；
   incr → 右端点 `hi_i`。宽度置 0；后续 split 永不碰该维。
3. **mono_depth 是新鲜预算**：每次 `try_mono` 的递归 `construct` 都从 depth 0 开始、
   以 `mono_depth` 为上限（HOL `{opt with max_depth = opt.mono_depth}`）；
   与外层 depth 无关。嵌套 mono 也各自用 `mono_depth`。
4. **失败 fallback**：`Not monotonic` / 子搜索 depth / 子搜索 `False result` /
   子搜索 build 失败 → 丢弃整个 mono 尝试（含其已 commit 的叶），回到当前 cell 的
   “最宽维二分”。与 HOL 的 `with Failure | Division_by_zero | Construction_error →
   check true rest` 同。
5. **通过值**：mono 子搜索的叶就是证书叶（HOL `Cell_result (Result_mono …)` 直接
   替换当前 cell 结果），叶数按最终树计。
6. **偏差（明确记录）**：
   - `depth_mode`：HOL 在 `construct` 入口查 `depth >= max_depth`（`:184-185`）；
     landed 参考引擎先 eval 后查（depth==max 的 pass cell 算叶）。两种模式都实现：
     `eval-first`（默认，复现 2,292）与 `entry`（严格 HOL）；1_1_1 实测两者
     在 depth 64 处有极小差异，见 §3.3。
   - **value bound**：默认用 landed 引擎的 `Σw|g| + Σw|e|`（Lean kit `dVB` 语义），
     **不是** HOL 的单侧 `Σw·df_hi + Σw·dd_hi`。用 HOL 形式会改变叶数（ablation
     见 §3.3），故 mono 的 effect 只在“同引擎”下与 2,292 可比。
   - 常数舍入：exact rational + `2^-256` round（Lean kit），不是 HOL ifloat pp。

---

## §3 T11 `1_1_1` 实测（同 149 节点 DAG、同 split）

命令模板：

```
python3 -I mono_search.py --sample 755_1_1_1 --mono-depth {0,50,200} \
    --max-depth 64 --leaf-cap 20000
```

### 3.1 主表（默认引擎：`Σw|g|` value bound，`partial_mode=hol`）

| run | mono_depth | leaves | evals | internal | build_fails | try_mono calls | restrict 成功 | fallback(none) | max leaf depth | abort | min lb / margin | wall |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| m0 | 0 | **2,292** | 4,622 | 2,329 | 784 | – | – | – | 64 | depth 64, pending 37 | −3.4136 / 9.17e-4 | 470.1 s |
| m50 | 50 | **2,292** | 4,622 | 2,329 | 784 | 1,546 | **0** | 1,546 | 64 | depth 64, pending 37 | −3.4136 / 9.17e-4 | 557.5 s* |
| m200 | 200 | **2,292** | 4,622 | 2,329 | 784 | 1,546 | **0** | 1,546 | 64 | depth 64, pending 37 | −3.4136 / 9.17e-4 | 565.7 s* |

\* wall 为 10 个并发 python 进程（12 核）下的墙钟，仅参考；leaf/evals/树逐项相同，
故 mono 的 **eval 计数零增量**（失败调用复用同一 cell 的 jet，不新增 build）。
墙钟差在 10 并发下 +19%，不能归因于 mono；单跑未测（见 §7 UNRESOLVED 4）。

**字节级复核**：`logs/mono0_111_leaves.jsonl`、`mono50_111_leaves.jsonl`、
`mono200_111_leaves.jsonl` 三者的 SHA256 **完全相同**（`c3c00ace44caa122…`，
2,292 行）；`entry m0/m200` 同（`f5cff41458f1375f…`，2,291 行）；`vhol m0/m200`
同（`abb8a31e50e48247…`，1,554 行）；`1_1_2 m0/m200` 同（`760de99fd81b8f0f…`，
1,947 行）。即 mono 在整个搜索树上连一个叶盒/上界/深度都没有改变。

**ABORT 位置（三者相同）**：x-space cell
`lo ≈ [4, 4, 4, 10.6100, 10.6233, 12.1903]`, `hi ≈ [4.0023, 4.0023, 4.0023, 10.6111, 10.6269, 12.1937]`
（y ≈ `[2.0006, 2.0006, 2.0006, 3.2573, 3.2594, 3.4915]`，宽 ~1e-3）。
原因 = `atn |t| > 1`，`|t|` 区间 `[0.99261989254, 1.00028952287]` —— 与 landed
audit 记录的 `AtanN` 阻断同格，不是 margin 失败（该 cell 的真值 f ≈ −2.39）。

### 3.2 为什么 mono 没触发（量化）

- `try_mono` 只在 value bound 未过的 cell 上被调用：1_1_1 中 1,546 次；
  剩余 784 次 build 失败（sqrt/atn/inv 域）连 Taylor 都没算出来，HOL 同样不会进 mono。
- 1,546 次全部 `Not monotonic`。`none_samples`（前 100 个失败 cell，depth 15-18）
  的逐维 deficit `d_i = min(U_i, −L_i)`（>0 即该维不可判单调）：
  - 每个 cell 的最佳维 deficit：min 0.0766 / median 0.2560 / p90 0.8708 / max 2.3504；
  - 100 个 cell 中 **0 个** 最佳 deficit < 1e-3，**0 个** < 1e-2。
  即偏导区间离“可判号”都还很远，不是差一点。
- 反向检查：随机 cell（`probe_partials.py`，80/scale，`partial_mode=hol`）：

| cell 全宽/盒宽 | build ok | up ≥ 0 | 其中 mono≥1 维 |
|---|---|---|---|
| 0.15 | 58 | 8 | **0** |
| 0.05 | 75 | 0 | – |
| 0.02 | 77 | 0 | – |
| 0.005 | 78 | 0 | – |

小到能判单调的 cell 的 value bound 早已 <0（不需要 mono）；value bound 过不去的
cell 上偏导区间必跨零。这正是 `|g|`/`|e|` 型 value bound 与偏导界共用同一个
二阶误差项的后果（两者 loosening 同源）。

### 3.3 Ablations（分离“引擎太松”与“mono 无效”）

| run | mono_depth | value bound | leaves | evals | try_mono calls | attempts / success | abort | wall |
|---|---|---|---|---|---|---|---|---|
| wide | 0 | `Σw|g|` | **≥5,000（截断）** | 10,012 | – | – | 未 abort（截断于 1,239.7 s） | 1,239.7 s |
| vhol | 0 | HOL 单侧 | **1,554** | 3,146 | – | – | depth 64, pending 37（同 AtanN cell） | 378.6 s |
| vhol m200 | 200 | HOL 单侧 | **1,554** | 3,146 | 808 | **0 / 0** | depth 64, pending 37（同 cell） | 336.3 s |
| entry m0 | 0 | `Σw|g|` | **2,291** | 4,620 | – | – | depth 64, pending 38 | 577.8 s |
| entry m200 | 200 | `Σw|g|` | **2,291** | 4,620 | 1,546 | **0 / 0** | depth 64, pending 38 | 575.9 s |

- **wide-atn**（Lean 686431721 的 Python 镜像，tag-11 规则：`max(|Ic|)>1 ∨
  max(|Ib|)>1`，两通道都用 wide box）：abort cell 在 wide 下可建且 pass
  （`up=-2.3876`，6 维全单调），见 `logs/probe_abort_wide.jsonl`。用来回答
  “AtanN 是否只是域阻断、mono 能不能在解阻后压叶”。
- **vhol**：HOL 单侧 value bound（`b=Σw·g_hi`、`err=Σw_i(w_i e_ii+2Σ w_j e_ij)`，
  `up=f_hi+b+err/2`、`lb=f_lo−b−err/2`）下同一搜索。目的：若 mono 在更紧的
  value bound 下触发，说明瓶颈是引擎的 `|g|` 形式而不是 mono 本身。
- **entry**：严格 HOL 的 depth 入口检查（depth==max 的 pass cell 不算叶）。
  用于量化 §2 备注 6 的边缘差异。实测：entry 基线 **2,291** 叶（比 eval-first
  少 1 叶）/ 4,620 evals / abort pending 38；`entry + mono200` 与 `entry` 基线
  逐项相同（1,546 次调用全 none）——说明 depth 边缘不影响 mono 判词，且严格 HOL
  口径下 mono 同样是空操作。

- **vhol + mono200**：与 vhol 基线逐项相同（1,554 叶 / 3,146 evals / 808 次
  try_mono 全 none / 0 attempts）。即**即使把 value bound 收紧到 HOL 单侧形式，
  mono 依然一次都不触发**——NO-GO 与 value-bound 形式无关。
- **wide**：已越过 2,292 叶的 AtanN 阻断并继续；在 5,000 叶 / 10,012 evals /
  1,239.7 s 处按车道截断（**不是 ABORT**，没有写出 stats JSON；最后进度行见
  `logs/run_mono0wide_111.out`）。说明 wide 分支确实解除了该 AtanN 域阻断，
  之后的搜索仍需 >5,000 叶才走到下一屏障；未跑 wide+mono（1_1_1 在默认/vhol
  下 mono 已证明 0 触发，预期同样 0，未耗算力）。

---

## §4 额外 T11 样本（首析取，同口径）

表达式（`targets.py`，逐字 Lean）：

- `1_1_2`: `F_NEG = 0.712 − (taum + mud135(2,2,2) − sol0)`
  （`r755D234_1 = r755D126_1 = 0`，`r755D135_2 = yOfX(mud135xV1 2 2 2) − sol0`）。
- `2_2_2`: `F_NEG = 0.712 − (taum + mud234(2,2,2) + mud126(2,2,2) + mud135(2,2,2) − 3·sol0)`。
- 点对表：`float_check.py` 800 点对 `taum_mirror.taum + t11_aux.r755D`，
  max |diff| 4.9e-14（含 `Real.sqrt` 负输入=0 的 junk 分支）。

| sample | mono_depth | leaves | evals | internal | build_fails | try_mono calls | attempts/success | abort | wall |
|---|---|---|---|---|---|---|---|---|---|
| 1_1_2 | 0 | **1,947** | 3,932 | 1,984 | 784 | – | – | depth 64, pending 37 | 577.0 s |
| 1_1_2 | 200 | **1,947** | 3,932 | 1,984 | 784 | 1,201 | **0 / 0** | depth 64, pending 37 | 587.2 s |
| 2_2_2 | 0 | **2,527** | 5,115 | 2,587 | 361 | – | – | depth 64, pending 60 | 1,059.8 s |
| 2_2_2 | 200 | **784** | 1,631 | 844 | 361 | 486 | **2 / 2** | depth 64, pending 60 | 285.4 s（重跑） |

- `1_1_2` 的 abort cell 与 `1_1_1` 同邻域（x4≈10.610, x5≈10.623, x6≈12.191），
  仍是 `AtanN |t|>1`；ABORT 同 pending=37。
- `2_2_2` 是唯一出现 mono 成功的样本：`mono_dim_hist = {'2':1, '3+4':1}`
  （一次 restrict x3，一次 restrict x4,x5），`mono_wasted_evals=0`。
  attempt log（重跑 `logs/mono200_755_2_2_2_attempts_stats.json`，日志序=内层先）：
  - 外层（全局 depth 25）：restrict x4,x5（decr）→ 子搜索 20 evals / 10 叶；
  - 内层（该子搜索的 depth 0）：再 restrict x3（incr）→ 19 evals / 10 叶。
  即一次两级 restrict 级联（x4,x5 → x3）把所在 cell 以 10 叶关闭；
  其余 764 叶为非 mono 工作。
  784 叶即 ABORT（abort cell x4≈9.06、x6≈12.00 的 D-sqrt/AtanN 域）。**关键**：
  mono0 与 mono200 的 abort cell 的 lo/hi **逐字相同**（`x4∈[90601/10000,
  …], x5∈[…]`, `x6∈[15357203/1280000, …]`），pending 均 60；两树在 depth-25 的
  被关 cell 之外完全相同，故 2,527−784 = 1,743 叶的差可归因于 mono 子树：
  mono0 该 subtree 有 1,753 叶，mono200 用 10 叶关闭（**175×** 局部压缩）。
- **口径**：只测首析取 P。`1_1_1/1_1_2/2_2_2` 的 P 在全盒为真
  （`analysis_755.json` minP=1.0499/0.7828/0.9889），但 P 里 `mud` 的
  `sqrt(delta)` 在负 delta 区按 Lean junk 值=0；kit 的 `sqrtUnaryBox`
  要求输入正，故这些区域本搜索不可闭（由语句的 c-slot 等其它析取承担）。
  这不是 mono 的缺陷，也不伪造叶数——标 UNRESOLVED（多析取 dispatch 未建模）。

---

## §5 判词

1. **`1_1_1`（纯 taum，当前 T11Pilot 可发射类）：NO，0×**。2,292 → 2,292
   （mono 成功 0/1,546；deficit 中位 0.256、最近 0.077）。严格 HOL depth 口径
   （entry）2,291 → 2,291；HOL 单侧 value bound（vhol）1,554 → 1,554。
   失效机制与 value-bound 形式无关：mono 的触发面（value bound 未过的 cell）与
   偏导可判号面不相交。
2. **`1_1_2`（taum + 1 个 D 槽）：NO，0×**。1,947 → 1,947（0/1,201）。
3. **`2_2_2`（taum + 3 个 D 槽）：YES，≥2×**。一次两级级联 restrict
   （x4,x5 decr → x3 incr）把 depth-25 的 cell 以 10 叶关闭；mono0 在同一
   abort cell（lo/hi 逐字相同，pending 60）前需要 2,527 叶 / 5,115 evals，
   mono200 只需 784 叶 / 1,631 evals —— **3.22× 叶 / 3.14× evals**。
   被替换子树 = 1,753 叶 → 10 叶（175× 局部）。
4. **结论**：`try_mono` 不是普遍无效，而是**按目标形状分裂**：
   - 纯 `taum` / 单 D 槽：0 收益，不值得集成；
   - 3 D 槽且导数在 cell 上可判号（2_2_2 类）：3.2× 收益，值得在扩到该条目族时
     按 §6 清单评估集成。
   当前 T11Pilot 只发射 `1_1_1`（纯 taum），所以**对当前 Lean 引擎的集成建议
   仍是 NO**；`2_2_2` 类的收益是未来 D 槽发射的预备证据。
5. **重测点**：若 T11 发射器扩到 D 槽条目，先用本 lane 的脚本对目标条目测
   mono 触发率/叶数（`mono_search.py --sample ...`）；若触发率仍 ~0.2% 且收益
   集中在个别 cell，需要按工时权衡证书节点复杂度（§6）。

## §6 若要集成：需要的 soundness 引理（供未来工单）

即便本车道判“不集成”，完整清单如下（当前 kit 已有前半）：

1. **偏导界**：`dPB w A i`（`PBqN`）encloses `∂f/∂x_i` on the box（已有，
   `PBq_eqN`）；证书 checker 直接对 `QR` 端点做符号比较（可判定）。
2. **单调性**：`(PBqN J i).hi < 0 → StrictAntiOn f (box) i`（1-D 线段上的
   `HasDerivAt` 符号 → `strictAntiOn`；Mathlib `strictAntiOn_of_deriv_neg` 族）。
3. **角点转移**：对 `x ∈ box`，`f x ≤ f (x with i := lo_i)`（decr）/
   `≥ f (x with i := hi_i)`（incr）；迭代到所有 restrict 维 → 父 cell 的
   `f < 0` 由子 box（w_i=0）的证书 + 单调性推出。
4. **证书节点**：`Result_mono(sts, child)` 新构造子 + `monoStep` soundness，
   在现有 `NLICert`/`Sound.lean` 的 `stdStep` 之上加一层（父 cell jet 的
   `g/e` 数据已在证书内，无需新增解析工作）。
5. **搜索侧**：`mono_depth` 只是生成器预算；证书不携带 depth 计数。
6. 成本：每 mono 节点 +1 层 proof glue；若触发率为 0，纯增证书体积。

---

## §7 约束、未解与复现

- 零 Lean；主仓 tracked 零改动；Python 全部 `-I`；无采样当证书界；
  所有界来自 `jet6_v2` 的区间 Taylor 通道；`reference/` 未动。
- **UNRESOLVED**：
  1. 多析取 dispatch（`P ∨ eulerA<0 ∨ c-slot ∨ s-flag`）未建模；§4 的叶数只对 P。
  2. `1_1_1` 全盒闭合未达成（`delta ≤ 0` 与 `AtanN` 域阻断，与 `try_mono` 无关）；
     wide-atn 只解 `|t|>1`，不解 `sqrt(delta≤0)`。
  3. `mono_depth > 200` 未扫（HOL 生产即 200；在本引擎上 50 与 200 已同树，
     再大无意义）。
  4. wall 时间在并发下测量（见 §3.1 注）；wide 全盒搜索在 5,000 叶处截断，
     没有最终叶数/闭合结论。
  5. `2_2_2` 的 3.22× 是“到同一 depth-64 屏障的叶数”之比；屏障之后的完整证书
     还需要同样多的额外叶（两边相同），故完整证书的相对收益会小于 3.22×
     （绝对节省 1,743 叶不变）。
- 复现：

```
cd /tmp/t11-mono-search-w1/scripts
python3 -I mono_search.py --sample 755_1_1_1 --mono-depth 0   --max-depth 64 --leaf-cap 20000
python3 -I mono_search.py --sample 755_1_1_1 --mono-depth 50  --max-depth 64 --leaf-cap 20000
python3 -I mono_search.py --sample 755_1_1_1 --mono-depth 200 --max-depth 64 --leaf-cap 20000
python3 -I mono_search.py --sample 755_1_1_1 --mono-depth 0   --max-depth 64 --leaf-cap 20000 --wide-atn 1
python3 -I mono_search.py --sample 755_1_1_1 --mono-depth 0   --max-depth 64 --leaf-cap 20000 --value-mode hol
python3 -I mono_search.py --sample 755_1_1_1 --mono-depth 0   --max-depth 64 --leaf-cap 20000 --depth-mode entry
python3 -I mono_search.py --sample 755_1_1_2 --mono-depth 200 --max-depth 64 --leaf-cap 20000
python3 -I mono_search.py --sample 755_2_2_2 --mono-depth 0   --max-depth 64 --leaf-cap 20000
python3 -I mono_search.py --sample 755_2_2_2 --mono-depth 200 --max-depth 64 --leaf-cap 20000
python3 -I float_check.py
python3 -I probe_partials.py --sample 755_1_1_1 --random 80 --scale 0.15 --partial-mode hol
python3 -I analyze_none.py logs/mono50_111_stats.json
```

- 产物清单：`DELIVERY.md`、`Evidence.md`、`results.tsv`、`scripts/`、`logs/`、
  `data/`、`SHA256SUMS`。
