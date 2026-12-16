# DELIVERY — `t11-755-decomp-audit-w1`（T11 `7550003505` 模板族成本分解审计 · 零 Lean）

> 车道：`t11-755-decomp-audit-w1`（2026-12-02；**零 Lean、只读**；主仓 tracked 零改动）。
> 审计时主仓 HEAD：`88d77cd74875b79575f9e503b8641fad8cf1b2c4`；审计期间 HEAD 漂移到
> `d423a7057`（其他车道提交），本车道 tracked 零改动；行号以 `88d77cd7` 为准（新 HEAD
> 下复核 `Nli.lean:3955/4012`、`LocalAuto1.lean:1574/1631` 未变）。
> 输入：`t11-quickwin-census-w1` 快照、HOL `reference/flyspeck/azure/results/output/**/stdout`、
> `lean/Kepler/Text/LocalAuto1.lean`、`lean/Kepler/Nli/Assembly/Nli.lean`、
> `t11-bfarm-pilot-w1` / `t11-deriv-cert-channel-w1` / `t11-hybrid-cert-w1` /
> `t11-box-memo-w1` / `t11-checker-defix-w1` / `certkit-pilot-w1` 快照。
> 产物：本文件、`Evidence.md`、`data/decomp.tsv`（35 行）、`logs/`、`scripts/`、`SHA256SUMS`。
> **判词口径**：所有 Lean 叶数/成本均为「当前证据/估计」；唯一实测叶数是 `1_1_1` 的零 Lean
> B&B 分区搜索（同 `t11-bfarm-pilot-w1` 的 jet6_v2 引擎）。未跑 Lean、未做 kernel 验证；
> 不判数学真值，不判 NO-GO。§7.2 适用范围：当前表示 / 当前 checker / 单机。

---

## §0 一句话结论

1. **主导因子 = 叶数，不是每叶 kernel。** 35 条合计 HOL 2,208.47 CPU·h / 6,320 个 HOL
   subcase（= 1,258.0 s/subcase）。按 census 的 45×/54×/81× 外推，Lean 侧 99,381–178,886
   CPU·h；在每叶 60 s 下 = 5.96M–10.73M 叶，**叶数比 943×–1,698×**，而每叶成本因子只有
   **0.0477**（Lean 每叶比 HOL 每叶便宜 ~21×）。换 37.23 s/70 s 每叶，叶数比 809×–2,737×，
   每叶因子 0.0296–0.0556。**乘数 ≈ 叶数比 × 每叶折扣；每叶折扣是「省」，不是「费」。**
2. **A2：根级 margin 不够，但叶级 B&B 有强信号。** 35 条里第一析取的最大采样 margin
   只有 **+0.3379**（`1_1_1`），低于 `Leaf0` 的 A2 回归 **0.3853**（+0.0389 → −0.3464）
   和 A2 车道头条 0.57（以 Leaf0 回归为代理）；**根级 A2 一条也闭不了**。但 A2 是逐叶
   证书：B&B 把盒切小后，
   一阶均值界可以过。`1_1_1` 的 jet6 搜索：exact 到 **2,292 叶（1.72% 体积）** 时
   **ABORT at MAX_DEPTH=64**（37 pending），均值密度外推 ~1.2×10^5、median 外推
   ~5.2×10^5；A2 到 **746 叶（1.74%）** 时在
   `AtanN |t|>1` 域 **ABORT**（37 pending / depth 64，不是 margin 失败）。A2 叶均值
   体积是 exact 的 2.8× ⇒ 叶数约 **0.35×**；每叶 2.31 s vs landed 14.3–25.4 s
   （6.2–11.0×）⇒ 预计 **10–30× 优于 exact / 0.2–2× HOL**。**判词：条件 GO——
   需先给 Python 搜索/发射器补 `AtanN |t|>1` wide branch（Lean 侧已落库 `686431721`）。**
3. **19/16 是采样层分类，不是证书层分类。** 在 census 的 3000 点/seed 8 协议下 19/16
   精确复现；但**35 条没有任何逐条证书**（全 `sorry`，无 `C7550003505*` 文件），且 19 条里
   **只有 4 条真正全域第一析取**（`1_1_1`、`1_1_2`、`1_2_2`、`2_2_2`）；其余 15 条有小负区
   （margin 低到 −1.081）。**ERRATA 三条见 §6.3。**
4. **T11Pilot 只能直接发射 `1_1_1`（Lean 侧）。** 35 条中唯一 D 槽全 0
   （=纯 `taum > 0.712`）的是 `1_1_1`；它的 DAG 与 pilot `7881254908` 的 149 节点
   `taum` 完全相同，Lean 侧只需换盒/阈值；**搜索/发射器仍需补 `AtanN |t|>1` wide
   branch**（本次搜索 ABORT 的根因）。另外 3 条 uniform 需要 `mud126/135` AST 扩展；
   15 条 near-uniform 需要多析取 dispatch；15 条含 4 的条目是 **c-slot 多项式路线**，
   T11Pilot 不适用。

---

## §1 对象、集合与边界

### 1.1 35 条集合

`7550003505 a b c`，`0 ≤ a ≤ b ≤ c ≤ 4`，共 `C(5+3-1,3) = 35` 条。Lean 声明：

- `mainEstimate_7550003505_a_b_c : Prop := r755Ineq_t11 a b c`
  （`lean/Kepler/Text/LocalAuto1.lean:1574–1676`；35 条逐条行号见 `data/decomp.tsv` 的 `def_line`）。
- 证明项 `nliT11_7550003505_a_b_c : mainEstimate_... := sorry`
  （`lean/Kepler/Nli/Assembly/Nli.lean:3955–4057`；逐条行号见 `tsv` 的 `thm_line`）。

陈述形状（逐字见 `LocalAuto1.lean:1352–1358`）：

```lean
r755Ineq_t11 i234 i126 i135 : Prop :=
  ∀ y1 … y6, 2 ≤ y1 → y1 ≤ 2.52 → … → 3.01 ≤ y6 → y6 ≤ 3.915 →
    taum y1 … y6 + r755D234_t11 i234 y + r755D126_t11 i126 y + r755D135_t11 i135 y > 0.712
    ∨ yOfX eulerAX_t11 y < 0
    ∨ r755C234_t11 i234 y ∨ r755C126_t11 i126 y ∨ r755C135_t11 i135 y
    ∨ (if i234 = i126 then y6 < y4 else False)
    ∨ (if i126 = i135 then y5 < y6 else False)
```

盒 = `[2,2.52]^3 × [3.01,3.915]^3`（6 维全自由）。7 槽 = 1 个 `taum+D` 主析取 +
`eulerA<0` + 3 个 c-guard + 2 个 s-flag。

### 1.2 两个代表件（先量后投）

| | 样本 A（第一析取类） | 样本 B（非第一析取类） |
|---|---|---|
| id | `7550003505_1_1_1` | `7550003505_4_4_4` |
| Lean 陈述 | `mainEstimate_7550003505_1_1_1`（`LocalAuto1.lean:1631`）；证明 `nliT11_7550003505_1_1_1`（`Nli.lean:4012`） | `mainEstimate_7550003505_4_4_4`（`LocalAuto1.lean:1574`）；证明 `nliT11_7550003505_4_4_4`（`Nli.lean:3955`） |
| 盒/维度 | `[2,2.52]^3×[3.01,3.915]^3`，6 维 | 同左，6 维 |
| 证书来源 | **无**（`sorry`；无 `C755…` 文件/olean） | **无**（同上） |
| 第一析取 | `taum > 0.712`（D 槽全 0） | `taum − 3·sol0 > 0.712`（D 槽全 `−sol0`） |
| 采样 min P | **1.04991989**；margin **+0.33792** | **−0.60393691**；margin **−1.31594** |
| 采样全域第一析取？ | **是**（60k+下降，P>0.712） | **否**（P 覆盖 37.4%） |
| 实际工作析取（采样） | P 覆盖 100%；非 P 并集 85.6%（P 在 14.4% 的盒上是唯一析取） | **非 P 覆盖 100.00%**：c-slot(i=4) 95.47%，`y6<y4`/`y5<y6` 49.5%/50.2%，`eulerA<0` 15.2% |
| HOL | **594,370.3 CPU·s = 165.1 h；204 subcases；2,913.6 s/subcase** | **11,159.2 CPU·s = 3.1 h；24 subcases；465.0 s/subcase** |
| 选样理由 | 唯一纯 `taum`（D=0）；同 DAG pilot 可复用；最大 margin | 最便宜 HOL；非第一析取的极端；c-slot 覆盖最高 |

> **前提勘误**：工单写「19/35 第一析取已有逐条证书」。实际 **0/35 有逐条证书**；census
> 本身写「无证书」。19 只是「采样 ≥99.9% 覆盖」，不是证书。详见 §6.3 ERRATA-1。

---

## §2 叶数

### 2.1 HOL 叶数（实测，可复算）

HOL `ineq` 的每个 `Time (prep-7550003505 a b c,k)` 是一个 bisect/frac 叶盒定理。
`t11-quickwin-census-w1/logs/hol_times_dedup.tsv` 按 `(id,k)` 取 max 后：

- 35 条：**6,320 个 subcase**；**7,950,475 CPU·s = 2,208.47 CPU·h**；
  **1,258.0 s/subcase**（全族均值）。
- 逐条范围：24–425 subcases；129.3–2,913.6 s/subcase。
- 样本 A `1_1_1`：204；样本 B `4_4_4`：24。
- 这是 HOL 的「叶」，不是 Lean 叶；HOL 每个叶盒还带自己的高精度区间证书，所以
  每叶成本远高于 Lean 的 `decide +kernel`。

### 2.2 Lean 叶数（样本 A 实测；其余 UNRESOLVED）

**样本 A `1_1_1`**：用 `t11-bfarm-pilot-w1/work/search_7881254908.py` 同款
jet6_v2 精确有理二阶 Taylor B&B（同 split 策略、同 `roundQI`/guarded 语义）在
6D hex 盒上跑 `taum > 0.712`：

- **L_exact ≥ 2,292 叶**（二阶 Taylor 接受，= landed checker 的 `decide` 叶数代理；
  与 pilot 的 110 叶同一引擎、同一 split 策略）。搜索到 2,292 叶时体积覆盖 **1.72%**
  后 **ABORT at MAX_DEPTH=64**（37 pending，`atn |t|>1`/`invUnaryBox` 域）；
  均值密度外推 **~1.2×10^5**，median 外推 **~5.2×10^5**。最终状态见
  `logs/search_755_1_1_1_v2.out`。
- **L_A2proxy ≥ 746 叶**（一阶均值代理接受；`V.hi + Σw|g| < 0`；保守，真实 A2 用中心
  值盒只会更紧/更少叶）。A2-only 搜索在 1.74% 体积覆盖时 **ABORT at MAX_DEPTH=64**：
  37 个 pending 盒卡在 `atn |t|>1` / `invUnaryBox` 域（`jet6_v2` 快照没有 wide branch）。
- **叶密度比 A2/exact ≈ 0.35**（均值法 43k/122k）；A2 叶均值体积是 exact 的 2.8×。
  该比值与最终叶数都受 `AtanN` 域截断，标 **UNRESOLVED**；但方向明确：A2 叶更粗。
- 命令：`python3 -I scripts/search_755_1_1_1_v2.py`（exact）与
  `python3 -I scripts/search_755_1_1_1_a2.py`（A2），见 `Evidence.md` §E7。

**样本 B `4_4_4`**：不是 `taum` 目标（第一析取 min −0.604），**不能**用同一 B&B 叶数；
它的非 P 覆盖 100%，应走 c-slot/多项式路线。Lean 叶数 **UNRESOLVED**（需单独的多项式
B&B 搜索；旧 0-order `bb_arb` 在 180 s 内探索 30,941 节点未闭合，不能当叶数）。

**其余 33 条**：没有 Lean 发射/搜索。`data/decomp.tsv` 给出**投影反推**叶数
（由 54× 外推 ÷ 每叶成本），并明确标为投影，不是实测：

```
L_Lean(ρ, c) = ρ · HOL_CPU_s / c
ρ ∈ {45,54,81}; c = 37.23 s (149-node taum 实测), 60 s (census 中央), 70 s (755 DAG 上界)
```

逐条 `implied_leaves_rho54_c37_23` / `implied_leaves_rho54_c60` 在 TSV。
全族：**5.11M–17.30M 叶**（c=37.23–70 s，ρ=45–81）。

---

## §3 每叶成本（实测锚）

| 锚 | kernel | 全模块 CPU/wall | RSS | 出处 |
|---|---:|---:|---:|---|
| landed exact Hessian（`Leaf0`，149 节点 taum） | **17.3 s**（A2 车道早先）/ **24.5 s**（hybrid 同轮）/ **25.4–26.2 s**（box-memo） | 37.23 s CPU / 37.73 s wall mean（110 叶 fleet）；wall 22.2–33.5 s | 7.07–7.64 GiB | `t11-deriv-cert-channel-w1/DELIVERY.md` §0.1/§1；`t11-hybrid-cert-w1` §0.1；`t11-box-memo-w1` §1/§3；`t11-bfarm-pilot-w1/CALIBRATION.md` §2.2 |
| A2 一阶均值 | **2.31 s**（同轮）/ 2.8 s（含 soundness 实例化） | 10.65 s wall（两次 fold；单次等价 ~6.5 s） | 6.11 GB | `t11-hybrid-cert-w1` §0.1；`t11-deriv-cert-channel-w1` §0.1/§3 |
| hybrid（97 H + 52 F） | **44.9 s** | 52.37 s | 7.98 GB | `t11-hybrid-cert-w1` §0.1 |
| certkit packed（T11 Leaf0） | 14.3 s（目标 ≤5.5 FAIL） | 18.32 s（目标 ≤8 FAIL） | 7.57 GB | `certkit-pilot-w1/DELIVERY.md` |
| checker-defix round | 29.5 s（1.51× 变慢 FAIL） | — | — | `t11-checker-defix-w1/DELIVERY.md` §3 |

- **样本 A `1_1_1`** 与 pilot 同 DAG（149 节点 `taum`）：每叶 **37.23 s CPU**（110 叶均值）
  是直接代理；kernel 14.3–25.4 s。
- **755 DAG（200–280 节点、含 flat/mud/mudLs）**：每叶 **50–70 s** 是 census/CALIBRATION
  的估计（未实测；`t11-bfarm-pilot-w1/CALIBRATION.md` §5.3）。
- **HOL 每叶**：全族 1,258.0 s；样本 A 2,913.6 s；样本 B 465.0 s。
- **结论**：Lean 每叶比 HOL 每叶便宜 21×（全族）/ 78×（A）/ 12.5×（B，若用 taum 代理）。
  每叶不是乘数的来源；它是**折扣**。

---

## §4 乘数分解

### 4.1 全族（census 外推口径）

| ρ | c_leaf | Lean CPU·h | Lean 叶数 | 叶数比 vs 6,320 | 每叶因子 (c/1,258) | 乘积 |
|---:|---:|---:|---:|---:|---:|---:|
| 45× | 37.23 s | 99,381 | 9,609,760 | **1,521×** | **0.0296** | 45× |
| 45× | 60 s | 99,381 | 5,962,856 | **943×** | **0.0477** | 45× |
| 45× | 70 s | 99,381 | 5,111,020 | **809×** | **0.0556** | 45× |
| **54×** | **60 s** | **119,257** | **7,155,428** | **1,132×** | **0.0477** | **54×** |
| 54× | 37.23 s | 119,257 | 11,531,712 | **1,825×** | **0.0296** | 54× |
| 54× | 70 s | 119,257 | 6,133,224 | **970×** | **0.0556** | 54× |
| 81× | 37.23 s | 178,886 | 17,297,568 | **2,737×** | **0.0296** | 81× |
| 81× | 60 s | 178,886 | 10,733,141 | **1,698×** | **0.0477** | 81× |
| 81× | 70 s | 178,886 | 9,199,835 | **1,456×** | **0.0556** | 81× |

**判词**：所有格子的叶数比都在 **809×–2,737×**，每叶因子都在 **0.0296–0.0556**。
乘数 45–81× 是 **~10^3 的叶数膨胀 × ~10^-1.5 的每叶折扣**；**主导因子是叶数**，
且不是「每叶 kernel 太贵」——每叶 kernel 反而比 HOL 便宜 18–34×。要压乘数，只能压叶数
（或换证书数学），不能靠 checker 微优化（A2/hybrid/box-memo/defix 已各自证明）。

### 4.2 样本 A `1_1_1`（同一 taum DAG，实测每叶）

| 量 | 值 | 出处 |
|---|---:|---|
| HOL CPU | 594,370.3 s | `hol_times_dedup.tsv` |
| HOL 叶 | 204 | 同上 |
| HOL s/叶 | 2,913.6 | 计算 |
| Lean s/叶（同 DAG） | 37.23 s CPU（kernel 14.3–25.4 s） | CALIBRATION §2.2；A2/hybrid/box-memo |
| 每叶因子 | **0.01278**（37.23/2,913.6） | 计算 |
| L_exact（实测下界） | **≥ 2,292**（1.72% 覆盖；ABORT at MAX_DEPTH=64, 37 pending；均值外推 ~1.2×10^5 / median 外推 ~5.2×10^5） | `logs/755_1_1_1_leaves.jsonl` |
| L_A2proxy（实测下界） | **≥ 746**（1.74% 覆盖；ABORT on AtanN 域；均值外推 ~4.3×10^4） | `logs/755_1_1_1_a2_leaves.jsonl` |
| L_A2 / L_exact（密度） | **~0.35**（均值法；A2 叶均值体积 2.8×） | 计算 |
| 实际乘数（exact，按 122k 叶） | `(122k/204) × 0.01278` ≈ **7.6×**；下界 0.14×（2,292 叶）；上界 ~33×（524k） | 计算 |
| 实际乘数（A2，按 43k 叶） | `(43k/204) × (2.31/2,913.6)` ≈ **0.17×**；上界 ~2.0×（524k） | 计算 |
| 54× 投影需要 | 862,100 叶（c=37.23） | `54×594,370/37.23` |

**判词**：`1_1_1` 的真实乘数由叶数比 × 每叶因子决定，而不是 54× 常数。54× 需要
862k 叶，高于当前 median 外推 524k；本样本上 54× 偏保守（估计 6–33×），但**不是
数学排除**——叶数仍是绝对主导。A2 是成本正解：叶更粗 + 每叶便宜，预计 10–30× 优于
exact；前置是 `AtanN |t|>1` 的 Python 搜索/发射器。

### 4.3 样本 B `4_4_4`（非 taum 路线）

- HOL 11,159.2 s / 24 叶 = 465.0 s/叶；若用 taum 代理 37.23 s/叶，每叶因子 0.0801，
  要到 54× 需 16,186 叶——但这条路线**不适用**：第一析取 min −0.604，taum B&B 会在
  第一析取上失败。
- 实际工作析取（采样）：c-slot(i=4) 95.47%；`y6<y4` 49.5%；`y5<y6` 50.2%；`eulerA<0`
  15.2%；**非 P 并集 100.00%**（60k 采样）。⇒ 这是**纯多项式/c-slot 目标**，不是农场。
- Lean 叶数/成本 **UNRESOLVED**；旧 `bb_arb` 0-order 在 180 s 内 30,941 节点未闭
  （`docs/archive/lane-archives/mnt11-census/COST-MATRIX.tsv`），只作难度下界，不作叶数。

---

## §5 margin vs A2

### 5.1 `Leaf0` 的实测（A2 车道）

| 方案 | root `V.lo`（target >0） | 判 |
|---|---:|---|
| landed 二阶 | **+0.0389** | PASS |
| A2 一阶 | **−0.3464** | FAIL |
| A2′ row-sum | −1.547 | FAIL |
| 实测回归（landed→A2） | **0.3853** | +0.0389 − (−0.3464) |
| A2 车道头条「丢 0.57 裕度」 | 0.57 | `t11-deriv-cert-channel-w1/DELIVERY.md:18` |

### 5.2 35 条的第一析取 margin（采样上界）

| 类 | 条数 | min P（采样，60k+下降） | margin = min P − 0.712 | 全域 P>0.712？ |
|---|---:|---|---:|---|
| **uniform** | **4** | 1.04992 / 0.78276 / 0.81122 / 0.98891 | **+0.33792 / +0.07076 / +0.09922 / +0.27691** | **是** |
| near-uniform | 15 | −0.36929 … +0.69527 | −1.08129 … −0.01673 | 否（P 覆盖 99.90–99.97%） |
| `0_0_0` | 1 | +0.32579 | −0.38621 | 否（P 覆盖 99.869%@3k / 99.990%@60k） |
| 含 4（15） | 15 | −1.47186 … −0.05265 | −2.18386 … −0.76465 | 否 |

**根级判词（以 Leaf0 回归为代理）**：**35 条没有一条的第一析取 margin > 0.3853，
更没有 > 0.57**（最大 +0.33792，`1_1_1`）。因此**根级/整盒 A2 一条也闭不了**；A2 要闭，
必须靠 B&B 把盒切到每叶一阶界成立。**「margin 需要 > 多少」的代理答案是：根级 >0.3853
（实测回归）/ >0.57（头条），而 755 最大 0.3379 不够；但叶级 B&B 可改变判据（见 §5.3）。**

### 5.3 叶级 A2（样本 A 实测）

- 对 `1_1_1`，exact B&B 的每个接受叶都满足 `a2_up = V.hi + Σw|g| < 0`（因 exact
  `up = a2_up + err/2 < 0` 蕴含 a2_up < 0），所以 **A2 在 exact 叶集上 100% 通过**；
  额外问题是 A2 自己需要多少叶。
- A2-only 搜索：**L_A2proxy ≥ 746 叶（1.74% 覆盖，ABORT）**；exact：**L_exact ≥ 2,292
  叶（1.72% 覆盖，ABORT）**；密度法 **L_A2/L_exact ≈ 0.35**（A2 叶均值体积 2.8×）。
- A2 每叶 2.31 s vs landed 14.3–25.4 s = **6.2–11.0×** 折扣。A2 净胜条件：
  `L_A2/L_exact < 6.2–11.0`；密度法 0.35 远低于阈值 ⇒ **A2 预计净胜 10–30×**。
- **ABORT 说明**：A2-only 搜索在 746 叶、1.74% 覆盖时撞上 `AtanN |t|>1` 域
  （37 pending / depth 64），不是 margin 失败；`jet6_v2` 2026-11-30 快照没有 wide
  branch。Lean 侧 `AtanN.lean:1486/1498` 已有 `dAtanWide/stepAtanNWide`（`686431721`）。
  ⇒ **判词：条件 GO**；先补 Python 搜索/发射器的 wide branch，再复测最终叶数。
- 注意：本搜索的 A2 界用 `V.hi + Σw|g|`（盒值 + 一阶膨胀）是**保守代理**；真实 A2 用
  中心值盒 `cv`，只会更紧/更少叶。所以 `L_A2proxy` 是 A2 叶数的**上界**。

---

## §6 19/16 核实与 ERRATA

### 6.1 census 协议下的 19/16（复现）

协议：`pts(HEX, 3000, seed=8)`（64 角点 + 3000 随机），判据 `frac_P ≥ 0.999`。
**19 条**（与 census 完全一致）：

```
0_0_1  0_0_2  0_0_3  0_1_1  0_1_2  0_1_3  0_2_2  0_2_3  0_3_3
1_1_1  1_1_2  1_1_3  1_2_2  1_2_3  1_3_3
2_2_2  2_2_3  2_3_3
3_3_3
```

**16 条**：

```
0_0_0  0_0_4  0_1_4  0_2_4  0_3_4  0_4_4
1_1_4  1_2_4  1_3_4  1_4_4
2_2_4  2_3_4  2_4_4
3_3_4  3_4_4
4_4_4
```

### 6.2 修正后的四类（数学上稳定的分法）

| 类 | 条数 | 判定 | 数据源/生成器形状 | T11Pilot 可复用？ | est 行数 | CPU·h（54× 投影；非实测） |
|---|---:|---|---|---|---:|---:|
| **A uniform** | **4** | min P > 0.712 | `1_1_1`：纯 `taum`（D=0）；`1_1_2/1_2_2/2_2_2`：mud126/135 | **`1_1_1` 直接**（换盒+阈值）；其余 3 需 AST 扩展 | 200–250（1_1_1）/ 300–600（其余） | 8,917 / 7,564 / 1,645 / 107（顺 `1_1_1/1_1_2/1_2_2/2_2_2`） |
| **B near-uniform** | **15** | P 覆盖 ≥99.9%，但有小负区（min −1.081…−0.017） | 多析取：P 叶 + c/s/E 小叶 | 间接（PosTree6 可 dispatch，但需 D 项 AST + 分支证明） | 600–1,200/条 | 68,947 |
| **C `0_0_0`** | **1** | P 覆盖 99.869%@3k / 99.990%@60k，min +0.326 | 近 B，差一点 | 间接 | 600–1,000 | 2,214 |
| **D 含 4** | **15** | c-slot(i=4) 95.47%；`4_4_4` 非 P 覆盖 100% | 纯多项式/c-slot，无 taum | **不适用** | 200–500/条 | 29,865（若硬套 54×；实际应远低） |

> 合计：4 + 15 + 1 + 15 = 35。A 的 CPU·h 是 54× 投影；`1_1_1` 的实测叶数会大幅改写它。

### 6.3 ERRATA

- **ERRATA-1（证书）**：工单「19/35 第一析取已有逐条证书」不成立。实际 **0/35** 有证书：
  `find lean -iname '*7550003505*'` 无结果；无 `C7550003505*`；35 条证明项全 `sorry`。
  census 自己写「无证书」。19 只是采样覆盖数。
- **ERRATA-2（uniform）**：`t11_census.tsv` 的 `numeric_margin` 字段写
  「first disjunct uniform for 19/35 triples」不准确。**只有 4/35 真正全域第一析取**
  （`1_1_1`/`1_1_2`/`1_2_2`/`2_2_2`，min P>0.712）；15/19 的 min P 为负
  （低到 −1.081）。正确措辞是「≥99.9% 采样覆盖」。
- **ERRATA-3（19/16 稳定性）**：19/16 是采样分辨率产物。`0_0_0` 在 3k/seed8 为
  99.869%（16 类），在 60k/seed21 为 99.990%（会进 19 类）。不要把 19/16 当证书级
  分区；用 §6.2 的四类（按索引结构 + min P）排期。

---

## §7 三个下一步（按 ROI）

### 下一步 1（最高 ROI）：`1_1_1` 的 A2 + T11Pilot 端到端 pilot

- **做什么**：用实测 `L_exact` / `L_A2` 直接发射 `1_1_1` 的 Lean 叶（先 landed exact，
  再 A2），闭 `nliT11_7550003505_1_1_1`。
- **为什么**：唯一纯 `taum`、同 149 节点 DAG、最大 margin；已测叶级 A2 100% 通过
  （未闭合，域截断），密度法 L_A2/L_exact ≈ 0.35 < 6.2–11.0，A2 预计净胜。
- **闸线**（先补 wide branch 的零 Lean 搜索，再按实测叶数决定）：
  - `L_exact ≤ 100,000`（≤1,034 CPU·h @37.23 s；≤14.4 wall-days @3-way）→ 发射；
    `> 500,000`（>5,170 CPU·h；>72 wall-days）→ 停，先做减叶/换证书数学。
  - `L_A2/L_exact ≤ 6.2` → A2 路线（密度估计 0.35，预计满足）；否则 landed exact。
  - authored ≤250 行（`rootBox` + 阈值 + 桥）；生成叶不计；≤2–4 周（3-way）。
  - 验收：`#print axioms nliT11_7550003505_1_1_1` = 标准三，零 `sorryAx`；根面 sha 不变。
- **所需测量**：`jet6_v2` 补 `AtanN |t|>1` wide branch 后复跑 exact/A2（目标：把
  1.72% 覆盖推到 100%，拿到最终叶数）；1 条 Lean 叶 kernel 实测确认 37.23 s 代理。

### 下一步 2（次高 ROI）：`4_4_4` 的 c-slot 多项式 pilot（15 条含 4 类）

- **做什么**：不碰 `taum`；证明 `4_4_4` 的 7 槽体由 c-slot(i=4)/`y6<y4`/`y5<y6`/`eulerA<0`
  覆盖（采样 100%），用多项式区间/`nlinarith`/Cases，而不是 149 节点 DAG。
- **为什么**：非 P 覆盖 100%，c-slot 每条 95.47%；若成立，15/35 可绕开农场。
- **闸线**：
  - authored ≤300 行；≤10 CPU·h；≤2 周。
  - 先用 Python 区间 B&B（零 Lean）估叶数；若 >2,000 叶或需 >20 CPU·h → 停。
  - 验收：`#print axioms nliT11_7550003505_4_4_4` 标准三；陈述冻结；零新公理。
- **所需测量**：`delta234/126/135(4,4,4)` 在 hex 上的精确区间（本审计给采样
  [−220,251]）；`eulerA<0` 残区的界；c-slot 并集的 Lean 证明骨架。

### 下一步 3（第三 ROI）：`3_3_3` 多析取 near-uniform pilot（B 类）

- **做什么**：`3_3_3`（margin −0.0167，B 类最接近 uniform）先用 T11Pilot `PosTree6`
  dispatch：P 叶走 `taum+mud`，坏区走 c/s/E；测多析取接线成本。
- **为什么**：B 类是 15/35 的主体；`3_3_3` 的坏区最小，最可能先通。
- **闸线**：
  - authored ≤500 行（含 mud AST 扩展的共用部分）；≤50 CPU·h；≤3 周。
  - 若坏区 taum 叶 >1,000 或 c/s/E 分支证明 >300 行 → 停，回退到 D 类先做。
  - 验收：`#print axioms nliT11_7550003505_3_3_3` 标准三。
- **所需测量**：mud/flat AST 扩展（census UNRESOLVED-1）；坏区体积/形状；
  `PosTree6` 的任意 P dispatch 接线。

> **不建议**：A2 大 margin pilot 单独立项——A2 的可行性已由下一步 1 的 `1_1_1` 顺带测量；
> 参数化模板定理 ROI 低于上述三条（它减 authored 行，不减叶数/CPU）。

---

## §8 UNRESOLVED

1. **`4_4_4` 的 Lean 叶数/成本**：c-slot 多项式路线未实测；旧 `bb_arb` 30,941 节点/180 s
   只是难度下界，不是叶数。
2. **755 DAG 每叶 50–70 s** 是 census 估计，不是实测；`1_1_1` 的 37.23 s 是 149 节点同 DAG
   代理。
3. **33 条其余条目的 Lean 叶数**未测；`data/decomp.tsv` 的 `implied_leaves_*` 是投影反推。
4. **多析取 dispatch / mud AST 扩展**未实测（census UNRESOLVED-1）。
5. **A2 的真实 (中心值) 叶数**未测；本审计的 `L_A2proxy` 是保守上界。
6. **`0_0_0` 的 19/16 归类**随采样分辨率变化（ERRATA-3），不作证书级判据。
7. 未跑 Lean / `#print axioms` / `auto_gate.sh` / 地图仪器；所有 margin 是采样，不是区间证书。
8. **HOL subcase 与 Lean 叶的可比性**：HOL subcase 是 bisect/frac 叶盒定理，Lean 叶是
   `decide` 叶；两者都是「叶」，但每叶证书数学不同；本文只比 CPU/叶，不比证明对象。

---

## §9 复现

```bash
cd /tmp/t11-755-decomp-audit-w1
python3 -I scripts/analyze_755.py          # 35 条 margin/coverage -> logs/analysis_755.out
python3 -I scripts/build_decomp.py         # data/decomp.tsv + 汇总
python3 -I scripts/search_755_1_1_1_v2.py # 1_1_1 exact 叶（二分搜索，零 Lean）
python3 -I scripts/search_755_1_1_1_a2.py # 1_1_1 A2 叶（零 Lean）
```

- `scripts/taum_mirror.py` / `t11_aux.py`：census 快照的逐式镜像（只读）。
- `scripts/expr.py` / `jet6_v2.py` / `f200.py` / `data/const_literals.json`：pilot 的
  jet6_v2 搜索引擎（只读快照；复制式，0 symlink）。
- `logs/hol_times_dedup.tsv`：HOL `Time` 去重表（census 快照）。
- `data/decomp.tsv`：35 行全量（字段字典见 §10）。
- `Evidence.md`：命令/输出/出处逐条。

## §10 `data/decomp.tsv` 字段

| 列 | 含义 |
|---|---|
| `triple` | `a_b_c` |
| `decl` / `def_line` / `thm_line` | 声明名 / `LocalAuto1.lean` 行 / `Nli.lean` 行 |
| `group` | `no4` / `has4` |
| `uniform_first` | 采样 min P > 0.712？ |
| `frac_P` / `min_P` / `margin` | 3k/seed8 覆盖率 / 60k+下降 min P / min P−0.712 |
| `c4_coverage` | 若含 4：该 4 槽 c-guard 的 60k 覆盖率 |
| `nonP_union` / `body` | 非 P 并集 / 全 7 槽并集的 60k 覆盖率 |
| `pure_taum` | D 槽全 0（仅 `1_1_1`） |
| `hol_cpu_s` / `hol_subcases` / `hol_s_per_subcase` | HOL 去重 CPU·s / subcase 数 / 每叶 |
| `implied_leaves_rho54_c37_23` / `_c60` | 54× 投影反推叶数（c=37.23/60 s） |
| `lean_cpu_h_rho54` | 54× 投影 CPU·h |
| `cert` | 全部 `none` |
