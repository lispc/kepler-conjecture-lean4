# DELIVERY — `tsk-opt-b-realize-w1`（Design P 实叶 pilot，Lean 4.36）

- 车道：`tsk-opt-b-realize-w1`；`/tmp/tsk-opt-b-realize-w1`；
  快照 `~/c17_backup/lane_snapshots/tsk-opt-b-realize-w1/`。
- 主仓：`~/repos/kepler-conjecture-lean4` **tracked 只读**
  （结束 `git status --short` 空；HEAD `ed4e8fa2`）。
- 工具链：**Lean 4.36.0**（commit `611c117…`）+ Mathlib `fc4f59e577fe`；岛协议、≤1 lean。
- 只做 pilot：**不量产 6,612 叶、不落库、不改陈述/定义**。

## 0. 判词

| 轴 | 目标/带 | 实测 | 判定 |
|---|---|---|---|
| **Phase 1 成本（checker floor，B 的 2.62 s 口径）** | ≤2.62 PASS / >3.4 STOP | **2.39 s**（L0 F16 S=64 `pt_check`，复测 2.40；L410 2.50） | **PASS** |
| 模块 wall（floor + 3.51 s 固定 import） | 投影 6.34（B `2.62+0.31+3.4`） | **5.90 s**（L0）/ 6.01（L410）；+`pt_pos` 6.20/6.24 | 优于投影（0.93×） |
| **真实 landed AST（N=128/2048）** | 同 2.62 口径 | floor **15.74 s** / 模块 **19.25 s** | **FAIL（6×）** |
| **K vs 550** | ≤550 | **274.4**（kBox0）/ **201.1**（kBox410）；52 叶 150.6–301.8 | **PASS**（但 B 的 40–70 是 ERRATA） |
| **guard-straddle** | 15 % 假设 | **21.17 %**（1,400/6,612）；L6385 根守卫 straddle | 梯子 = 回落（分裂无效） |
| 回落分支（landed `checkPosTMHullP`） | 可用 | L6385 @4.36 real-N：**30.20 s**，`check` `[propext]`、`pos` 标准三 | **PASS** |
| `#print axioms` | 标准三 / 零 sorryAx | `checkPosPt_sound`、`pt_check`、`pt_pos`、`FG.mem_*` 全是标准三；0 `sorryAx`/精误 | **PASS（但见 §5 条件性）** |
| 主仓 | 零改动 | `git status` 空 | **PASS** |

**总判：`GO-CONDITIONAL`。** 成本轴按 Design P 自己的口径（floor 2.62 / +import 3.4）**达标**：
4.36 实测 floor **2.39 s**、模块 5.90 s（= 2.39 + 3.51）。**两个硬前置**没解决：
① 真实 landed 叶用 N=128/2048，Design P 在那里 floor 15.74 s（F16/N=16 政策是必须的；
   它不改陈述——`f16_evalReal_eq` 由 `rfl` 证——但 6,612 叶要在 N=16 全部重检，本 lane 只验了
   169 shard 抽样 + 2 叶）；
② S1/S2 仍是命名 Prop（m2b 的 `mem_recip`/`mem_sqrtC`/`mem_ofInterval` 未证）⇒ 叶正性是
   **条件定理**，不是 landed 那种无条件定理。

> **与 m2/m2b 的判词差异（重要）**：m2b 判 STOP 是把 **模块 wall 6.30 s** 拿去比
> floor 带（3.4/5.0）。B 的记账是 `floor 2.62 + 0.31 + import 3.4 = 6.34`；m2b 的 6.30
> 按同样拆分 ≈ `floor 2.8–2.9 + 固定费 3.4–3.5`（反推：其 dual-only 4.85 − 固定费；本 lane
> 4.36 empty 实测 3.51）。本 lane 在 4.36 把两段分开测了：**floor 2.39、
> 固定费 3.51**。若验收口径确实是"模块 wall ≤3.4"，则 Design P 在任何实现下都不可能达标
> （import 一项就 3.4）——这需要用户/编排者裁定口径；本 lane 按 B 的 floor 口径判 PASS。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `PLAN.md` | Phase 0（先于 Lean；选叶/步骤/预算/判据） |
| `GATE.md` | 每叶 `#print axioms`、wall/user/sys/RSS、floor 分解、K/err/straddle、主仓状态 |
| `DELIVERY.md` | 本文件 |
| `PARITY_CARD.md` | 六维（D1–D6）实测回填 |
| `lean/Kepler/Interval/PointTMFG.lean` | m2b 的 FG checker（780 行）+ **arctan 导数修复**（`ofDOne` 占位 → 证书化倒数），36,167 B |
| `lean/Kepler/Interval/Cases/TskXLLIPLSAtan1Base.lean` | 主仓逐字节副本（sha256 `34959a70…`） |
| `lean/Kepler/Interval/Cases/PtExprF16.lean` | `transform_n(base,16)`（解析对表 PASS） |
| `lean/Kepler/Interval/Cases/TskXLLIPLSAtan1PLeaf6385.lean` | 主仓逐字节副本（回落分支 4.36 验证） |
| `probe/PtProbe_*.lean` | L0 S=164/64、L0 dual/bound-only、L410 S=64、L6385 straddle、L0 orig-N、empty、axioms、evalReal（生成物） |
| `gen/` | `p4_emit.py`（FG 镜像+证书发射，已按本 lane 修 arctan 导数和 `--ast/--S/--diag/--straddle`）、`p2_curv.py`（二阶区间 AD/K）、`scan_lb.py`、`find_straddle.py`、`verify_inputs.py`、B 的引擎副本 |
| `logs/` | 全部 `/usr/bin/time -l` 原文 + `scan_lb_s64.csv`（169 叶） |
| `SHA256SUMS` | 快照全文件（0 symlink） |

## 2. 关键实测

### 2.1 floor vs 固定费（4.36，同一机器，`nice -n 19`）

| 量 | wall s | user s | sys s | RSS GiB |
|---|---|---|---|---|
| empty（同 import，无求值） | 3.51 | 1.58 | 1.91 | 5.39 |
| **L0 F16 S=64 全检查** | **5.90 / 5.91** | 3.88 / 3.81 | 1.99 / 2.02 | 5.93 |
| → **floor = 全检查 − empty** | **2.39** | 2.30 | — | — |
| L0 dual-only（梯度未 force） | 4.70 | 2.72 | 1.97 | 5.70 |
| L0 bound-only | 3.58 | 1.73 | 1.83 | 5.41 |
| L410 F16 S=64 全检查 | 6.01 / 5.92 | 3.83 / 3.91 | 2.16 / 2.00 | 5.93 |
| L0 F16 S=164 全检查 | 6.10 | 3.94 | 2.14 | 5.93 |
| L6385 F16（straddle → `false`） | 3.63 | 1.72 | 1.89 | 5.43 |
| **L0 orig-N（landed AST）** | **19.25 / 19.18** | 16.81 / 16.93 | 2.41 / 2.23 | 7.30 |
| **L6385 landed 回落** | **30.20** | 27.19 | 2.92 | 9.86 |

- 分解：value+guard 1.19 s + 梯度 force ~1.13 s + 叶界 0.07 s = **2.39 s**。
  （m2b 把 "dual-only → full" 的 1.2 s 记到了"叶界"上；实际是 **6 个梯度的 thunk 在
  `ptLoBound` 里才被 force**。叶界算术本身只有 0.07 s。）
- **S 杠杆（164→64）**：floor 2.59→2.39（−8 %），模块 6.10→5.90。位宽 ~174→~74 bit
  只值 0.2 s ⇒ 核内单价是 reducer 开销，不是 GMP 位宽（与 m2b "对齐距离 0 不值钱"一致）。
- **N 杠杆**：F16 floor 2.39 vs orig-N floor 15.74（×6.6）。真实 landed 叶的 trans 级数
  （54×N=128 + 4×N=2048 + 85 atan1K）是 Design P 在真实叶上的**第一成本项**。
- 家族抽样（169 shard × 1 clean 叶，S=64 FG 镜像）：`fy−lin` min **+1.837e-2**，
  median 2.63e-2；ops 187,242–189,318（±1.1 %）⇒ 家族成本方差极小。

- **原语计数 vs 单价（解释 floor 为什么仍达标）**：FG 镜像的 Int 原语是 **189,354/叶**
  （B 的模型是 84,669，**2.24×**）；但 4.36 核内实测 floor 2.39 s ⇒ 单价 ≈ **12.6 µs/原语**，
  不是 B 的 31 µs（B 的常数是在现 TM 的 Dyadic+W0 上标定的，对 FG 的小整数 ops 偏高 2.5×）。
  两条偏差方向相反、净结果 floor 2.39 与 B 的 2.62 模型同量级。⇒ **B 的"84.7k 原语"不是
  Design P 的实现原语数；"2.62 s" 仍是正确的墙钟量级，但推导链是错的**（ERRATA）。

### 2.2 选叶核对（`gen/verify_inputs.py` → PASS）

- 5 个 probe 的 `ptBox` 与主仓 `TskXLLIPLSAtan1PLeaf{0,410,6385}.lean` 的
  `kBox{0,410,6385}` **逐字符相等**（去空白）。
- `TskXLLIPLSAtan1Base.lean` 与主仓 **sha256 相等**（`34959a70…`）。
- `PtExprF16` 的 AST **逐节点等于** `transform_n(TskXLLIPLSAtan1Expr, 16)`。
- `f16_evalReal_eq : ∀ ρ, F16.evalReal ρ = TskXLLIPLSAtan1Expr.evalReal ρ` **由 `rfl` 证**
  （标准三）⇒ N=16 是**证书/证明项层面的选择，不改叶陈述**。

### 2.3 鞍点：L6385 的根守卫

`gen/find_straddle.py`：根守卫（path `""`）区间
`[−1.296305e+01, +2.637533e+00]` 跨 0；Lean `pt_check = false`（3.63 s）。
L0/L410 `NO STRADDLE`。全族 21.17 %（m2b 普查，1,400/6,612；30 shard 整族 straddle）。
分裂梯子无效（m2：1 级 12/12、2 级 24/24 仍 straddle）⇒ 回落 `checkPosTMHullP`；
4.36 真实叶回落实测 30.20 s（`check` `[propext]`、`pos` 标准三）。

## 3. ERRATA（对输入车道/设计）

1. **m2b 的 STOP 口径**：`6.30 s` 是模块 wall = floor（~2.9）+ import（~3.4）。按 B 的
   D5 记账（`2.62+0.31+3.4`）这是 PASS/BAND，不是 STOP。4.36 分测：floor 2.39、固定 3.51。
2. **m2b 的 arctan 导数是占位**：`PointTMFG.lean:552` 的 `ofDOne = 0` 让 `.trans` 的
   `arctanK/atan1K/lnK` 导数因子恒 0（镜像却用 `1/(1+x²)`）⇒ m2b 核内 `lin` 偏小、S1 为假。
   本 lane 改成消费 `(q,rc)` 证书的 `(1+v²)⁻¹`（`recipCert`），镜像同步补发 71 个 trans
   倒数证书；核内 `decide` 现在按真实梯度链通过。
3. **B 的 K=40–70**：那是"顶层项相消比/有限差分"口径。可核的 sound 二阶区间 AD 给
   **150.6–301.8**（本 lane 两叶 274.4 / 201.1）。判据 550 仍成立，余量 1.8–3.7×。
4. **B 的 15 % straddle**：全族 **21.17 %**（1,400/6,612）；40 叶样本 15 % 偏乐观（p=0.2117
   下出现 ≤6 的概率 ~2 %）。
5. **B 的 lb_new 1.59–2.84e-2**：用的是理想 `½Σ|H_true|u²`（1.9–2.9e-3）。sound 曲率项
   是 1.2–1.4e-2 ⇒ 实际 lb **6.4–7.9e-3**（仍 >0）。
6. **卡片 1.84× 没算 straddle 回落**：B 自己的数字（6.33 direct、15 % 回落 15.49）已给
   2.24×；本 lane 用实测 p=21.17 % + 模块 5.90 给 **2.31×**（见 §4）。
7. **B 的 84.7k 原语/叶**：FG 实现是 **189,354**（2.24×）；B 的 31 µs/原语对 FG 实测是
   ~12.6 µs。净 floor 同量级（2.39 vs 2.62），但"84.7k×31 µs"的推导不可复算。

## 4. Phase 2 投影（6,612 叶，4.36；含 3.4 s/模块固定费——本 lane 实测 3.51）

HOL 基线（`tsk-certunit-parity-w1/PARITY_CARD.md` D5）：**22,728.51 s = 6.313 CPU·h**；
7,763 单元；2.928 s/单元。

| 方案 | 每叶 | 全族 | ×HOL | 判定 |
|---|---|---|---|---|
| **N=16 政策：直算 5.90 + 回落 15.49（p=21.17 %）** | **7.93 s** | **14.57 CPU·h** | **2.31×** | **WITHIN-BAND**（1.2–3×） |
| 同上，direct 用 +`pt_pos` 的 6.20 | 8.17 s | 15.00 h | 2.38× | WITHIN-BAND |
| N=16 直算-only（假想 p→0） | 5.90 s | 10.84 h | **1.72×** | 命中 1.84× 目标 |
| N=16，回落按 4.36 估 14.5（4.32→4.36 ≈0.94×） | 7.72 s | 14.18 h | 2.25× | WITHIN-BAND |
| **landed-N 政策：直算 19.25 + 回落 30.20** | **21.57 s** | **39.61 CPU·h** | **6.28×** | **OVER-BAND** |
| 现状基线（landed 全量 30.20） | 30.20 s | 55.47 h | 8.79× | 对照 |

- **D5 结论**：Design P 自己的口径达标（floor 2.39 ≤2.62；模块 5.90 ≤6.34 投影），
  **全族 2.31× = WITHIN-BAND**，但**低于 1.84× 目标**：差在 21.17 % 的回落（3.28 s/叶）。
  即使 checker 免费，p=21.17 % + 回落 15.49 也只剩 `0.7883×3.4+3.28 = 5.96 s/叶 ⇒ 1.73×`。
  **1.84× 只有在 p→0（或把 straddle 叶做成直算）时才可达**（direct-only 1.72×）。
- 若真实叶必须用 landed-N：**6.28× OVER-BAND**，Design P 不解决该形态（N 级数主导）。
- D1：6,612 叶 + 199 曲率单元 = **6,811** vs HOL 7,763 ⇒ **0.877× PARITY**。

## 5. 信任面（必须随判词一起读）

1. `checkPosPt_sound` 是**标准三**，但带 4 个 Prop 参数：S1（`hDual`）、S2（`hM`）、
   `hHW`、`hLin`。后两者是纯取整事实（m2b 草稿在 `logs/fg18`），**S1/S2 未证**。
2. m2b 的 `FG.mem_recip`/`FG.mem_sqrtC`/`FG.mem_ofInterval` **不存在**（UNRESOLVED §2）；
   本 lane **没有**补（pilot 范围）。`FG.mem_add/neg/sub/mul` 是标准三。
3. 叶 `pt_pos` 是**条件定理**：`#print axioms` = 标准三、零 `sorryAx`，但它不是
   "叶上成立"的无条件声明。生产化必须先闭 S1（~680–960 行）+ S2（`CurvTab.Valid`
   的 kernel 形态或命名 Prop 的验收政策，见 m2b `WORKORDER.md`/`SUBCELL`）。
4. 本 lane 的 `decide` 结果（`pt_check = true/false`）是**无条件的核内事实**，但它只覆盖
   "检查器返回真/假"，不覆盖 S1/S2。

## 6. 复现

```bash
L=/tmp/tsk-opt-b-realize-w1          # 快照: ~/c17_backup/lane_snapshots/tsk-opt-b-realize-w1
# 1) 岛池（复制式，0 symlink）：主仓 .lake/build/lib/lean/Kepler/Interval → $L/build/lib/lean/Kepler/
# 2) 工具链/路径
source $L/leanpath.sh                # LEAN = 4.36.0；LEAN_PATH = 岛池 + mathlib + toolchain
# 3) 岛编译（≤1 lean；guard_wait 内建）
$L/compile.sh $L/build/lib/lean/Kepler/Interval/CertTM.olean $L/lean/Kepler/Interval/CertTM.lean 16384
$L/compile.sh $L/build/lib/lean/Kepler/Interval/PointTMFG.olean $L/lean/Kepler/Interval/PointTMFG.lean 8192
$L/compile.sh $L/build/lib/lean/Kepler/Interval/Cases/TskXLLIPLSAtan1Base.olean $L/lean/Kepler/Interval/Cases/TskXLLIPLSAtan1Base.lean 8192
$L/compile.sh $L/build/lib/lean/Kepler/Interval/Cases/PtExprF16.olean $L/lean/Kepler/Interval/Cases/PtExprF16.lean 8192
# 4) 发射 + 编译探针（示例）
cd $L/gen && nice -n 19 python3 -I p4_emit.py kBox0 --tag kBox0_S64 --S 64
cd $L && $L/compile.sh $L/build/lib/lean/Kepler/Interval/Cases/PtProbe_kBox0_S64.olean $L/probe/PtProbe_kBox0_S64.lean 16384
# 5) 核对输入/数据
cd $L/gen && python3 -I verify_inputs.py && nice -n 19 python3 -I p2_curv.py kBox0 && nice -n 19 python3 -I find_straddle.py kBox6385
```

- 全部 wall/RSS 原文在 `logs/*.log`（`/usr/bin/time -l`）。
- 主仓 `git status` 空、HEAD `ed4e8fa2`（车道结束）。

## 7. 不做 / 未决

- 不量产 6,612 叶；不落库；不改主仓；不改陈述/定义；不新增 `axiom/sorry/native_decide`。
- 未做：S1/S2 证明；集合范数半径（m2b §4，估 4.2–4.6 s，超 floor 带）；`>>>` 移位杠杆
  （floor 已达标，未试）；守卫层 FG 化；模块合并（用户裁决 C 不做）；N=16 全族 Lean 重检。
- **UNRESOLVED**：
  1. N=16 政策在 6,612 叶的**核内**全通过（本 lane 只验 169 shard 抽样 lb 与 2 叶核内）；
  2. S1/S2 闭包后的真实成本（估计 +0.3–0.5 s/叶，未测）；
  3. 4.36 下 landed checker 的 F16 回落墙（引 4.32 的 15.49 s；only real-N 30.20 实测）；
  4. D2/D3/D4 的证书字节下界与"核内自证"的 Pareto（m2b/M1 的 `nsqrt` 路线）。
- 不外推全族；本 lane 的样本结论只覆盖 2 叶核内 + 169 shard 镜像 + 52 叶 K。
