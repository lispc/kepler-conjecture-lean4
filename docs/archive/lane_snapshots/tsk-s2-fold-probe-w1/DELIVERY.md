# DELIVERY — `tsk-s2-fold-probe-w1`（Tsk S2 路线 F 的 1-cell fold 探针）

- 车道：`tsk-s2-fold-probe-w1`；工作区 `/tmp/tsk-s2-fold-probe-w1/`；
  快照 `~/c17_backup/lane_snapshots/tsk-s2-fold-probe-w1/`。
- 日期：2026-11-30。工具链：Lean **4.36.0**（`leanprover--lean4---v4.36.0`）+
  Mathlib `fc4f59e577fe`；1-cell 岛；本车道同一时刻 ≤1 lean；`guard_wait`
  （`GUARD_LEAN_MAX=2`，其它车道同时在跑时全局 ≤3）；不设 agent 超时。
- 主仓 HEAD `a5369168fcc7649d2195e1009613a54d16bbb2b0`；**tracked 零改动**
  （收线 `git status --porcelain` = 0 行）。**零落库**。
- 对象：`s2-unitprice-probe-w1` 的中位复杂度 tree-cell
  （`TskXLLIPLST98` d3 / 4 叶 / `refine-FLIP` / x-key `48401282327,-34`，
  FG S = 64），同一 cell、同一数据字面量。

## 0. 判词（一段版）

**NO-GO（限定对象：「当前 fold 实现 + Lean 4.36.0 + 默认选项 + `-M 16384`」）**。
AccKit 形态的 list-fold（节点表顺序走、prepend 累加器、`Nat.sub` 绝对寻址，
语义逐位等于 `D2Kit` 的 one-shot 递归）在同一 cell 上**不能**在默认限额内完成
核内 `decide`：

- **默认运行**（`maxHeartbeats = 200000`、`maxRecDepth = 1000`、零 `set_option`）：
  `(kernel) deterministic timeout`，**RC=1**，wall **130.93 s**，峰值 RSS
  **17,297,539,072 B = 16.11 GiB**（`-M 16384` 解释器阈值**未触发**——失败形态是
  **核内确定性超时（heartbeat 预算）**，不是内存异常）。
- **诊断运行**（仅命令行 `-DmaxHeartbeats=400000`，2× 默认；**非探针判据**）：
  放宽 heartbeat 后仍不能完成——**166.36 s / 19.03 GiB 时命中
  `lean::memory_exception`（-M 16384）**。⇒ 抬高 heartbeat 只会把失败形态换成内存；
  **16 GiB 内存上限本身也不够**。
- **fold 不是内存解**：one-shot 在 113.17 s / 17.22 GiB 被内存阈值中止；fold 默认在
  130.93 s / 16.11 GiB 被 heartbeat 中止，放 heartbeat 后在 19.03 GiB 被内存中止。
  中止点对中止点：fold/one-shot wall **1.157×/1.470×**、峰值 RSS **0.936×/1.106×**、
  指令数 **1.278×/1.565×**（全部是 abort-to-abort，**不是完成比值**）。
  ⇒ 单元价（完成态）**UNRESOLVED（未完成）**；DESIGN 的 950 tree-cell
  2.23–2.76× central 投影在本形态上**未获支持**，工作假设取悲观角。
- **不判**：R2 数学、`checkD2` 语义、d2 算术正确性。fold 与 one-shot 的数据层
  逐位一致已独立验证（§2：最终 jet 全部 112 个端点与 study 引擎
  `p2_curv.d2eval` 逐位相同）；失败是**资源/限额**，不是算术错误。

## 1. fold 形态（`probe/D2FoldKit.lean`）

`D2Kit.checkD2` 是递归 `d2eval`/`guardEval`；本 kit 把它改成**平坦节点表上的
单次 fold**，与 AccKit（`NLI6/AccKit.lean`）同款：

- `FNode`：opcode + 绝对子索引（完成序）+ 字面数据（`d` dyadic / `k`
  var/kind / `n` Taylor 阶 / `out` 粒度）；
- `FState`：`acc : List FVal`（prepend 累加器，最新在头）、`cnt`（完成计数器，
  替代 `List.length`）、两条证书队列 `sq`/`gc`；
- `FState.get i = foldNth acc (cnt - 1 - i)`（**`Nat.sub` 绝对寻址**；
  发射的每个 `i < cnt`，截断分支不可达）；
- `fstep`：每个 opcode 一条规则，直接调用 `D2Kit` 的
  `d2const/d2addB/d2mul/d2inv/d2sqrt/d2trans` 与 `guardEval` 的 guard 臂
  （`gSqrtNode` 即其 `sqrt` 臂）；`ite` 节点重验 guard 区间符号
  （`C.hi.isNeg`/`C.lo.isNN`）后复用已完成的 branch jet；
- `foldF` + `checkD2Fold`：fold 后对 21 个上三角 `|H_ij|.hi ≤ U·M_ij` 比较
  （与 `checkD2` 同一比较）。

节点表 = `D2Kit` 在该 cell 上的**求值轨迹**（完成序）：11,057 节点 =
4,750 主走 + 6,216 guard 走 + 91 个合成 `d2inv` 节点（`div` 展开为
`inv`+`mul` 两节点）；54 个 `ite`（20 neg / 34 nonneg）；`sq` 25/25 与 `gc` 18/18
全部恰好消费；**branch 内 guard pop = 0**（D2Kit `.ite` 丢弃 branch gc 尾巴的
quirk 在本实例不改变队列顺序）。读距离和 101,781、最大 10,906（`foldNth` 代价
相对 253k T-ops 可忽略）。

## 2. 语义等价链（逐位，全部实测）

1. **trace 生成器**（`gen/fold_emit.py`）是 `D2Kit.lean` 的逐行镜像
   （含 `.ite` 的 gc 传播 quirk、`d2sqrt` 不 clamp lo、`sqrtRel` 双端点）。
   镜像 walk 成功：final v/g/h 表与 study 引擎 `p2_curv.d2eval` **逐位相同**
   （emit-time assert）；M 表与 `cell_emit.json` 相同；证书全消费。
2. **Lean fold 的最终 jet**（`diag/export.lean`，`#eval` 编译求值）导出
   v(4) + g(24) + h(84) = **112 个端点整数**，与 python D2Kit 镜像（亦即
   study 引擎）**逐位相同**（`logs/export2.log`；`gen/verify_emit.py` 四检全过）。
3. **小尺度语义对照**（`diag/TinyFold.lean`）：3 节点 `x0*x0` 点盒上，
   `checkD2` 与 `checkD2Fold` 同真同假（M(0,0)=32 ✓ / =0 ✗），四条定理
   `#print axioms = [propext, Quot.sound]`，RC=0。
   ⇒ fold kit 的语义即 one-shot `D2Kit` 的语义（数据层），common-mode 误差被排除。
4. **控制流谓词的覆盖**（如实记录）：`ite` 的 guard 符号（20 neg / 34 nonneg）、
   `d2sqrt`/guard-`sqrt` 的 `hi.isNeg` 都在 fold 里重验；本 AST 的 **18 个 `.abs`
   全部位于 `ite` guard 子树**（guard 走的总函数 `gabs`，无符号谓词），主走
   `.abs` 臂在本 cell **一次也不触发**——因此 `abs` 的 `lo.isNN`/`hi.isNeg`
   分支判定不构成本实例的语义缺口。计算值逐位相同已由 112 端点 parity 证明；
   「任意轨迹 checker 强度」的完备性不在本探针范围。

## 3. 实测 A：默认限额（探针判据，决定性）

文件 `probe/CellFold_T98_d3_x48401282327.lean`（零 `set_option`；数据在
`probe/CellFoldData_T98.lean`，无定理）。命令（`gen/compile.sh`）：

```
nice -n 19 lean -M 16384 -j 1 -o pool/lib/Kepler/Interval/Cases/CellFold_T98_d3_x48401282327.olean probe/CellFold_T98_d3_x48401282327.lean
```

原文（`logs/check_compile.log`）：

```
probe/CellFold_T98_d3_x48401282327.lean:32:2: error: (kernel) deterministic timeout
'Kepler.Interval.Cases.cell_d2_fold_check' depends on axioms: [propext, sorryAx, Quot.sound]
'Kepler.Interval.Cases.cell_subset_check' depends on axioms: [propext]
      130.93 real       108.98 user        20.79 sys
         17297539072  maximum resident set size
              6431328  page reclaims
        663889412287  instructions retired
[compile] RC=1
```

- rc=1；失败形态 **kernel deterministic timeout**（默认 `maxHeartbeats=200000`）；
- 峰值 RSS **16.11 GiB**（>16 GiB 目标线）；`-M 16384` **未**触发
  （解释器内存阈值按 Lean 分配器计，进程 RSS 略高）；
- `decide +kernel` 未完成 ⇒ `cell_d2_fold_check` 无证明项、带 `sorryAx`
  （失败副产物，不是交付定理；**不落库**）；
- 同文件后面的 `cell_subset_check`（`subsetB`，`decide`）通过，`[propext]`。
- 数据/kit/编译底价（供比价）：`D2FoldKit` 3.94 s / 5.81 GB；`CellFoldData_T98`
  13.34 s / 5.95 GB（源 468,378 B；olean 27,252,664 B）；`#eval` 同一 fold
  9.92 s / 5.81 GB 输出 `true`。
- **证明项大小**：默认运行无证明项（decide 未完成、未产出 olean）；若完成，
  `decide +kernel` 项为 `of_decide_eq_true … (Eq.refl true)`，大小与 trace
  规模无关（11,057 节点在 `cellNodes` 定义里，不在证明项里）。

## 4. 实测 B：诊断（2× heartbeat，**非判据**）

仅用于钉死「首个卡点」的距离：同一数据、同一 `-M 16384`，命令行
`-DmaxHeartbeats=400000`（源文件无 `set_option`；`diag/CheckHiBeat.lean`）：

```
libc++abi: terminating due to uncaught exception of type lean::memory_exception: excessive memory consumption detected at 'interpreter'
      166.36 real       129.72 user        24.50 sys
         20439121920  maximum resident set size
        813259842362  instructions retired
RC=134
```

⇒ heartbeat 放宽 2× 后，fold 在 166.36 s / **19.03 GiB** 时内存异常。**这不是成功**：
即使把时间预算抬到 2×，16 GiB 内存上限仍然失败；且 19.03 GiB 已高于 one-shot 的
17.22 GiB 中止点。故「fold 只是撞了默认 heartbeat、内存没问题」不成立。

## 5. fold vs one-shot（全部 abort-to-abort，**不是完成比值**）

| 量 | one-shot（`s2-unitprice-probe-w1`） | fold 默认 | fold 2×hb（诊断） |
|---|---:|---:|---:|
| 失败形态 | `-M 16384` 内存异常 | kernel deterministic timeout | `-M 16384` 内存异常 |
| wall | 113.17 s | 130.93 s | 166.36 s |
| 峰值 RSS | 18,487,623,680 B = **17.22 GiB** | 17,297,539,072 B = **16.11 GiB** | 20,439,121,920 B = **19.03 GiB** |
| instructions | 519,515,107,005 | 663,889,412,287 | 813,259,842,362 |
| 完成? | 否 | 否 | 否 |

- fold/one-shot（默认）：wall **1.157×**、RSS **0.936×**、instr **1.278×**；
- fold/one-shot（2×hb）：wall **1.470×**、RSS **1.106×**、instr **1.565×**。
- 结论：fold **不是**内存/时间解；默认 heartbeat 只是先到的那道墙，后一道墙
  （16 GiB 内存）在 2× 预算下同样成立。

## 6. 对全族 / R2 的影响（严格限定）

- **单 cell 完成价 = UNRESOLVED**（decide 未完成，不能给完成态单价）。
- 仅可给**消耗墙钟下界**：默认运行到 heartbeat 中止已耗 130.93 s/cell ⇒
  950 tree-cell ≥ 950×130.93 s = **34.55 h**（+ 继承叶盒层 230×16.5 s = 1.05 h
  ⇒ ≥35.6 h；对 HOL D5 6.313 CPU·h ⇒ ≥5.64×，仅 cell 层单独也 ≥5.47×）。
  **这是中止前的消耗下界，不是完成价，不得当 projection 用**（§7.2）。
- DESIGN 的 2.23–2.76× central 投影在当前 fold 形态上**未获支持**；one-shot 与
  fold 两种形态都不过「单 cell 默认限额」这一关。R2 排产**不得**建立在这两个形态上；
  若继续 R2，需要表示层（值共享/更粗粒度证书/分段跨进程）或用户明批的限额政策变更。
- **不判 R2 数学**（通用 Taylor 引理在前一车道已真证标准三）；也**不判**
  「更细分段/其它值共享实现」——本探针只测了一个实现。

## 7. 附带发现（ERRATA 级，对象是上一车道的发射件，不是本 lane 的定理）

`s2-unitprice-probe-w1/probe/CellProbe_T98_d3_x48401282327.lean` 的
`cellU : Dyadic := ⟨18446744073709551616, 0⟩` 按本仓 `Dyadic` 语义是 **2^64**，
不是注释所称的 2^-64（`toRat = m·2^e`；`U.mul ⟨M,0⟩ = M·2^64`）。因此该发射件的
终值比较是 `|h_ij|.hi ≤ M_ij·2^64`，对 `M ≥ 1` 恒真——**one-shot 的 terminal
comparison 是弱化/空洞的**（d2 walk 本身不受影响，故其 113 s/17.2 GiB 的资源测量
仍有效）。本 fold 探针**故意保留同一字面量**以满足「与 one-shot 逐位同语义」；
另用 python 精确验证了**本意比较** `|h_ij|.hi ≤ M_ij·2^-64` 在该 cell 上成立
（最紧 pair (0,5)，比值 = 1 − 6.203×10⁻²⁴，即 `fgceil` 紧到 76 bit 量级；
`gen/verify_emit.py` 第 3 检）。建议由编排者按文档纪律给
`s2-unitprice-probe-w1/PROBE.md` 加 ERRATA（不改历史层原文）。

## 8. 交付物

| 文件 | 说明 |
|---|---|
| `DELIVERY.md` | 本文件 |
| `GATE.md` | rc/axioms/时间/RSS 原文、限额与判词对象 |
| `probe/D2FoldKit.lean` | fold kit（`FNode`/`FState`/`fstep`/`foldF`/`checkD2Fold`；RC=0） |
| `probe/CellFoldData_T98.lean` | cell 数据字面量 + 11,057 节点轨迹（分 14 块发射以避开默认 heartbeat 的**展开**超时；无定理） |
| `probe/CellFold_T98_d3_x48401282327.lean` | 探针件：`decide +kernel` + `#print axioms` + subset decide（零 `set_option`） |
| `probe/D2Kit.lean` | 输入参考（上一车道的 one-shot kit，只读复制） |
| `diag/TinyFold.lean` | 3 节点语义对照（fold vs one-shot，同真同假；标准信任） |
| `diag/eval.lean` | `#eval` 语义 smoke（打印 `true`） |
| `diag/export.lean` | 最终 jet 112 端点导出（与 study 引擎逐位比对） |
| `diag/CheckHiBeat.lean` | 诊断 2× heartbeat（非判据） |
| `gen/fold_emit.py` | trace 生成器（D2Kit 逐行镜像 + parity assert） |
| `gen/emit_lean.py` | 数据/探针/diag Lean 发射器 |
| `gen/verify_emit.py` | 四检 bundle（镜像=study 引擎 / M 表 / 本意 2^-64 界 / 112 端点） |
| `gen/leanpath.sh`, `gen/compile.sh` | 岛协议（复制式池、无 `exec`、orphan 自检、`guard_wait`） |
| `gen/s1_emit_cell.py`, `gen/s2_emit_lean.py` | 上一车道发射器（输入溯源，只读复制） |
| `data/cell_emit.json` | 上一车道 cell 数据（输入） |
| `data/trace.json` | 11,057 节点轨迹 + 统计 |
| `logs/` | 全部编译/运行日志（含 `/usr/bin/time -l` 原文） |
| `SHA256SUMS` | 快照全文件（0 symlink） |

## 9. 复现

```bash
L=/tmp/tsk-s2-fold-probe-w1
# 池 = 上一车道 18 个 olean 的复制（0 symlink）
# 1) 生成 trace + 发射（~0.6 s）
python3 -I gen/fold_emit.py && python3 -I gen/emit_lean.py
python3 -I gen/verify_emit.py                                   # 需先有 logs/export2.log
# 2) kit / 数据 / eval / 导出（各 ~4–14 s）
bash gen/compile.sh $L/pool/lib/Kepler/Interval/D2FoldKit.olean probe/D2FoldKit.lean 8192
bash gen/compile.sh $L/pool/lib/Kepler/Interval/Cases/CellFoldData_T98.olean probe/CellFoldData_T98.lean 8192
bash gen/compile.sh /tmp/eval.olean diag/eval.lean 8192          # prints true
bash gen/compile.sh /tmp/export.olean diag/export.lean 8192      # JET:... 112 endpoints
# 3) 探针（默认限额；~2 min，失败形态 = kernel deterministic timeout）
bash gen/compile.sh $L/pool/lib/Kepler/Interval/Cases/CellFold_T98_d3_x48401282327.olean probe/CellFold_T98_d3_x48401282327.lean 16384
# 4) 诊断（非判据；2× heartbeat，~3 min，memory_exception）
nice -n 19 lean -DmaxHeartbeats=400000 -M 16384 -j 1 -o /tmp/hibeat.olean diag/CheckHiBeat.lean
```

## 10. 红线核对

- 主仓 tracked 零改动（`a5369168`，`git status --porcelain` 空）；未落库、未 push。
- 交付源文件零 `axiom`/`sorry`/`admit`/`native_decide`、零 `set_option`
  （`grep` 只命中 doc 注释；探针件默认 `maxRecDepth`/`maxHeartbeats`）。
- 失败如实记录；未抬 `-M`、未换 cell；2× heartbeat 仅作诊断并明确标注非判据。
- 池复制式（0 symlink，53 MB，SHA 快照核对）；无 `lake build`、无 `auto_gate.sh`、
  无地图仪器；≤1 lean/本车道，`guard_wait` 前置。
- 判词按 §7.2 钉死对象，不判数学、不判其它 fold 实现。
