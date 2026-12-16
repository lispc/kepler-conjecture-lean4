# DELIVERY — lane w6align-roots-w2（W6Align 块级补根波）

日期：2026-11-04（约 18:47 开工，19:30 收工）。
基线：开工 HEAD `082e54b0`；收工 HEAD `a102579f`（期间他道落库前移；kit
`git apply --check` 对 `082e54b0` 与 `a102579f` 两次均 PASS）。
**结论：GO** —— 生成器发射 `Kepler/LP/W6AlignRoots.lean`（20 条块级根 + 1 条
收拢根），standalone `lean -o` **RC=0 / 0 error**；`w6align_all` 值闭包
（与官方仪器同口径：`ConstantInfo.value? true` + `getUsedConstants` 传递 BFS）
覆盖 `align_*` **19,715 / 19,715**（阈值 19,700，PASS），逐块 20/20 全中；
公理面 **`[propext]`**（严格 ⊆ 期望，零 sorryAx）；主仓 tracked 零改动；
kit 四文件 apply-check PASS。

## 1. kit（4 文件；主仓全程零改动）

`kit.diff`：42,903 行，sha256 `f2b0b4f7b4e9bd72be5490adf06c2aa6b3f76d26e23b569f246f5323ca1e0293`。

| # | 文件 | 改动 | sha256（新文件） |
|---|------|------|------------------|
| 1 | `lean/Kepler/LP/W6AlignRoots.lean` | **新增** 42,855 行 / 3,010,257 B | `82d71e5f7cb21d59992f151ffb11392e9cdf26fbf32b0a26c39dd0ebf4cef532` |
| 2 | `lean/Kepler.lean` | +1 行 `import Kepler.LP.W6AlignRoots`（紧跟 `import Kepler.LP.W6Align`） | — |
| 3 | `lean/scripts/global_reach_map.lean` | manual 根：原 `w6align` 保留，追加 `Kepler.LP.W6AlignRoots.w6align_all`（+注释 3 行 / −1 行） | — |
| 4 | `lean/scripts/orphan_histogram.lean` | 同 3（同块同文） | — |

`git -C <repo> apply --check kit.diff` → **RC=0**（`082e54b0` 与 `a102579f` 两次）。
未改 docs/queue/TSV/viz；未动 W6Align 岛内文件；未碰其它模块。

## 2. 生成器与块表

正本 `gen_roots.py`（sha256 `a29a296718616c158b49d16a8be0e67d5e0ce92034740b823ac47144008e87f0`，
禁手抄）：扫描 `lean/Kepler/LP/W6Align/Align00..19.lean`，严格正则抽取
`theorem align_NNNNN :\n    <CertOf ...> := by decide`，校验编号连续、逐文件
条数（19×1000 + 715）、文件内无其它声明；发射时类型逐字照抄、行号锚现场计算
（首个/末个 `theorem` 关键字行号，1-based）。

| 块根 | 源文件 | 定理数 | 首定理 | 末定理 | 行号锚（L 首末） | 探针覆盖 |
|------|--------|-------:|--------|--------|------------------|---------:|
| `w6align_block_00` | Align00.lean | 1000 | align_00000 | align_00999 | L16..L4012 | 1000/1000 |
| `w6align_block_01` | Align01.lean | 1000 | align_01000 | align_01999 | L16..L4012 | 1000/1000 |
| `w6align_block_02` | Align02.lean | 1000 | align_02000 | align_02999 | L16..L4012 | 1000/1000 |
| `w6align_block_03` | Align03.lean | 1000 | align_03000 | align_03999 | L16..L4012 | 1000/1000 |
| `w6align_block_04` | Align04.lean | 1000 | align_04000 | align_04999 | L16..L4012 | 1000/1000 |
| `w6align_block_05` | Align05.lean | 1000 | align_05000 | align_05999 | L16..L4012 | 1000/1000 |
| `w6align_block_06` | Align06.lean | 1000 | align_06000 | align_06999 | L16..L4012 | 1000/1000 |
| `w6align_block_07` | Align07.lean | 1000 | align_07000 | align_07999 | L16..L4012 | 1000/1000 |
| `w6align_block_08` | Align08.lean | 1000 | align_08000 | align_08999 | L16..L4012 | 1000/1000 |
| `w6align_block_09` | Align09.lean | 1000 | align_09000 | align_09999 | L16..L4012 | 1000/1000 |
| `w6align_block_10` | Align10.lean | 1000 | align_10000 | align_10999 | L16..L4012 | 1000/1000 |
| `w6align_block_11` | Align11.lean | 1000 | align_11000 | align_11999 | L16..L4012 | 1000/1000 |
| `w6align_block_12` | Align12.lean | 1000 | align_12000 | align_12999 | L16..L4012 | 1000/1000 |
| `w6align_block_13` | Align13.lean | 1000 | align_13000 | align_13999 | L16..L4012 | 1000/1000 |
| `w6align_block_14` | Align14.lean | 1000 | align_14000 | align_14999 | L16..L4012 | 1000/1000 |
| `w6align_block_15` | Align15.lean | 1000 | align_15000 | align_15999 | L16..L4012 | 1000/1000 |
| `w6align_block_16` | Align16.lean | 1000 | align_16000 | align_16999 | L16..L4012 | 1000/1000 |
| `w6align_block_17` | Align17.lean | 1000 | align_17000 | align_17999 | L16..L4012 | 1000/1000 |
| `w6align_block_18` | Align18.lean | 1000 | align_18000 | align_18999 | L16..L4012 | 1000/1000 |
| `w6align_block_19` | Align19.lean | 715 | align_19000 | align_19714 | L16..L2872 | 715/715 |
| **合计** | 20 文件 | **19,715** | | | | **19,715/19,715** |

**块数 20，拆分数 0**（无块触发心跳拆分；21 处使用 scoped
`set_option maxHeartbeats 4000000 in`，均通过）。

## 3. 覆盖验证（硬指标）

探针 `probe/probe_roots.lean`（`lean --run`，LEAN_PATH = /tmp olean 镜像；
非官方地图）：对 `w6align_all` 与 20 条块级根取 `value? true` 的
`getUsedConstants`，按官方仪器同口径做传递 BFS（只跟踪 `Kepler.*`）。

```
ALIGN_UNIVERSE 19715
W6ALIGN_ALL_DIRECT_CONSTS 33
W6ALIGN_ALL_DIRECT_ALIGNS 0
W6ALIGN_ALL_VALUE_CLOSURE_ALIGNS 19715
W6ALIGN_ALL_MISSING_FROM_CLOSURE 0
BLOCK 0..19 DIRECT_ALIGNS 1000/…/715（逐块首末名见 logs/probe_roots.out）
BLOCKS_WITH_ALIGNS 20 / 20
COVERAGE_VERDICT PASS covered=19715/19715 threshold=19700
```

- **覆盖总账 = 19,715 / 19,715**（env 中 `Kepler.LP.W6Align.align_*` 全量），
  超出硬指标 ≥19,700；缺失集空。
- 读数口径如实：收拢根**直接**值只引用 20 条块级根（`DIRECT_ALIGNS 0`）；
  `align_*` 在**传递闭包**中全量命中（19,715），与官方仪器
  `value? true → getUsedConstants` BFS 完全同口径。块级根直接值各含
  1000 / 715 条 `align_*`。

## 4. standalone 编译（禁 lake）

- 命令：`LEAN_PATH="$(lake env printenv LEAN_PATH，开工时快照)" nice -n 19 lean -o out/Kepler/LP/W6AlignRoots.olean Kepler/LP/W6AlignRoots.lean`
  （cwd = shadow root `/tmp/w6align-roots-w2/src`；输入文件模块名
  `Kepler.LP.W6AlignRoots`，import 只解析到仓 HEAD 态 olean）。
- 结果：**RC=0，`grep -c error` = 0**，墙钟 **107.34s**（user 119.76s）。
- 产物：`W6AlignRoots.olean` 12,483,944 B，sha256
  `58856555d5045ec5eecbaaacce3c1c6fd89c97cd61352d94d387a96d5f353a89`。
- 未跑 `lake build`；未跑 `auto_gate`；未跑官方 union/orphan 仪器。

## 5. 公理面（如实报，期望 ⊆ [propext]）

`#print axioms`（logs/probe_axioms.out）：

```
'Kepler.LP.W6AlignRoots.w6align_all' depends on axioms: [propext]
'Kepler.LP.W6AlignRoots.w6align_block_00' depends on axioms: [propext]
'Kepler.LP.W6AlignRoots.w6align_block_10' depends on axioms: [propext]
'Kepler.LP.W6AlignRoots.w6align_block_19' depends on axioms: [propext]
'Kepler.LP.W6Align.align_00000' depends on axioms: [propext]
'Kepler.LP.W6Align.align_09999' depends on axioms: [propext]
'Kepler.LP.W6Align.align_19714' depends on axioms: [propext]
```

= **恰 `[propext]`**（标准三 `[propext, Classical.choice, Quot.sound]` 的真子集，
比期望更强，零 `sorryAx`）；生成件内无 `axiom` / `native_decide` / 真 `sorry`
（仅 docstring 两处「零 sorry」字样）。

## 6. 形式勘误（重要，供复核）

工单字面 `w6align_all : w6align_block_00 ∧ … ∧ w6align_block_19` **在 Lean 中
不可型**：`w6align_block_XX` 是定理名 = 证明项（其类型才是 Prop），不能作为
`And` 的命题参数。按工单括号允许的「**或等价的单个大合取**」实施：

- `w6align_all` 的**陈述** = 19,715 条命题的单个大合取，按块括起
  `(T00) ∧ (T01) ∧ … ∧ (T19)`，其中 `TXX` 即块级根陈述（类型逐字照抄）；
- `w6align_all` 的**证明项** = `⟨w6align_block_00, w6align_block_01, …,
  w6align_block_19⟩` —— 收拢根**直接消费 20 条块级根**，语义即「20 条块级根
  的合取」。

因此 `w6align_all` 直接值不含 `align_*`（DIRECT_ALIGNS 0），靠传递闭包覆盖
19,715 条；官方 union 仪器同为传递口径，不受影响。

## 7. 残留与预估（编排者跑官方仪器）

- 本波后 **`align_*` 游离 → 0**；`w6align` 原根保留（manual 清单两条并存）。
- 岛内其它残留（Basic/Table/invCertIdx_bounds 等，≈5–10 件）不在本波工单；
  align 定理**值**会传递拉入 `CertOf`/`listAt`/`decodeHypermap`/`natToksGo`/
  `decodeFacesF`、`LpGraphCert`、`dataAll`/`tameArchiveLists` 等
  （logs/probe_align_value_consts.out），实际入树面以仪器为准。
- 预估：K_UNIVERSE 不变；union K_REACH **+≈19,73x**；K_MODULES +1；
  ORPHANS **−≈19,715**（回落基线 ±小量，视上述 Basic/Table 拉入而定）；
  AXIOM 不变（本波零新公理）。

## 8. 铁律合规自检

- 主仓 tracked 零改动：全程 `/tmp/w6align-roots-w2/` 工作，收工
  `git status --porcelain` **空**；产物已入
  `~/c17_backup/lane_snapshots/w6align-roots-w2/`。
- 禁 `lake build` / `auto_gate` / 官方地图仪器：均未触；两脚本只改 manual
  清单、**未运行**（`#eval mainRun` 会跑官方统计，按铁律留给编排者）。
- 改动面恰为工单允许：新增 1 文件 + `Kepler.lean` 1 行 + 两脚本各 3 行（含注释）；
  未碰 W6Align 岛内与其它模块。
- standalone lean 自有并发 ≤1（≤3），全程 `nice -n 19`，spawn 前系统读数留痕
  （logs/sys_lean_reads.log）。
- 预算：工具调用约 48 次（<100），墙钟约 45 min（<3h）。

## 9. 收工读数与交付清单

- 收工 HEAD：`a102579f`；`git apply --check kit.diff`：**PASS**；
  主仓 `git status --porcelain`：**空（0 行）**。
- kit.diff sha256：`f2b0b4f7b4e9bd72be5490adf06c2aa6b3f76d26e23b569f246f5323ca1e0293`。
- 交付：`DELIVERY.md`（本件）、`Evidence.md`、`kit.diff`、`gen_roots.py`、
  `W6AlignRoots.lean`（生成件副本）、`roots_manifest.json`、`probe/`（3 个探针源）、
  `logs/`（编译输出/RC、覆盖探针、公理探针、align 值探针、sys 读数）。
