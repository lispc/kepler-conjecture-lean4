# DELIVERY — lp-archivecert-phaseA-w1（WO-1）

- 车道：`lp-archivecert-phaseA-w1`（用户 2026-12-07「WO 1 也发吧」；工单 =
  `hlp-unblock-2-w1/HLP-UNBLOCK-REPORT.md` §3 WO-1 + brief）
- 基线 HEAD：`c0a55b9429b6363544582200edbffecdb4e98b55`
- 判词：**`GATE-EXCEEDED`**（= `BUDGET_EXHAUSTED` 口径；**报数不判数学**，
  不判 hLP 路线死刑；适用范围 = 本车道 LpTermB `coreOfLit` 表示 + 标准
  `DecidableEq` 比较下的 kernel decide 单价）

## 交付物

| 件 | 路径（patch 内路径） | 行数 | 状态 |
|---|---|---|---|
| gate kit | `lean/Kepler/Text/LP/LpTermB.lean` | 209 | rc=0 |
| ℝ 声 | `lean/Kepler/Text/LP/LpSoundR.lean` | 582 | rc=0 |
| ℝ 语义 | `lean/Kepler/Text/LP/LpSemR.lean` | 205 | rc=0 |
| 终端声 | `lean/Kepler/Text/LP/LpTermBBound.lean` | 525 | rc=0 |
| axioms 探针 | `lean/Kepler/Text/LP/LpAxiomProbe.lean` | 47 | rc=0，22/22 标准三 |
| patch | `out/patch.diff`（相对 `c0a55b94`，5 新文件，1,745 行 diff） | | |
| gate 报告 | `out/D0-GATE-REPORT.md` | | |
| 证据 | `out/Evidence.md`、`logs/`（每模块 rc/时间/RSS + axioms 输出） | | |

## 接口（与 LP-CODE-SCOPE §1.3(0)(2)(4) 对照）

- `LpSoundR`：`cmRowEvalR`/`cmObjR`；`Kepler.LP.SparseI.dotR`（ℝ 版 dotRat）；
  `dotCTP_castR`/`bDotTP_castR`（ColMajor:371/396 逐行 ℝ 镜像）；
  `checkDualCMT_soundR`/`checkDualCMTF_soundR`（ColMajor:440/809 镜像）；
  `coreColSum_castR`/`coreRhsSum_castR`/`coreColDot_castR`/
  `coreColSumCol_castR` + `farkas_combo_eval(R/ColR)` +
  `farkasCheck_soundR`/`farkasCheckCol_soundR`/
  `farkasCheckCol_scaled_soundR`（LPFarkas:202/443/480 镜像）。
- `LpSemR`：`lsumR`/`mSatRX`/`rowSatXR`/`ModelRowXR`/`castModelXR`/`q10R`/
  `emitRowDatXR` + `emitRowDatXR_cast` + `emitRowDatXR_valid` +
  `modelOfXR`/`semOfXR` + `rowValidOfDatXR`（一行证明覆盖 147 族）。
  **口径说明**：`semOfXR := mSatRX ∘ modelOfXR`（定义为 model-row 满足形，
  与 scope §1.4 `ModelSatX` 的 mSat-of-modelOfX 接口一致，族内容仍在落库
  `modelOfX` dispatch；未复制 148 族 sem 语句——这是有意的接口选择，
  已在模块头注明）。
- `LpTermB`：`TermB`（g/p/cols/insts/mults）+ `isLnVar`/`lnObj` +
  `mapRow`/`mapRows`/`denseCoeffM`/`colEntriesM`/`cmOfMapped` +
  `coreOfLitW`/`coreOfLit`/`coreOfData`；`litRowB` p-精度 dispatch +
  `litRowB_spec`（3≤p≤7 分支=落库 litRowP{p}_spec）；`LPCMdecEq`
  （kernel 可求值 DecidableEq 实例）；§6/§7 稀疏语义（`get_colEntriesM` 等）。
- `LpTermBBound`：`TermBound`（lp/d/Y/D/G/check/bound/payload）+
  `TermB.ofPin` + `TermBound.sound`（hpre: semOfXR 全实例 + hmain +
  hcols + hln ⇒ False）+ `coreOfLit_eq_coreOfData`。
- 全部零 `axiom`/`sorry`/`admit`/`native_decide`；22 条探针 axiom 输出 = 
  `[propext]` / `[propext, Quot.sound]` / `[propext, Classical.choice,
  Quot.sound]`，**零 `sorryAx`**（logs/LpAxiomProbe.lean.log）。

## D0 gate（详见 out/D0-GATE-REPORT.md）

- **G0 首件不收敛**：753×467/nnz 1592，payload decide 在两种表示（首版、
  let 共享修复版）下 >2.5 min CPU / 15+ GB RSS 未完成，主动 kill（资源护栏
  自主收缩）。
- **G2 小件**：95×104/nnz 229 ⇒ **decide ≈ 12.6 s/条**（rc=0，标准
  `[propext, Quot.sound]`）。
- **负控 8/8**：错下标/错族/错载荷位/错 id/错 G 全 rc=1；头翻转 rc=0
  （E3 惰性）；mults 换序在 payload 层惰性（= 对偶层 Y 的事实，3b 控制
  在 landed `checkDualCMTF` 层闭合）。
- 缩放：nnz×cols 24k→743k（31×）时耗时从 12.6s 到不收敛 ⇒ 超线性；
  根因 = 符号键映射（`cols.idxOf` 逐 term + 每次比较 `(dr Gg i)` 重算）。

## 两个表示层缺陷（已修复，已入 patch；建议入 pitfall register）

1. **kernel 参数共享陷阱**：Lean kernel 的 β-归约是文本替换——定义体参数
   被引用 k 次即在每个使用点整体重求值。`cmOfMapped` 的 `ms` 每列引用一次
   ⇒ 求值量 O(cols × mapRows)（mapRows 每次 O(nnz×cols×dr)）⇒ RSS 爆 20GB+。
   修复 = 定义体内 `let` 绑定（kernel 对 let 值求值一次后共享）；`coreOfLitW`
   同款。**凡"参数在体内多次使用"的 builder 都必须 let 绑定。**
2. **`lp` 全限定**：bare `lp` 与 Mathlib `_root_.lp` 歧义 ⇒ gate 数据模板
   统一 `Kepler.LP.M05.T<id>.lp`（生成器 emit_gate.py 已固化）。

## 预算算术（报数）

G2 档 12.6 s/条（229 nnz）已 25× 超 0.5 s 门槛；G0 档不收敛。按完成点外推
全量 ≥150 CPU·h（顶穿 150h 总账余量 62h 数倍）；Farkas 路线同类件 P4
（107×112）实测 26.3 s 亦在十秒级——**两路线在 4.32.2 kernel decide 下的
终端级单价一致偏高**。数学面零问题（SELFCHECK 10/10 + litRowP{p}_spec）。

## 主推荐（对 WO-2/后续方向，交由用户裁）

**A 具体化 cols 键（主推荐）**：数据模块把 cols 的 `(dr Gg i)` 换成具体
dart 对字面量（Python 已知 `H.darts[i]`），比较的 cols 侧变字面 Nat 对；
row 侧仍 `(dr g i)`（落库字面行不可动），每比较省一半 `darts` 重算。
**预估**：仅降常数因子（~1.5–2×），不能把 G0 档拉回 0.5 s；若要全量可行，
需配合 (i) 抽样验证口径（每 .dat 族 1–2 条 + 全部负控，其余记录走运行纪律），
或 (ii) 用户明批 pin 重发把 payload 并入 pin 模块本体（一次 decode 摊薄）。
不建议在没有新表示（如预映射行表 C 方案实测）前，把全量 payload decide
排进预算。

## 未做 / 边界

- S2 全量 decide 抽样未做（gate 已败，per 编排者令）；G2 档 + 负控作为
  机制证据保留。
- G3/G4/G5…（106×112 以上）未测——按 gate 判定无需扩大样本。
- `LpTerminalPin` 定义零改动（红线）；未触 DEF-FIX、未重发 pin、未跑 M-05。
- M-05 舰队在测期间被他方 resume，槽位竞争使墙钟数字偏噪；CPU/user 时间
  与 rc 不受影响。
