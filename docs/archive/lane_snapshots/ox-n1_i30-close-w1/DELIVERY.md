# DELIVERY — `ox-n1_i30-close-w1`

> 车道 2026-12-05（编排者派发，用户明批「发」）。工单目标（未达成）：
> 证明 `nliOx3q1h_n1_i30`（`lean/Kepler/Nli/Assembly/Nli.lean:2458`，`:= sorry`）。
> 工作目录 `/tmp/ox-n1_i30-close-w1/`；快照
> `~/c17_backup/lane_snapshots/ox-n1_i30-close-w1/`（`SHA256SUMS`、0 symlink）。
> 基线 HEAD `0fd4d81ff`（车道运行时主仓 HEAD 已推进到 `01f72db4d`）；
> **主仓 tracked 零改动、不 commit**。Lean 4.32.2；单 lean、`nice -n 19`；
> 无 `lake build` / `auto_gate.sh` / 地图仪器；未设 agent 超时；未动
> certtm / TM3 / Mono\* / D / 585。

## §0 判词：**PAUSE_COST / BLOCKED**（编排者 2026-12-05 裁决）

**pinned 范围**：`current 449-node pi4 value DAG` + `landed exact semantic
terminal` + `1 lean`。这是 §7.2 的预算/成本暂停，**不是数学 NO-GO**。
**本车道没有证明 `nliOx3q1h_n1_i30`，没有改 `Nli.lean`，SORRIED 无变化，
不写任何「已闭合」措辞。**

实测结论（全部本车道原始输出在 `logs/`，见 `Evidence.md`）：

1. **660 叶 split tree 与快照逐位一致**：1319 节点（659 split + 660 PASS）、
   0 fail/guard；与 `ox-hol-split-parity-w1/out/tree_n1_i30_b2.leaves.tsv`
   660/660 行 **0 mismatch**（宽度/depth/status/slack）。`out/nodes.tsv`
   是全节点精确有理盒表，`out/leaves_table.tsv` 是 660 叶的 x/y 盒与
   kit slack。
2. **660 叶覆盖结构与根限制已内核验证**（新文件，标准三）：
   `OxN1I30CoverProto.tree_coversB : tree.coversB = true`（660 叶 `PosTree6`
   的精确 `splitOKB` 结构，18.6 s / 6.5 GB）与
   `i30RootBox_le_b0`（`i30RootBox ⊆` 覆盖根 `R`，x1/x2/x3/x5/x6 的
   上端几何余量 3.94e-4）。
3. **`xOxF_sq` 的放宽盒变体已证**：`OxN1I30BridgeB.xOxF_sqB` /
   `xOxF_sqB_FnI30`（`y2..y6 ≤ 2.4636`，正好覆盖 `i30RootBox` 的 x 像；
   标准三，6.7 s / 5.6 GB）。原因：`qQ = 6068931/1000000 = 6.068931`
   比 `(2 hminus)^2` 的外壳上界还大一点，`sqrt(qQ) = 2.46352004… > 2.46352`，
   原 `xOxF_sq` 的 `y_i ≤ 2 hminus` 在窄条
   `x ∈ ((2hminus)^2, qQ]`（宽 ≤ 9.875e-5）上必然失败。
4. **每叶语义终端成本（本车道实测，同叶 1261 = bprime c00）**：

| 路线 | 组成部分（实测） | real / maxRSS |
|---|---|---:|
| exact（`checkNLI6`） | `checkNLI6` 253.60 s + `leaf_pos_of` ≈ 10.6 s | **264.25 s / 12.33 GB** |
| exact 分解 | `Fold evalStep` 43.97 s；剩余（精确 root slack/box/nodes.all）≈ 199.6 s；`leaf_pos_of` ≈ 10.6 s | 44.0 + 199.6 + 10.6 |
| packed（**完整到正性**） | `pCheckFuseTPS` ≈ 16 s + `Fold sStepX` + `pCheckFuseTPS_validA` + 新终端引理 | **52.15 s / 8.98 GB** |
| `Fold sStepX` 单独 | — | 54.83 s / 8.83 GB（单文件口径） |
| 对照（landed） | `pCheckFuseTPS` c00（bprime） | 15.68 s / 8.4 GB |
| 对照（landed） | 岛叶 `OxI.pCheckFuseTPS`（island bridge） | 10.4–10.5 s / 2.38 GB |
| 对照（landed） | Hl23 叶（359 节点，`checkNLI6+leaf_target_pos`） | 55.7–66.3 s / 11.2 GB |

   packed 路线 vs exact：**52.15 s vs 264.25 s = 5.07× 便宜**，且
   `nli_pos_of_validA_dSlack`（本车道新写，约 60 行）把「`ValidA` + `dSlackOk`
   ⇒ 正性」补上了（标准三）。**没有缺失的终端引理**；缺口只剩
   `sRoot.f = FnI30` 的表达式桥（§2）和 660 叶的量产成本。
5. **660 叶预测**：packed 52 s/叶 ⇒ **9.6 CPU·h @1 lean**（若用岛叶 + island_validA
   替换 pCheckFuseTPS，投影 ≈ 47 s/叶 ⇒ 8.6 h）；exact 264 s/叶 ⇒ **48.4 h**。
   HOL `n1_i30` = 1,913.666 s = **0.53 h** ⇒ packed **18×**、exact **91×** HOL。
   **OVER 3× band（AGENTS §7.3），需用户明批才能跑 fleet**；车道无权自批。
6. **表示非一致**（结构性）：660 叶的 kit 通过来自 **642 `pilot` + 18 `auto`**
   （逐节点 min-width）。18 个叶的 ID/深度/pilot-slack/auto-slack 见 §2；
   固定 `SHIFT_NEG` 均匀模式 kit 级 19/660 失败（min −0.142），
   全 14 节点 shift_lo 574/660 失败（min −0.275）。⇒ **单一静态 DAG 模板
   + 单一共享 `Fcert0_ = FnI30` 桥不存在**；需要 per-pattern（≥3–16 变体）
   桥，或把那 18 叶再切分（改变 660 计数）。

## §1 已内核验证的交付物（可独立审查）

| 文件 | 行 | 定理 | axioms | 成本 |
|---|---:|---|---|---|
| `lean/Kepler/Text/OxN1I30BridgeB.lean`（patch §1） | 145 | `xOxF_sqB` / `xOxF_sqB_FnI30` | 标准三 | 6.7 s / 5.6 GB |
| `lean/Kepler/Text/OxN1I30CoverProto.lean`（patch §2） | 1375 | `tree_coversB` / `i30RootBox_le_b0` | 标准三 | 18.6 s / 6.5 GB |

`patch.diff` = 纯新增这 2 文件（`a/lean/... b/lean/...`），
`git apply --check` 在 `01f72db4d` PASS；不含 `Nli.lean` 修改。

## §2 表示非均匀：18 个 `auto` 叶的 ID 与失败模式

失败模式：这些叶盒较大（depth 7/9），其 dih 的 `t = -Δ4/√(4x1Δ)` 区间更宽；
`pilot`（固定 `SHIFT_NEG` 9 位移位）的 atan 包络 slack < 0，而 `auto`
（逐节点在 plain/shift_lo/shift_hi 里选最小 atan 宽度）slack > 0。
坐标均为 kit `emit_generic.check` 的精确值：

| leaf | depth | pilot slack | auto slack |
|---:|---:|---:|---:|
| 189 | 7 | −0.00759319 | +0.0199276 |
| 220 | 7 | −0.0300245 | +0.0080724 |
| 233 | 7 | −0.274917 | +0.0119129 |
| 234 | 7 | −0.0404383 | +0.0168617 |
| 235 | 7 | −0.269973 | +0.0117341 |
| 236 | 7 | −0.0315028 | +0.0190469 |
| 237 | 7 | −0.137534 | +0.0711435 |
| 245 | 7 | −0.242969 | +0.0289319 |
| 246 | 7 | −0.109496 | +0.0325175 |
| 603 | 9 | −0.00123774 | +0.0084775 |
| 619 | 9 | −0.00204291 | +0.0125295 |
| 638 | 9 | −0.198909 | +0.0144432 |
| 649 | 9 | −0.0038686 | +0.00794093 |
| 660 | 9 | −0.179073 | +0.0279804 |
| 661 | 9 | −0.0522426 | +0.0179675 |
| 662 | 9 | −0.00901363 | +0.0388486 |
| 663 | 9 | −0.115427 | +0.0528836 |
| 664 | 9 | −0.0736465 | +0.0745507 |

其余 642 叶 `pilot` 通过（slack min `8.54856e-06`，leaf 1309，depth 30）。
逐叶 `auto` 签名共 16 种（主导 `ppllllppplllll` = 614 叶；全移位
`llllllllllllll` = 11 叶）。根盒上 14 个 dih 排列的 `t` 区间都 `t < 1`
（max 0.551891），故 shift_lo 在根盒上**语义成立**；失败纯粹是包络宽度。

## §3 qQ sliver（数值证据）

- `i30RootBox`：x2/x3/x5/x6 ∈ `[4, qQ]`，`qQ = 6068931/1000000 = 6.068931`。
- `2*hminus` 的外壳界（`NliBanks17.nb17_hminus_bounds`）：`2hminus ≤ 2.46352`，
  `(2hminus)^2 ≤ 6.0689307904 < qQ`；`sqrt(qQ) = 2.4635200425… > 2.46352`。
- 所以 `x ∈ ((2hminus)^2, qQ]`（宽 ≤ `6.068931 − 6.06883225 = 9.875e-5`）
  的 `sqrt x` 超出 `2 hminus`，`OxXSpaceBridge.xOxF_sq` 不能用；
  `xOxF_sqB` 用 `y ≤ 24636/10000 = 2.4636`（`y/2 ≤ 1.2318 < h0 = 1.26`，
  `lmfun`/`gchi` 分支不变），已证。

## §4 覆盖/桥设计（已核实，仅剩叶值与表达式桥）

```
covers:  i30RootBox --(i30RootBox_le_b0)--> b0 --tree_coversB/covers_point-->
         660 leaf boxes (exact split tree)
leaf:    x ∈ C  -->  y = sqrt x ∈ y-box (30-digit outward sqrt)
         --> 0 < FnI30 y   [BLOCKED: per-leaf semantic cert + FnI30 bridge]
         --> 0 < xOxF x      [xOxF_sqB_FnI30]
h:       ∀ x ∈ i30RootBox, 0 < xOxF x
final:   n1_i30_e2e h  ==>  nliOx3q1h_n1_i30
```

x 叶 → y 盒成员性：`ylo = sqrt_down xlo`、`yhi = sqrt_up xhi`，`sqrt` 单调；
`y` 上界用 `y = sqrt x ≤ sqrt xhi ≤ 2.4636`（`xhi ≤ 2.4636²`），不用盒的
`yhi`（可能多 1 ulp），这是 `xOxF_sqB` 假设成立的关键。

## §5 后续解锁路径

1. **每叶 packed 路线（已实测可行）**：52 s/叶（含 `CheckFuseTPS` 16 s、
   `sStepX` fold、`ValidA`、新终端引理），仍需 `sRoot.f = FnI30` 的
   **表达式桥**。若统一到一种模板（见 §2）则桥是**一次共享**：
   生成 `f0..f448` + `PShape` 链（Hl23 的先例：790 行 Fun + 2252 行 Align，
   32 s + 11 s 编译）+ 13 个 dih atom 引理 + 9 个 sqrt/delta atom + 最终
   `ring`；≈ 3–5k 生成行、一次性 1–2 h。剩余差异：shift_lo 原子需 `t<1`
   （9 个负排列原子由 `Δ4 > 0 ⇒ t<0<1`；正排列原子需
   `|Δ4| < √(4x1Δ)` 的多项式不等式，尚无 landed 引理）。
2. **18 叶**：per-pattern 桥（≥3 种）或再切分；再切分会使叶数 ≠ 660，
   但 h 仍成立（只是偏离快照口径，需 CONDITIONAL 处理）。
3. **量产量**：660 × 52 s = 9.6 h @1 lean（岛叶投影 8.6 h），
   18–20× HOL；需用户明批（OVER 3×）。若只求「先闭一条债」，
   这是最小可行成本；若走 exact 路线则 48 h。
4. **可选的更便宜终端**：把 `sStepX`/`ValidA` 的语义归纳下沉到 packed 层
   （用已落库的 `coversJet` + guard 单调性），可把 52 s 再降到 ~20 s；
   属于新开发（~300–600 行），不是本车道范围。

## §6 纪律与信任

- 零 `axiom`/`sorry`/`admit`/`native_decide`：本车道新增 Lean 文件
  declaration 级 0 命中；交付的 4 条定理 `#print axioms` = 标准三
  （`logs/bridgeB.out`、`logs/coverproto.out`、`logs/packed1261.out`）。
- 主仓 tracked 零改动；未改 `Kepler/OxIsland` 已落库文件；未动
  certtm / TM3 / Mono\* / D / 585；`patch.diff` 纯新增 2 文件。
- 编译：全程 ≤1 lean；峰值 RSS 12.33 GB（exact pilot），packed 8.98 GB，
  cover 6.45 GB；pressure 1。无 `lake build` / `auto_gate.sh` / 地图仪器。
- **未写** SORRIED 变更；**未声称**任何债务闭合。

## §7 快照

`~/c17_backup/lane_snapshots/ox-n1_i30-close-w1/`：
`DELIVERY.md`、`Evidence.md`、`ERRATA.md`、`SHA256SUMS`（0 symlink）、
`patch.diff`、`out/nodes.tsv`、`out/leaves_table.tsv`、
`PHASE0.md`（复现口径与逐字复用说明）、`probe/`（只读 kit 副本）、
`phase0/{replay_tree,leaf_table,pattern_probe}.py`、
`gen/{leaf_module,cover_proto}.py`、
`lean/{PilotL1261,PilotL1309,PilotSemFold1261,PilotPacked1261,OxN1I30BridgeB,OxN1I30CoverProto}.lean`、
`logs/`（全部原始编译输出与 `/usr/bin/time -l`）。
