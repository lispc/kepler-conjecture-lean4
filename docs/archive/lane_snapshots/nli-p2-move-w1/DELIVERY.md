# NLI reorg P2+P3 — 搬移 + shim（车道 nli-p2-move-w1）

> 基线：主仓 HEAD `8932b517`（branch main，工作树干净）。工作树 `/tmp/nli-p2-move-w1`
> （同 commit，`git worktree add`）。本车道**未 commit / 未 push / 未改主仓**。
> 交付物：本文件 + `patch.diff`（6.2 MB，`git apply --check` PASS，见 §7）。

## 0. 一句话结论

**58 个树内手写模块 + 8 个 legacy 真资产（7 个目标文件）已零内容改动搬入 `Kepler/Nli/`**：
58 个旧路径留 2 行 shim（模块名变、namespace 不变 ⇒ FQN 全等），legacy 不建 shim；
全部 155 次 4.32 单文件编译 RC=0 / errs=0，7 条 `#print axioms` 探针全部 = 标准三
`[propext, Classical.choice, Quot.sound]`，两道静态闸 PASS，`Final` 闭包 **8931 → 8965（+34，
零丢失）**，`default` 闭包 **885 不变**。

## 1. 数量与差集

| 项 | 数量 | 说明 |
|---|---:|---|
| 树内 `git mv` | **58** | = scout §3 表 59 行 − `Kepler.NliBanks21`（留 P5-b）；`Gamma4SharpRoute` 本就在 “stay” 段 |
| 新建 shim | **58** | 每个 2 行（见 §5.1：`/-!` 会被 Lean 4.32 拒绝，改用 `/-`） |
| legacy 拉回 | **10 源文件 → 7 目标文件**（8 个真资产，Wt0 两件合并） | 无 shim（全树零 importer，已核） |
| 新增手写行 | **+116**（58 shim × 2） | 另有 Wt0 合并的 +5 header 行（见 §5.3） |
| 内容改动 | **0** | 58/58 + 8/8 逐件 blob SHA 全等（§6.1）；Wt0 逐行 verbatim（§6.2） |
| 未搬 | `NliBanks21`（227 扇入，P5-b）、`Text.Gamma4SharpRoute`（永久留 Text）、51 个生成物（`NliKit/BoxTreeS*`、`Interval/Cases/*`、`Text/TaylorSecond/W1DC_*`） | — |

## 2. 最终 move 表（58 个树内模块，旧→新，内容零改动）

> `lines` = 搬移后新文件行数（`wc -l` 口径）；`shim lines` = 旧路径文件行数。
> shim 文本（逐字）：`/- Shim: moved to \<new module\> (NLI reorg P2). -/` + `import \<new module\>`

| # | old module (shim retained) | new module | new path | lines | shim lines |
|---:|---|---|---|---:|---:|
| 1 | `Kepler.A2QITNPEAGlue` | `Kepler.Nli.Banks.Rest.A2QITNPEAGlue` | `lean/Kepler/Nli/Banks/Rest/A2QITNPEAGlue.lean` | 158 | 2 |
| 2 | `Kepler.NliBanks` | `Kepler.Nli.Banks.Rest.NliBanks` | `lean/Kepler/Nli/Banks/Rest/NliBanks.lean` | 211 | 2 |
| 3 | `Kepler.NliBanks2` | `Kepler.Nli.Banks.Rest.NliBanks2` | `lean/Kepler/Nli/Banks/Rest/NliBanks2.lean` | 1165 | 2 |
| 4 | `Kepler.NliBanks3` | `Kepler.Nli.Banks.Rest.NliBanks3` | `lean/Kepler/Nli/Banks/Rest/NliBanks3.lean` | 442 | 2 |
| 5 | `Kepler.NliBanks4` | `Kepler.Nli.Banks.Rest.NliBanks4` | `lean/Kepler/Nli/Banks/Rest/NliBanks4.lean` | 338 | 2 |
| 6 | `Kepler.NliBanks5` | `Kepler.Nli.Banks.Rest.NliBanks5` | `lean/Kepler/Nli/Banks/Rest/NliBanks5.lean` | 434 | 2 |
| 7 | `Kepler.NliBanks6` | `Kepler.Nli.Banks.Rest.NliBanks6` | `lean/Kepler/Nli/Banks/Rest/NliBanks6.lean` | 378 | 2 |
| 8 | `Kepler.NliBanks7` | `Kepler.Nli.Banks.Rest.NliBanks7` | `lean/Kepler/Nli/Banks/Rest/NliBanks7.lean` | 317 | 2 |
| 9 | `Kepler.NliBanks8` | `Kepler.Nli.Banks.Rest.NliBanks8` | `lean/Kepler/Nli/Banks/Rest/NliBanks8.lean` | 342 | 2 |
| 10 | `Kepler.NliBanks9` | `Kepler.Nli.Banks.Rest.NliBanks9` | `lean/Kepler/Nli/Banks/Rest/NliBanks9.lean` | 265 | 2 |
| 11 | `Kepler.NliBanks12` | `Kepler.Nli.Banks.Rest.NliBanks12` | `lean/Kepler/Nli/Banks/Rest/NliBanks12.lean` | 328 | 2 |
| 12 | `Kepler.NliBanks13` | `Kepler.Nli.Banks.Rest.NliBanks13` | `lean/Kepler/Nli/Banks/Rest/NliBanks13.lean` | 303 | 2 |
| 13 | `Kepler.NliBanks17` | `Kepler.Nli.Banks.Rest.NliBanks17` | `lean/Kepler/Nli/Banks/Rest/NliBanks17.lean` | 204 | 2 |
| 14 | `Kepler.NliHminus` | `Kepler.Nli.Banks.Rest.NliHminus` | `lean/Kepler/Nli/Banks/Rest/NliHminus.lean` | 287 | 2 |
| 15 | `Kepler.Text.FhbEtaCurve` | `Kepler.Nli.Banks.Rest.FhbEtaCurve` | `lean/Kepler/Nli/Banks/Rest/FhbEtaCurve.lean` | 405 | 2 |
| 16 | `Kepler.Text.FhbG3posCurve` | `Kepler.Nli.Banks.Rest.FhbG3posCurve` | `lean/Kepler/Nli/Banks/Rest/FhbG3posCurve.lean` | 108 | 2 |
| 17 | `Kepler.Text.NliQitnpea` | `Kepler.Nli.Banks.Rest.NliQitnpea` | `lean/Kepler/Nli/Banks/Rest/NliQitnpea.lean` | 142 | 2 |
| 18 | `Kepler.Text.PackingAuto22PackIneqA` | `Kepler.Nli.Banks.Rest.PackIneqA` | `lean/Kepler/Nli/Banks/Rest/PackIneqA.lean` | 203 | 2 |
| 19 | `Kepler.NliBanks15` | `Kepler.Nli.Banks.Tsk.NliBanks15` | `lean/Kepler/Nli/Banks/Tsk/NliBanks15.lean` | 443 | 2 |
| 20 | `Kepler.NliBanks16` | `Kepler.Nli.Banks.Tsk.NliBanks16` | `lean/Kepler/Nli/Banks/Tsk/NliBanks16.lean` | 247 | 2 |
| 21 | `Kepler.Text.PackIneqBiefjhuClose` | `Kepler.Nli.Banks.Tsk.PackIneqBiefjhuClose` | `lean/Kepler/Nli/Banks/Tsk/PackIneqBiefjhuClose.lean` | 20 | 2 |
| 22 | `Kepler.Text.PackIneqTskXLLIPLS` | `Kepler.Nli.Banks.Tsk.PackIneqTskXLLIPLS` | `lean/Kepler/Nli/Banks/Tsk/PackIneqTskXLLIPLS.lean` | 166 | 2 |
| 23 | `Kepler.Text.PackIneqTskXLLIPLSClose` | `Kepler.Nli.Banks.Tsk.PackIneqTskXLLIPLSClose` | `lean/Kepler/Nli/Banks/Tsk/PackIneqTskXLLIPLSClose.lean` | 50 | 2 |
| 24 | `Kepler.NliBanks10` | `Kepler.Nli.Banks.Cell3.NliBanks10` | `lean/Kepler/Nli/Banks/Cell3/NliBanks10.lean` | 442 | 2 |
| 25 | `Kepler.NliBanks11` | `Kepler.Nli.Banks.Cell3.NliBanks11` | `lean/Kepler/Nli/Banks/Cell3/NliBanks11.lean` | 424 | 2 |
| 26 | `Kepler.NliBanks18` | `Kepler.Nli.Banks.Cell3.NliBanks18` | `lean/Kepler/Nli/Banks/Cell3/NliBanks18.lean` | 3046 | 2 |
| 27 | `Kepler.NliBanks19` | `Kepler.Nli.Banks.Cell3.NliBanks19` | `lean/Kepler/Nli/Banks/Cell3/NliBanks19.lean` | 282 | 2 |
| 28 | `Kepler.NliBanks20` | `Kepler.Nli.Banks.Cell3.NliBanks20` | `lean/Kepler/Nli/Banks/Cell3/NliBanks20.lean` | 1563 | 2 |
| 29 | `Kepler.NliBanks22` | `Kepler.Nli.Banks.Cell3.NliBanks22` | `lean/Kepler/Nli/Banks/Cell3/NliBanks22.lean` | 1878 | 2 |
| 30 | `Kepler.NliBanks23` | `Kepler.Nli.Banks.Cell3.NliBanks23` | `lean/Kepler/Nli/Banks/Cell3/NliBanks23.lean` | 2036 | 2 |
| 31 | `Kepler.NliBanks24` | `Kepler.Nli.Banks.Cell3.NliBanks24` | `lean/Kepler/Nli/Banks/Cell3/NliBanks24.lean` | 1326 | 2 |
| 32 | `Kepler.NliBanks25` | `Kepler.Nli.Banks.Cell3.NliBanks25` | `lean/Kepler/Nli/Banks/Cell3/NliBanks25.lean` | 2994 | 2 |
| 33 | `Kepler.NliBanks26` | `Kepler.Nli.Banks.Cell3.NliBanks26` | `lean/Kepler/Nli/Banks/Cell3/NliBanks26.lean` | 1493 | 2 |
| 34 | `Kepler.NliBanks27` | `Kepler.Nli.Banks.Cell3.NliBanks27` | `lean/Kepler/Nli/Banks/Cell3/NliBanks27.lean` | 295 | 2 |
| 35 | `Kepler.Targets.Wt2A` | `Kepler.Nli.Banks.Cell3.Wt2A` | `lean/Kepler/Nli/Banks/Cell3/Wt2A.lean` | 21 | 2 |
| 36 | `Kepler.Text.NliSqrt8` | `Kepler.Nli.Banks.Cell3.NliSqrt8` | `lean/Kepler/Nli/Banks/Cell3/NliSqrt8.lean` | 4058 | 2 |
| 37 | `Kepler.NliBanksZTGIJCF4Bounds` | `Kepler.Nli.Banks.Ztg.NliBanksZTGIJCF4Bounds` | `lean/Kepler/Nli/Banks/Ztg/NliBanksZTGIJCF4Bounds.lean` | 131 | 2 |
| 38 | `Kepler.NliBanksZTGIJCF4Dih` | `Kepler.Nli.Banks.Ztg.NliBanksZTGIJCF4Dih` | `lean/Kepler/Nli/Banks/Ztg/NliBanksZTGIJCF4Dih.lean` | 6192 | 2 |
| 39 | `Kepler.NliBanksZTGIJCF4Route` | `Kepler.Nli.Banks.Ztg.NliBanksZTGIJCF4Route` | `lean/Kepler/Nli/Banks/Ztg/NliBanksZTGIJCF4Route.lean` | 438 | 2 |
| 40 | `Kepler.NliKit.BoxTree` | `Kepler.Nli.Kernels.BoxTree.BoxTree` | `lean/Kepler/Nli/Kernels/BoxTree/BoxTree.lean` | 168 | 2 |
| 41 | `Kepler.Text.TskXLLIPLSLemmas` | `Kepler.Nli.Kernels.Tsk.TskXLLIPLSLemmas` | `lean/Kepler/Nli/Kernels/Tsk/TskXLLIPLSLemmas.lean` | 93 | 2 |
| 42 | `Kepler.Text.NliQitnpea12ArctanSeries` | `Kepler.Nli.Kernels.Qitnpea.Qitnpea12ArctanSeries` | `lean/Kepler/Nli/Kernels/Qitnpea/Qitnpea12ArctanSeries.lean` | 205 | 2 |
| 43 | `Kepler.Text.BernsteinLeaf0011` | `Kepler.Nli.Kernels.Ztg.BernsteinLeaf0011` | `lean/Kepler/Nli/Kernels/Ztg/BernsteinLeaf0011.lean` | 1719 | 2 |
| 44 | `Kepler.Text.Ox3q1hChain3` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChain3` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChain3.lean` | 314 | 2 |
| 45 | `Kepler.Text.Ox3q1hChainBatch1` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainBatch1` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainBatch1.lean` | 595 | 2 |
| 46 | `Kepler.Text.Ox3q1hChainBatch2` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainBatch2` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainBatch2.lean` | 1376 | 2 |
| 47 | `Kepler.Text.Ox3q1hChainBatch3` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainBatch3` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainBatch3.lean` | 1279 | 2 |
| 48 | `Kepler.Text.Ox3q1hChainBatch4` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainBatch4` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainBatch4.lean` | 1360 | 2 |
| 49 | `Kepler.Text.Ox3q1hChainBatch5` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainBatch5` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainBatch5.lean` | 1198 | 2 |
| 50 | `Kepler.Text.Ox3q1hChainBatch6` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainBatch6` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainBatch6.lean` | 1417 | 2 |
| 51 | `Kepler.Text.Ox3q1hChainSplit1` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainSplit1` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainSplit1.lean` | 1271 | 2 |
| 52 | `Kepler.Text.Ox3q1hChainSplit2` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainSplit2` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainSplit2.lean` | 1147 | 2 |
| 53 | `Kepler.Text.Ox3q1hChainSplitKit` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainSplitKit` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainSplitKit.lean` | 195 | 2 |
| 54 | `Kepler.Text.Ox3q1hConcaveKit` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hConcaveKit` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hConcaveKit.lean` | 143 | 2 |
| 55 | `Kepler.Text.Ox3q1hLin46` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hLin46` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hLin46.lean` | 875 | 2 |
| 56 | `Kepler.Text.Ox3q1hRebate` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hRebate` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hRebate.lean` | 130 | 2 |
| 57 | `Kepler.Text.Ox3q1hS2aBox5Y4` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hS2aBox5Y4` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hS2aBox5Y4.lean` | 495 | 2 |
| 58 | `Kepler.Text.Ox3q1hSliceRebate` | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hSliceRebate` | `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hSliceRebate.lean` | 136 | 2 |

阶段归属：**Rest 批 15 个**（#1–#18 除 #4/#6/#14 三个 P3 件）＋ **Tsk 批 5 个**（#19–#23）
＋ **Cell3 批 11 个**（#24、#26–#36 除 #25）＋ **Ztg 批 3 个**（#37–#39）＋ **Kernels 批 19 个**
（#40–#58）＋ **P3 4 个**（#4 `NliBanks3`、#6 `NliBanks5`、#14 `NliHminus`、#25 `NliBanks11`）
= 15+5+11+3+19+4 = **58**。P3 的 4 个 shim 文案同样写 `(NLI reorg P2)`（照工单模板逐字，
未因阶段改字）。

## 3. legacy 拉回明细（8 真资产 / 10 源文件 → 7 目标文件）

| # | 源（legacy，HEAD `8932b517`） | 目标 | 行数 | 处理 |
|---:|---|---|---:|---|
| 1 | `lean/legacy/Kepler/NliBanks14.lean` | `lean/Kepler/Nli/Banks/Rest/NliBanks14.lean`（`Kepler.Nli.Banks.Rest.NliBanks14`） | 432 | `git mv`，blob 全等 |
| 2 | `lean/legacy/Kepler/NliBanksZTGIJCF4G4Residual.lean` | `lean/Kepler/Nli/Banks/Ztg/G4Residual.lean`（`Kepler.Nli.Banks.Ztg.G4Residual`） | 522 | `git mv`，blob 全等 |
| 3 | `lean/legacy/Kepler/NliWt0Corner.lean` + `NliWt0LogKit.lean` | `lean/Kepler/Nli/Kernels/Cell3/Wt0.lean`（`Kepler.Nli.Kernels.Cell3.Wt0`） | 507 | **合并**（§5.3） |
| 4 | `lean/legacy/Kepler/Text/FhbG3posEndpoint.lean` | `lean/Kepler/Nli/Banks/Rest/FhbG3posEndpoint.lean` | 979 | `git mv`，blob 全等 |
| 5 | `lean/legacy/Kepler/Text/Gamma4ParamD.lean` | `lean/Kepler/Nli/Kernels/Ztg/Gamma4ParamD.lean` | 287 | `git mv`，blob 全等 |
| 6 | `lean/legacy/Kepler/Text/IyouSharpV2.lean` | `lean/Kepler/Nli/Banks/Tsk/IyouSharpV2.lean` | 762 | `git mv`，blob 全等 |
| 7 | `lean/legacy/Kepler/Text/Ox3q1hS2aConsumerKit.lean` | `lean/Kepler/Nli/Kernels/Ox3q1h/S2aConsumerKit.lean` | 64 | `git mv`，blob 全等 |
| 8 | `lean/legacy/Kepler/Text/Ox3q1hS2aDomainKit.lean` | `lean/Kepler/Nli/Kernels/Ox3q1h/S2aDomainKit.lean` | 75 | `git mv`，blob 全等 |
| 9 | `lean/legacy/Kepler/Text/Ox3q1hS2aSupplyKit.lean` | `lean/Kepler/Nli/Kernels/Ox3q1h/S2aSupplyKit.lean` | 482 | `git mv`，blob 全等 |

- **不建 shim**：全树 `^import legacy` 命中 0（机械核过），模块名 `legacy.Kepler.*` 无消费者。
- namespace 全部保留原样（`Kepler.NliWt0Corner` / `Kepler.NliWt0LogKit` / `Kepler.Text` /
  `Kepler.NliBanks14` 等），故所有声明 FQN 不变。
- `legacy/` 目录原来不在任何 `lean_lib` 的 glob 内（`lakefile.toml` 只有 `Kepler.*` glob），
  搬回后 7 个文件首次进入 `Kepler.*` 成员资格（仍不进 `KeplerText`/`KeplerAcceptance` 闭包）。
- 未拉回（按 scout §6 判定留 legacy，共 16 个 / 69,080 行）：`NliKit.BoxTreeR3Probe`、
  `NliKit.BoxTreeSqrt8Replay`、`NliKit.BoxTreeWt2AReplay`、`Text.FhbFloorMono`、
  `Text.Ox3q1hCornerPilot`、`Text.Ox3q1hGateBatchA–D`、`Text.Ox3q1hS2bBox5CornersA–D`、
  `Text.BernsteinRoot1100`。

## 4. 分批编译（4.32 + `.lake-432` 复制池，`nice -n 19`，同时 ≤1 lean）

池：`/tmp/nli-p2-pool`（`cp -Rc` 复制 `.lake-432/build/lib/lean/Kepler` = 7.7 GB / 9,353 oleans，
`find -type l | wc -l` = **0**，PR-36）。`LEAN_PATH = $POOL : $L432/build/lib/lean : 8×packages/build/lib/lean : toolchain/lib/lean`。
每批按“新路径模块 → 旧路径 shim”交错（上游先编，保证 shim 先于下游消费者落地）。

| 批 | 内容 | 编译数 | 结果 | 累计 lean 墙钟 |
|---|---|---:|---|---:|
| 0 | 池内前置件（4.32 缺 olean，源零改动）：`Nli.Core.Monotone`、`Nli.Core.Sqrt2`、`Text.Gamma4WideKink`、`Text.Gamma4WideD`、`Text.Gamma4WideBanks` | 5 | 5/5 RC=0 | 31 s |
| 1 | Rest 15 新 + 15 shim + 直接 importer `Text.ZTGDihKit`、`TaylorSecond.LeafKit`、`Wt1TowerKit`、`TaylorSecond.HminusTight` | 34 | 34/34 RC=0 | 256 s |
| 2 | Tsk 5 新 + 5 shim；P3 4 新（`NliHminus`/`NliBanks3`/`NliBanks5`/`NliBanks11`）+ 4 shim + 5 个 Rest 下游重编（`NliBanks4/6/7/8/17`，走新 shim 链） | 23 | 23/23 RC=0 | 161 s |
| 3 | Cell3 12 新 + 12 shim + `NliBanks21`（227 扇入，走 shim）+ 9× `TaylorSecond.W1DCAssembly15866–15874` | 34 | 34/34 RC=0 | 752 s（`NliSqrt8` 单件 296 s） |
| 4 | Ztg 3 新 + 3 shim + `Text.ZTGJointKit` | 7 | 7/7 RC=0 | 195 s（`ZTGIJCF4Dih` 173 s） |
| 5a | Kernels 19 新 + 19 shim + `NliKit.BoxTreeS8Rows`/`BoxTreeWt2ARows` + `Text.PackIneqTskXLLIPLS` 重编 + 前置件 `Text.Gamma4Param` | 42 | 42/42 RC=0 | 184 s |
| 5b | legacy 9 模块（含合并后的 `Wt0`）+ `Kepler.Assembly`（全模块，含 97 条 `nli*`） | 10 | 10/10 RC=0 | 343 s（`FhbG3posEndpoint` 266 s） |
| **合计** | — | **155** | **155/155 RC=0，errs=0** | **1,922 s ≈ 32 min** |

- 每个编译都断言 `RC=0` ∧ `errs=0`（error 行计数）∧ 产物落在池 `$POOL/Kepler/<path>.olean`。
- 失败即停（`STOP_ON_FAIL`）并由本车道回滚该批；实际零失败（唯一失败是 shim 文案 `/-!`，见 §5.1，
  当批修正后重跑）。
- 只读约束遵守：未 `lake build`、未 `auto_gate.sh`、未跑地图仪器、未 `rm -rf`、未 `exec` 起 lean、
  未改 `lean/.lake*`、未抢主仓 `.lake`。

## 5. 与工单/ scout 的偏离与异常（全部为“实际为准”）

### 5.1 shim 文案用 `/-` 而非 `/-!`（**必须偏离，否则编译失败**）

工单模板给的是 `/-! Shim: ... -/`。Lean 4.32 实测报错：

```
<p>/Kepler/A2QITNPEAGlue.lean:2:0: error: invalid 'import' command,
  it must be used in the beginning of the file
```

`/-!` 是 doc-comment（算一条 command），`import` 其后非法；仓库既有文件正是用 `/-` 而不是 `/-!`
（如 `Kepler/Text/TskXLLIPLSLemmas.lean:1` 的 `/-` 后接 `import`）。最终 shim 逐字：

```
/- Shim: moved to `<new module>` (NLI reorg P2). -/
import <new module>
```

⇒ **shim = 2 行**（工单写“3 行”），58 个共 +116 行。

### 5.2 `Kepler.Text.TskXLLIPSLemmas` 不存在，实际是 `TskXLLIPL**S**Lemmas`

scout §3/§5 写 `Kepler.Text.TskXLLIPSLemmas`（94 行），树内实际
`lean/Kepler/Text/TskXLLIPLSLemmas.lean`（93 行，双 L）。按实际搬为
`Kepler.Nli.Kernels.Tsk.TskXLLIPLSLemmas`，旧路径 `Kepler/Text/TskXLLIPLSLemmas.lean` 留 shim。
（唯一消费者 `Text.PackIneqTskXLLIPLS` 已重编 PASS。）

### 5.3 `NliWt0Corner` + `NliWt0LogKit` 合并为 `Wt0.lean`（唯一非纯搬移件）

- 合并方式 = **import 提升 + 原文拼接**，两个 namespace 体**逐行 verbatim**（§6.2 机械验证）：
  - header 5 行（`import Kepler.NliBanks12` / `import Kepler.Interval.Trans` /
    `import Kepler.NliBanks18` / `import Kepler.Text.Gamma4ValArctan` + 空行）；
  - `NliWt0Corner` 第 3–449 行原样（含 `set_option maxHeartbeats 8000000`）；
  - 1 空行；
  - `NliWt0LogKit` 第 3–56 行原样（原两个 import 行已上移）。
- 结果 507 行 = 5 + 447 + 1 + 54。原 `legacy/Kepler/NliWt0Corner.lean` 与
  `legacy/Kepler/NliWt0LogKit.lean` 已 `git rm`（patch 内 `D` + `R088`）。
- 两个旧 namespace 都保留 ⇒ `Kepler.NliWt0Corner.*` / `Kepler.NliWt0LogKit.*` FQN 不变。

### 5.4 4.32 池缺 6 个前置 olean，车道内现编（源零改动）

`.lake-432` 是 4.32 legacy artifact（`Text/PackingAuto21.olean` mtime 2026-11-23，早于 C1b 拆分；
`Nli/Core/*` 与 `Gamma4WideKink/D/Banks`、`Gamma4Param` 无 olean）。为让 4.32 验证可行，先在池内
编译这 6 个**未改动**源（`Gamma4Param` 计在 Kernels 批）：全部 RC=0。oleans 只进池，不进主仓。

### 5.5 `R100` 在 index-level diff 上不可表达（内容零改动改用 blob 证明）

`git mv` 后旧路径要放 shim，`git add -A` 会把旧路径记成 `M`（全文→2 行）而不是 `R`：git 的 rename
检测只对“删除+新增”配对，旧路径没有删除。故 `git diff --cached -M --name-status` 实得：

```
58 A   （新路径，全文）
58 M   （旧路径，2 行 shim）—— 全部是 shim，无正文
 8 R100 + 1 R088（legacy 纯搬移 + Wt0 合并）
 1 D   （legacy/Kepler/NliWt0LogKit.lean，已并入 Wt0）
```

“内容零改动”用**更强**的口径证明：58/58 新路径 blob SHA 与 HEAD 旧路径 blob SHA **全等**
（§6.1），8/8 legacy 同。P5-a 删 shim 后，`git show -M` 会自然给出 R100。

### 5.6 `Kepler.Final` 闭包基线口径（避免与 pq 头 9,164 对错）

主仓 `8932b517` 下有 **221 个 gitignored** `lean/Kepler/Text/TaylorSecond/W1DC_*_zero_*.lean`
（`git status --ignored` 的 `!!` 项），它们只在主仓物理存在，fresh worktree 检出不到。
所以 9164（主仓）与 8931（同 commit 的 pristine worktree）不同。本车道前后对比**同树同法**：
pristine worktree `8931 → 本工作树 8965`（§8）。

## 6. 内容零改动证据（机械）

### 6.1 blob 同一性（58 + 8 全等）

```
in-tree pairs identical blob: 58/58  mismatches=0
legacy renames identical blob: 8/8  mismatches=0
```

（对每个 pair 比较 `git rev-parse HEAD:lean/<old>` 与 `git rev-parse :lean/<new>`。）

### 6.2 Wt0 合并逐行验证

```
Wt0: corner body (lines 3..449) verbatim=True at Wt0 line 6
     logkit body (lines 3..56)  verbatim=True at Wt0 line 454
Wt0 lines=507; expected = 5 header + 447 + 1 blank + 54 = 507
```

### 6.3 改动面精确等于工单（无越界）

```
M count 58 expected 58 diff: []
A count 58 expected 58 diff: []
R count  9 expected  9 missing: [] extra: []
D count  1 expected  1 diff: []
scope: only lean/ paths touched; docs/ untouched
Core touched: []
Gamma4Deriv/TextCapstone touched: []
generated (NliKit/BoxTreeS*, Interval/Cases, TaylorSecond/W1DC_) touched: []
```

## 7. patch.diff

- 路径：`~/c17_backup/lane_snapshots/nli-p2-move-w1/patch.diff`（6,237,672 B）
- 生成：`cd /tmp/nli-p2-move-w1 && git add -A && git diff --cached -M > …/patch.diff`
- **apply 验证（双检）**：
  - `git -C /tmp/nli-p2-baseline apply --check …/patch.diff` → 无输出、RC=0；
  - 实际 apply 到 pristine `8932b517` 工作树后 `git add -A && git write-tree`
    = `7622889f90478cc7adaa21c670000db3206c7571`，与本车道 index tree **SHA 全等**。
- diff 形状：`126 files changed, 47865 insertions(+), 47747 deletions(-)`
  （= 58 新文件全文 + 58 旧文件→shim + legacy 9 R/add + 1 D；差值 118 = 116 shim 行 + Wt0 头部 2 行）。

## 8. 静态闸与闭包（同树同法，pristine worktree vs 本工作树）

| 项 | 基线（`/tmp/nli-p2-baseline` @8932b517） | 本工作树 | 判定 |
|---|---:|---:|---|
| `check_acceptance_targets.py` default 闭包（`Kepler.TextCapstone`） | **885** | **885** | 不变 ✓ |
| 同上 `Kepler.Final` 闭包 | **8931** | **8965** | **+34**，零丢失 ✓ |
| `check_acceptance_targets.py` 结论 | PASS | **PASS（0 FAIL）** | ✓ |
| `sorry_census.py --check --no-tsv` | — | **CHECK PASS** | ✓ |
| `repo-token (非 comment)` | — | **43421**（pin 43421） | ✓ |
| `cone-token` | — | **498**（pin 498） | ✓ |
| `cone-decl` / `asm-decl(Assembly)` | — | **496 / 53** | 工单口径 496 ✓ |
| `map SORRIED` | — | **48**（stale 豁免 0，清单侧允许项 5） | ✓ |
| `LP-debt` | — | 42889 | 未动 ✓ |

`+34` 的构成（`closure_diff.py` 机械差集）：新增可达模块恰为 34 个 = 落在 Final 锥内的那部分
被搬模块（旧路径仍在锥内、新路径新入锥）；`in A not B: （空）`。**未入锥的 24 个**（FhbEtaCurve、
FhbG3posCurve、NliQitnpea12ArctanSeries、BernsteinLeaf0011、BoxTree、Ox3q1h×15、Ztg×3）
本来就不在 Final 闭包，故不计数。

## 9. `#print axioms` 探针（池内 olean，4.32，全部 RC=0）

```
Kepler.NliBanks18.nb18_bank                    [propext, Classical.choice, Quot.sound]
Kepler.NliBanks27.bank_wt2A                    [propext, Classical.choice, Quot.sound]
Kepler.NliBanks3.nliRestQITNPEA1_2_2           [propext, Classical.choice, Quot.sound]
Kepler.Assembly.nliCell3CIHTIUM                [propext, Classical.choice, Quot.sound]
Kepler.Assembly.nliTskGXSA                     [propext, Classical.choice, Quot.sound]
Kepler.Assembly.nliRestJSPEVYT                 [propext, Classical.choice, Quot.sound]
Kepler.NliBanks21.bank_QZECFICwt1_of_core      [propext, Classical.choice, Quot.sound]
```

原样输出（探针文件 import **新路径**模块 / `Kepler.Assembly`）：

```
'Kepler.NliBanks18.nb18_bank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks27.bank_wt2A' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks3.nliRestQITNPEA1_2_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliCell3CIHTIUM' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliTskGXSA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliRestJSPEVYT' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks21.bank_QZECFICwt1_of_core' depends on axioms: [propext, Classical.choice, Quot.sound]
```

含开放 sorry 的三条（只验证**能编译 + 类型正确**，不要求标准三）：

```
Kepler.Assembly.nliCell3Bank : Kepler.Text.cell3_bank
Kepler.Assembly.nliTskBank : Kepler.Text.tsk_bank
Kepler.Assembly.nliPackNonlinearNonOx3q1h : Kepler.Text.pack_nonlinear_non_ox3q1h
```

## 10. 未做 / 交给后续阶段

1. **`NliBanks21` 未搬**（P5-b）：仍在 `lean/Kepler/NliBanks21.lean`，其 4 条 import 走 shim；
   已重编 PASS，227 条 W1DC 边零改动。
2. **被搬模块内部 import 未切新路径**（工单 §4）：P5 再做；现在全部走 shim，FQN/可见性等价。
3. **`PackingAuto21/Part01.lean` 的 91 个 `bank_*` 语句定义未动**（未在改动面内，§6.3 已证）。
4. **`docs/` 未改**（AGENTS §6.1 三层清单由编排者统一同步）。
5. **池保留**：`/tmp/nli-p2-pool`（7.7 GB + 本车道新增 oleans）留给编排者复核；
   未向主仓拷任何 olean。
6. **未 commit / 未 push / 未 reset**；主仓 tracked 文件零改动（`git -C 主仓 status --short` 仍空）。

## 11. 复算入口

```bash
WT=/tmp/nli-p2-move-w1
# 1) 搬移清单与行数
awk -F'\t' 'NR>1' $WT/../nli-p2-move-w1-work/map.tsv | wc -l        # 58
# 2) 旧路径仍是 2 行 shim、新路径存在
head -2 $WT/lean/Kepler/NliBanks18.lean
wc -l $WT/lean/Kepler/NliBanks18.lean $WT/lean/Kepler/Nli/Banks/Cell3/NliBanks18.lean
# 3) blob 全等（内容零改动）
python3 -I /tmp/nli-p2-move-w1-work/verify_blobs.py                # 58/58 + 8/8
# 4) 改动面精确
python3 -I /tmp/nli-p2-move-w1-work/verify_scope.py
# 5) 静态闸（工作树内）
cd $WT && python3 -I scripts/check_acceptance_targets.py | tail -2  # 885 / 8965 PASS
cd $WT && python3 -I scripts/sorry_census.py --check --no-tsv | tail -2   # CHECK PASS
# 6) patch
cd /tmp/nli-p2-baseline && git apply --check ~/c17_backup/lane_snapshots/nli-p2-move-w1/patch.diff
```

> 注：`/tmp/nli-p2-baseline` 是本车道为 baseline 对照建的同 commit 工作树（复核后可
> `git worktree remove /tmp/nli-p2-baseline`）。`/tmp/nli-p2-move-w1-work/` 是辅助脚本与日志目录
> （不在任何 git 树内）。
