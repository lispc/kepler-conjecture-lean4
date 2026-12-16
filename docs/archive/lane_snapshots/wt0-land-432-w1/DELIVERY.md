# DELIVERY — `wt0-land-432-w1`（wt0 bank 4.32 landing）

车道 `/tmp/wt0-land-432-w1`；快照 `~/c17_backup/lane_snapshots/wt0-land-432-w1/`。
工具链 **Lean 4.32.2**；island `lean -o`，串行 ≤1 Lean，`nice -n 19`，
`guard_wait`，无 `exec`。主仓 tracked **零改动**（`git status --porcelain` 空），
`.lake-432` **零写**。用户明批「4.32 landing lane：发」。

## 0. 判词 — **DONE**

| 验收 | 结果 |
|---|---|
| 目标 `nliCell3QZECFICwt0` | **标准三、零 `sorryAx`**（`'Kepler.Assembly.nliCell3QZECFICwt0' depends on axioms: [propext, Classical.choice, Quot.sound]`，gate 与真实模块内双证） |
| 57 新模块 | 57/57 RC=0、`error` 0；36 条公共输出 `#print axioms` 全标准三、0 `sorryAx` |
| 根面 `Kepler.the_kepler_conjecture_e2e` | **589 名称，落地前后 `#print axioms` 输出逐字节同**（sha256 两侧相同）：585 native + 标准三 + `sorryAx` |
| `patch.diff` | 12,883,399 B / 58 文件（57 new + `Nli.lean`），基于 HEAD `101c46ca`；`git apply --check` PASS |
| 陈述/定义 | **零改动**（`bank_QZECFICwt0` 与全部 57 模块的声明文本未动；`Nli.lean` 只 import + 证明项 + 该条 docstring 注释） |
| SORRIED | `:= sorry` 声明 51→50（−1）；仪器口径见 GATE §6（**47→46**，非任务书 48→47，见 §6 ERRATA） |

## 1. 交付物（快照）

```
~/c17_backup/lane_snapshots/wt0-land-432-w1/
  LANDING_MAP.md         # Phase 0（57 模块/路径/import 映射/4.32 策略/GO）
  DELIVERY.md            # 本文
  GATE.md                # 全部验收证据（gate/audit/根面/成本/恢复事件）
  patch.diff             # 落库 patch（a/lean/... b/lean/...）
  lean/Kepler/Text/TaylorSecond/Wt0W/*.lean   # 57 目标文件（即 patch 内容）
  lean/Kepler/Nli/Assembly/Nli.lean           # 落地后 Nli.lean（含两处改动）
  lean/gate/*.lean                            # Gate / Audit / 根面 / 回归探针
  scripts/assemble.py, edit_nli.py, make_patch.sh, build432.sh,
  scripts/build_loop.sh, env432.sh, post_build.sh, probes.sh,
  scripts/land_gate.sh, axiom_compare.py, summarize.py, sync_snapshot.sh
  logs/                  # 逐模块 .out/.time、loop_main.out、timings.txt、
                         # postbuild_*、probes_*、cost_table.md
  SHA256SUMS
```

`patch.diff` sha256 `5232f4e125f6b3063a25b769c86af590afa969ac71256923c2c24ea3ecefaab1`。

## 2. 落库内容

- **57 个新模块** → `lean/Kepler/Text/TaylorSecond/Wt0W/`（module 名
  `Kepler.Text.TaylorSecond.Wt0W.<Base>`；**namespace/FQN 全部不变**）。
  3 kit（`Wt0HOL2Kit` / `Wt0RoundKit` / `Wt0JetKit`）+ 9 base
  （`Wt0MatanData`/`GenericSound`/`Wt0MatanNegSound`/`Wt0MatanSound`/
  `AlignKit`/`AlignKit2`/`Wt0Instance`/`Wt0AlignP`/`CellShare8`）+ 41 cell
  （cell0 4+1、cell1 4+1、cell2 3+1、cell3 3+1、cell4 4+1、cell5 5+1、
  cell6 2+1、cell7 8+1）+ 4 bank（`BankCell0_432`/`NliWt0Bridge`/
  `Wt0SibCover`/`BankWt0W`）。12.74 MB / 123,751 行。
  逐文件表见 `LANDING_MAP.md` §2。**除 `import` 行外逐字节等于源**
  （组装后 `diff` 非 import 行 = 0，已复核 57/57）。
- **import 重写**（仅此行）：flat `Cell*`/`Wt0*`/`AlignKit*`/`GenericSound` →
  `Kepler.Text.TaylorSecond.Wt0W.*`；`Kepler.NliBanks18` →
  `Kepler.Nli.Banks.Cell3.NliBanks18`；`Kepler.Text.TaylorSecond.Wt0{Jet,Round,HOL2}Kit`
  → `Wt0W.*`。映射表 `LANDING_MAP.md` §3。
- **`Nli.lean` 两处**（+ 该条 docstring 注释刷新）：
  1. `+ import Kepler.Text.TaylorSecond.Wt0W.BankWt0W`（W1DCAssemblyFinal 行后，
     带 3 行注释）；
  2. `theorem nliCell3QZECFICwt0 : bank_QZECFICwt0 := sorry` →
     `:= Kepler.Text.TaylorSecond.Wt0Sib7.nliCell3QZECFICwt0_uncond`
     （**陈述逐字不变**）；
  3. docstring 的「资产状态：deferred-compute」改为「真证（wt0-land-432-w1）」
     （**注释**，与 `nliCell3QZECFICwt0corner` 落库先例同型；如编排者要求可另开
     注释 commit 回退此 hunk）。
- **未落库**：`AuditW`/`Audit80`/`AuditCell13`/`AuditPhase12`/`Phase1Audit`/
  `Phase3Sample`/`CellP3*`/`DiagP3`/`Leaf`/`LeafF263`/`Probe*`/`TmpDef`/
  `CellShare`（旧版）/`BankCell0`/`BankCell0_436`（4.36 变体）——均为车道探针/
  审计/旧版，证据在源快照。

## 3. 4.32 依赖策略（复制式，0 symlink）

- merged pool `/tmp/wt0-land-432-w1/pool/` = `.lake-432/build/lib/lean/Kepler`
  **复制**（9,498 olean / 8.7 GB）+ 57 新 olean（269 MB）；
  `find pool -type l` = **0**；`.lake-432` 只读。
- `LEAN_PATH = pool : /tmp/wt0-jet-checker-w1/dep/{LeanSearchClient,Qq,aesop,
  batteries,importGraph,mathlib,plausible,proofwidgets}`；首个含 `Kepler/` 的
  entry（pool）独占解析，dep 目录无 `Kepler/` 顶层（PR-36/9）。
- 一致性实证：w-form 资产编译所用 olean 与 `.lake-432` 的
  `LeafKit`/`MatanC1`/`NliBanks18`/`PackingAuto21` **逐字节同**。
- 落地 gate 脚本 `scripts/land_gate.sh <repo-root>`：`git apply --check` →
  merged-copy pool（若缺）→ 基线根面 → `git apply` → 57 模块 → Nli/Assembly/
  Final（强制重编）→ Gate/Audit/根面探针 → `axiom_compare.py`。**默认不写
  `.lake-432`**；如编排者决定把新 olean 回灌 `.lake-432`，把 `POOL` 指向
  `.lake-432/build/lib/lean` 即可（该写入属编排者权限，本车道不做）。

## 4. 复用（不重造）

- 源：`wt0-wform-w1/src`（cell2/4/5/6/7 + base + bank）、`wt0-cells7-r1-w1`
  （cell1/cell3，9/9 逐字节同）、`wt0-matan-neg-w1`（cell0 的 Passes4/Glue，
  逐字节同；Passes1-3 与 `wt0-cell-80-w1` 逐字节同）、`wt0-jet-box-w1`/
  `wt0-jet-checker-w1`（3 kit）。未重发射任何证书。
- oleans：全部从源重编（module 名改变，复用旧 olean 会带来 module 名不一致
  风险）；编译成本见 GATE §7（3.08 h）。

## 5. 验收复现（编排者）

```
cd ~/repos/kepler-conjecture-lean4
bash ~/c17_backup/lane_snapshots/wt0-land-432-w1/scripts/land_gate.sh "$PWD"
```
（全量重编 ~3.5 h；若先复制本车道 `pool/` 的 57 新 olean + 3 岛 olean 到
`$POOL`，checkpoint 会跳过重编，约 ~10 min 只跑探针。oleans 未入快照：
269 MB + 岛，路径 `/tmp/wt0-land-432-w1/pool`。）

期望输出（原样）：
```
'Kepler.Assembly.nliCell3QZECFICwt0' depends on axioms: [propext, Classical.choice, Quot.sound]
ROOT-FACE: PASS   (589 = 585 native + 3 std + sorryAx)
```

## 6. ERRATA

1. **工单路径**：任务书写的 `lean/Kepler/Nli/Assembly/Nli.lean:140` 在 rebase
   后是 `:144`（HEAD `101c46ca`；`e29249b9` 时为 140）。patch 按 hunk 定位，
   不依赖行号。
2. **基线漂移（重要）**：任务书「SORRIED 48→47」基于 HEAD `e29249b9`。本车道
   运行期间 `d579b5ea`（RQWUDDU 4.32 真证）+ 3 笔 docs 落库，HEAD 变
   `101c46ca`，其 SORRIED 已是 47。本 patch 已 rebase 并**重跑全部验收**；
   按当前债基是 **SORRIED 47→46**（`:= sorry` 51→50）。根面名称集仍 589、
   逐字节同。
3. **`Nli.lean` 第三 hunk 是注释**（docstring 资产状态），非陈述改动；
   `bank_QZECFICwt0` 定义与 Theorem 类型逐字未变。
4. **w-form 快照 86 文件中的 29 个探针/审计不落库**：任务书列举的
   「R1」= `NliWt0Bridge.wt0_pc3_eq_f263`（落库），「MatanTab」= `CellShare8`
   的 `MatanTab`/`replaceMatan`（落库）。

## 7. 边界 / 后续

- NLI 4.36 迁移**不在本车道**（AGENTS：case-by-case）；本 patch 只保证 4.32
  验收。4.36 重验需另立车道（4.36 下 `PackingAuto21` 已拆 part 模块，FQN 不变）。
- 地图仪器按 §3 未跑；SORRIED 仪器数由编排者复测（GATE §6）。
- 新 olean 未入快照（体积）；如需，可从 `/tmp/wt0-land-432-w1/pool` 复制
  （0 symlink）。
