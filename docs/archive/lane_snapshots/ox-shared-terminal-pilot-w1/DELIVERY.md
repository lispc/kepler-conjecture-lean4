# DELIVERY — `ox-shared-terminal-pilot-w1`

> Lane 2026-12-05 (dispatch: validate S-1 of `ox-shared-terminal-parity-w1`'s
> CARD-CONDITIONAL on 2 real `n1_i30` leaves). Work dir
> `/tmp/ox-shared-terminal-pilot-w1/`; snapshot
> `~/c17_backup/lane_snapshots/ox-shared-terminal-pilot-w1/` (SHA256SUMS, 0 symlink).
> Baseline HEAD **`1699719a5`** (`Docs: shared-shape terminal parity card = CARD-CONDITIONAL`).
> Lean **4.32.2** (main pool `.lake`, default `lean/lean-toolchain`). Single `lean`,
> `nice -n 19`; no `lake build` / `auto_gate.sh` / map instruments; no agent timeout.
> **Main-repo tracked files: zero changes** (`git status --porcelain` empty).
> **No `Nli.lean` change, no SORRIED change, no fleet run, no 660-leaf claim.**

## §0 判词：**PILOT-OK**

**S-1 可解**：新增 `Kepler.Text.TaylorCert.QitnpeaTermX`（`QitnpeaTermSoundX.lean`，
257 行）给出

* `sStepOf_exists_of_evalStepX` — dim-6 `sStepOf` 在 `evalStep` 成功时成功
  （tags `≤6`/`10`/`11`，无 `s1TagOK`）；
* `semTraceX` — `QitnpeaTerm.semTrace` 的 WithX 版：`nliCheckTraceWith` →
  `nliCheckTraceWithX`、`nliRuleWith` → `nliRuleWithX`；tag `11` 走同一
  `sStepOf`/`stdStep` 路径（`stdStep_sound_atanW`）；不要求
  `pCheckTerm_sound` 的 `hvocab`；
* `pCheckFuseTPS_pos` — **shared-shape 语义终端**：`pCheckFuseTPS` 通过
  （经 `pCheckFuseTPS_nliCheck` 得 `nliCheckWithX` + root `dSlackOk`）+
  shape fold `FoldPS fStepPS pshapes [] = some (ff :: fs)` ⇒ `∀ x ∈ box, 0 < ff x`。
  **不使用 `Fold (sStepX …)`**（无 `hfold sStepX`）；声明 hints 本身充当数据。

三条定理 `#print axioms` = **标准三**（`logs/extension.out`），零 `sorry`。

**两叶均以 shared 终端证 `0 < ff x`**：

| 叶 | 表示 | 节点 | tag-11 | shape fold（一次性） | per-leaf 墙钟（leaf+term 模块） | 结论 |
|---|---|---|---:|---|---:|---|
| 1261 | pilot（固定 SHIFT_NEG；签名 `ppllllppplllll`） | 449 | 13 | `Shape1261` 13.81 s / 6.11 GB | 14.15 + 4.05 = **18.20 s** | `L1261_pos : ∀ x ∈ L1261_ctx.D, 0 < Shape1261.f448 x`（标准三） |
| 189 | auto（逐排列 min atan 宽度；签名 `llpppplllppppp`） | 429 | 13 | `Shape189` 11.85 s / 6.13 GB | 13.84 + 4.12 = **17.96 s** | `L189_pos : ∀ x ∈ L189_ctx.D, 0 < Shape189.f428 x`（标准三） |

负控（tag-11 tamper）**按预期失败**：把叶 1261 的 13 个 tag-11 之一降为 tag-10
⇒ `pCheckFuseTPS … certBad = false`（`NegControl1261.pcheck_bad`，标准三）——
证明 pass 依赖 tag-11 的宽 atan 语义，checker 不是忽略这些节点。

**成本分解（本车道实测，`/usr/bin/time -l`，全部 `logs/`）**：

| 项 | 1261 (449n) | 189 (429n) | 备注 |
|---|---:|---:|---|
| import-only base（Data 模块） | 4.55 s / 5.81 GB | 4.48 s / 5.81 GB | 池 olean 装载 + 数据定义 |
| `pCheckFuseTPS` decide **marginal** | **9.14 s** / 7.70 GB | **8.63 s** / 7.61 GB | 单次 `decide +kernel`，整叶 |
| per-leaf `Shape` decide（449/429 节点） | ≤0.5 s（噪声内） | — | `ProbeShape1261` 4.25 s ≤ base 量级 |
| `vocab`+`no89` decide | ≤0.1 s | ≤0.1 s | 列表扫描 |
| `semTraceX` + 终端 **marginal** | **0.08 s** / 5.73 GB | 0.15 s / 5.73 GB | `Term` 4.05/4.12 s vs BaseTerm 3.97 s |
| **per-leaf marginal（leaf+term − base）** | **10.32 s** | **10.08 s** | pcheck 主导 |

与 parity card 3× 预算（`PARITY-CARD.md` §0 D5：660 叶 3× 线 = **8.698 s/叶**
不含生成 / 6.826 s 含生成；HOL 3.782 s/叶）对照：

* 每叶 **10.32 s = 3× 线的 1.19×**（不含生成；含生成口径 10.32/6.826 = 1.51×）；
* 对象投影 660×10.32 s = 6,811 s = **3.56× HOL**（不含生成）；按卡片口径
  加生成 1,236 s ⇒ 8,047 s = **4.21× HOL**；**D5 仍 OVER-BAND**（需用户明批），
  但缺口不再在语义终端：旧 packed 路线 52.15 s/叶（18×）、exact 264.25 s/叶（91×），
  本路线语义终端只要 **0.08–0.15 s/叶**，成本全部落在 `pCheckFuseTPS` 的
  算术/节点数（与卡片的"算术后端根因"判断一致）。

## §1 交付文件（`patch.diff`，纯新增 8 文件，相对 `1699719a5`）

| 文件 | 行 | 内容 | `#print axioms` |
|---|---:|---|---|
| `lean/Kepler/Text/TaylorCert/QitnpeaTermSoundX.lean` | 257 | `sStepOf_exists_of_evalStepX` / `semTraceX` / `pCheckFuseTPS_pos` | 标准三（3 条） |
| `lean/Kepler/Text/OxN1I30X/Shape1261.lean` | 938 | `f0..f448` / `ps0..ps448` / `pshapes` / `hposB` / `hpos` / `hfoldPS`(`rfl`) | 无定理声明（defs） |
| `lean/Kepler/Text/OxN1I30X/Leaf1261.lean` | 137 | 叶数据 + `pcheck`/`vocab`/`no89`/`shape` | `[propext]` ×4 |
| `lean/Kepler/Text/OxN1I30X/Term1261.lean` | 22 | `L1261_pos` | 标准三 |
| `lean/Kepler/Text/OxN1I30X/Shape189.lean` | 898 | auto 签名 shape（`f0..f428` / `pshapes` / `hfoldPS` `rfl`） | 无定理声明（defs） |
| `lean/Kepler/Text/OxN1I30X/Leaf189.lean` | 135 | 叶数据 + `pcheck`/`vocab`/`no89`/`shape` | `[propext]` ×4 |
| `lean/Kepler/Text/OxN1I30X/Term189.lean` | 22 | `L189_pos` | 标准三 |
| `lean/Kepler/Text/OxN1I30X/NegControl1261.lean` | 28 | `pcheck_bad`（tag-11 → tag-10） | `[propext]` |

`git apply --check patch.diff` 在 `1699719a5` **PASS**；车道运行期间编排者推进 HEAD 到
`6a86cc384`（docs-only），在该 HEAD 复核仍 **PASS**（纯新增，无冲突）。Shape/Leaf 模块是
`gen/emit_x.py` 的确定性产物（跟 `gen/leaf_module.py` 同一 kit/生成器；叶 1261 的
节点表与 `PilotPacked1261.lean` **逐字节一致**）。

## §2 路线细节

1. **语义步**：`sStepOf`（dim 6）已覆盖 tags `0–6`/`10`/`11` 与 tag-7
   三常量；`semTraceX` 只在节点检查上换成 `nliRuleWithX`，非 7 节点从
   `s1TagOKX` 去 `8`/`9` 得 `nd.op ≤ 6 ∨ = 10 ∨ = 11`，再走
   `stdStep_sound_atanW`。`hno89` 是 449/429 节点上的**可判定事实**
   （`decide +kernel`），不是信任假设。
2. **终端 margin**：`pCheckFuseTPS_nliCheck` 给 `dSlackOk cert.wq root.toJet`；
   `semTraceX` 给 root `S1Encl`；`S1Encl.jetEqN` + `slack_of_checkN` 得
   `0 < slackN`，`pos_of_slackN_margin`（m = 0）得正性；最后用
   `FoldPS` 的 eq 与 shape 模块的 `hfoldPS` 对齐 root 函数。
   **不需要 `wfP`、不需要 `pCheckTerm` 的 margin、也不需要 `Fold sStepX`。**
3. **shape fold 每 shape 一次**：`Shape1261.hfoldPS` / `Shape189.hfoldPS` 都是
   `rfl`（一个独立定理常数）；per-leaf 只做 `pCheckFuseTPS` + `semTraceX` 应用，
   `Term` 模块边际 ≈0.1 s。
4. **两个 shape 是真实的**（S-3 前提）：pilot 签名 `ppllllppplllll`（449 节点）
   与 auto 签名 `llpppplllppppp`（429 节点）不同；`hshape` 每叶一次
   `decide +kernel`（≤0.5 s）。

## §3 复测点回填（`PARITY-CARD.md` §4）

1. **每叶真实墙钟**：见 §0 表（`pCheckFuseTPS` 与 `term` 分开计时；`Shape`
   单独 4.25 s ≈ base，即 ≤0.5 s marginal）。目标 ≤8.70 s：**未达 1.19×**
   （但这是 D5，不是 S-1；见 §0）。
2. **`hshape`/`hfoldPS` 分解**：`Shape` decide ≤0.5 s/叶（449 节点；卡片 EST
   "显著"被实测否证）；`hfoldPS` `rfl` 在 shape 模块编译期一次（449 节点形状
   13.81 s，429 节点 11.85 s）。
3. **tag-11 决策**：`semTraceX` 路线落地（257 行，标准三），负控失败如预期。
4. **olean**：extension **435,200 B**；`Shape1261` 2,644,272 B / `Shape189`
   2,530,368 B；`Leaf1261` 2,225,088 B / `Leaf189` 2,316,192 B；`Term1261`
   10,896 B / `Term189` 10,864 B；`NegControl1261` 26,952 B。
   D4 的共享 shape 形态据此可收窄：每叶 ≈2.2–2.3 MB olean（不含 shape），
   660 叶 ≈1.47–1.53 GB + shape 份额（每 shape ≈2.5–2.6 MB）。
5. **桥 `sRoot.f = FnI30`**：**未做**（本 pilot 只证 `0 < ff`；桥仍是后续车道）。
6. **叶数**：660 不变；本 pilot 只碰 2 叶。

## §4 纪律与信任

- 新增 8 文件 declaration 级 0 `axiom`/`sorry`/`admit`/`native_decide`
  （`grep` 0 命中；`#print axioms` 全标准三/`[propext]`）。
- 单 lean（`pgrep -x lean` 逐次核对；期间另一车道 1 个 lean 在飞，未超 3 槽）；
  峰值 RSS 7.84 GB（leaf1261）；pressure 1。
- 主仓 tracked 零改动；未改 `Kepler/OxIsland` 已落库文件；未动
  certtm / TM3 / Mono\* / D / 585；`Nli.lean`/SORRIED 无变化。
- **未声称任何债务闭合**；本路线尚未接 `sRoot.f = FnI30`，不构成
  `nliOx3q1h_n1_i30` 的证明。

## §5 快照

`~/c17_backup/lane_snapshots/ox-shared-terminal-pilot-w1/`：
`DELIVERY.md`、`Evidence.md`、`ERRATA.md`、`patch.diff`、`SHA256SUMS`（0 symlink）、
`logs/`（全部原始编译输出与 `/usr/bin/time -l`）、`lean/`（8 个交付模块 +
`Data/Base/Probe/Summary` 仪器模块）、`gen/`（`emit_x.py` + 上游 `leaf_module.py`/
`cover_proto.py`）、`probe/`（只读 kit 副本，与 n1_i30 快照逐字相同）。
