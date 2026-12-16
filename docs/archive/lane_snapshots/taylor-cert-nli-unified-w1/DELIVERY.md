# DELIVERY — taylor-cert-nli-unified-w1 (2026-12-02)

## 目标（本车道）

把 `NliKit`（per-cert tag-7 字面表，tags 0–6/10）与 `S1Ox`（tags
0–6/8/9/10/11，tag 7 固定 π）合成**最小统一 checker**：

- tag 7 → per-cert 字面表（任意常数 + 有理括号 + 成员见证）；
- tags 0–6/8/9/10/11 → 已有 `evalStep`（tag 11 = `dAtanWide`，无侧条件）；
- 证明 `nliCheckWithX_sound`；
- 6D toy 同时验证 tag 11 + 任意 tag-7，并跑负控；
- C549 / T11 旧 `nliCheck` 行为回归。

**不做** 42 条真实 Ox 债的语义桥（`ox-atan2-bridge-w1` 的范围）。

## 交付物

| 文件 | 行数 | 内容 |
|---|---:|---|
| `lean/Kepler/Text/TaylorCert/NliUnifiedX.lean` | 398 | 统一 rule/checker/`nliCheckWithX_sound`/root/ValidA 桥 |
| `lean/Kepler/Text/TaylorCert/NliUnifiedToy.lean` | 352 | 6D toy（tag 11 + π/1/2 两个字面）+ 4 条负控 |
| `lean/Kepler/Text/TaylorCert/NliUnifiedRegress.lean` | 63 | C549/T11 旧/新 checker 对照 |
| `patch.diff` | — | 3 个新文件，`a/lean/... b/lean/...`，`git apply --check` PASS |

全仓 tracked 零改动；`git apply --check` 通过（当前 checkout `46d957ac`，
即 `c14fe0001` 之上的 docs close commit；patch 仅新增文件，对两个 HEAD 都
可应用）。

## 定理名与 axioms

### 统一 checker（`NliUnifiedX.lean`，namespace `Kepler.Text.TaylorCert.NliKit`）

| 名字 | axioms |
|---|---|
| `Lit7`（structure：`tab`/`q`/`val`/`eq`/`mem`） | —（data） |
| `nliRuleWithX`（def：`if op=7 then lit7 nd else if s1TagOKX nd then evalStep ...`) | —（def） |
| `nliRuleWithX_s1ruleX`（非 tag-7 与 `s1ruleX` 逐字一致） | `[propext]` |
| `nliCheckNodeWithX` / `nliCheckTraceWithX` / `nliCheckWithX`（defs） | — |
| `nliCheckTraceWithX_sound`（fold 归纳，逐字复制 NliKit 形状） | `[propext, Classical.choice, Quot.sound]` |
| `nliCheckWithX_soundWith`（generic `hstep`） | `[propext, Classical.choice, Quot.sound]` |
| `litSJet`（任意常数的语义 jet） | —（def） |
| `sStepX`（tag 7 = `litSJet`；8/9 = `sStepMN`；其余 `stdStep`） | —（def） |
| `sStepX_sound`（hstep：tag 7 `s1encl_constReal`，tag 11 `s1encl_atanWide` via `s1step_std11`，8/9 `s1step_matan8/9`，其余 `s1step_std`） | `[propext, Classical.choice, Quot.sound]` |
| **`nliCheckWithX_sound`**（discharged；输入仅 `Lit7`） | `[propext, Classical.choice, Quot.sound]` |
| `nliRootEnclWithX` | `[propext, Classical.choice, Quot.sound]` |
| `nliValidAWithX` | `[propext, Classical.choice, Quot.sound]` |

### Toy（`NliUnifiedToy.lean`，namespace `Kepler.Text.TaylorCert.NliUnifiedToy`）

DAG（6 nodes，6D，box `[2,3] × [0,1]^5`，centre `(5/2,1/2,…,1/2)`）：

```
0 coord x0
1 tag 11 atan(x0)      -- |x0|>1，走 wide reciprocal 分支
2 tag 7  π     (a=0)
3 tag 7  1/2   (a=1)   -- 任意 per-cert 字面
4 tag 2  (1)+(2)
5 tag 2  (4)+(3)
```

| 名字 | 结果 | axioms |
|---|---|---|
| `toyCheck` | `nliCheckWithX L.tab nliCert = true`（kernel decide） | `[propext, Classical.choice, Quot.sound]` |
| `stepAgree` | `sStepX` 与 `evalStep` 节点级一致（`preX` 含 tag-7 字面形状） | `[propext, Classical.choice, Quot.sound]` |
| `toyFoldData` | `Fold (sStepX L cert ctx) nodes [] = some (r::rs)` 且 `.X` 列 = data fold | `[propext, Classical.choice, Quot.sound]` |
| `toyRootEncl` | `S1Encl ctx.D ctx.c ctx.wQ r.f root` | `[propext, Classical.choice, Quot.sound]` |
| `toyValid` / `toyValidExists` | `ValidA r.f (nliBox cert) (nliData cert root)`（`h_mem` 来自统一 S1 链，无 `r.J.e_mem`） | `[propext, Classical.choice, Quot.sound]` |

负控（全部 kernel decide）：

| 名字 | 输入 | 结果 | axioms |
|---|---|---|---|
| `neg11Rev` | tag-11 节点 hint 的 value 括号反转 | `false` | `[propext, Classical.choice, Quot.sound]` |
| `negLit7` | 错误的 per-cert tag-7 括号（`1/2`→`3/2`） | `false` | `[propext, Classical.choice, Quot.sound]` |
| `negNoTag11` | 旧 `nliCheck`（无 tag 11） | `false` | `[propext]` |
| `neg11Index` | tag-11 节点前向/越界 operand index | `false` | `[propext, Classical.choice, Quot.sound]` |

### 回归（`NliUnifiedRegress.lean`）

| 名字 | 陈述 | axioms |
|---|---|---|
| `c549Old` | `nliCheck NliC549.cert = true`（landed，restate） | `[propext]` |
| `c549X` | `nliCheckWithX (stdLit7) NliC549.cert = true`（kernel decide） | `[propext]` |
| `t11Old` | `nliCheckWith NliT11.t11Lit7 NliT11.nliCert = true`（landed，restate） | `[propext]` |
| `t11X` | `nliCheckWithX NliT11.t11Lit7 NliT11.nliCert = true`（kernel decide，149 nodes） | `[propext]` |

旧 checker 的 `NliC549.nliCheckC549` / `NliT11.t11Check` 仍为 `[propext]`；
C549（tags 0–6/10/7）与 T11（tag 7 a=0/a=1）在新 checker 下仍接受。本车道
未修改 `NliKit.lean` / `S1Ox*.lean` / `NliC549.lean` / `NliT11.lean`。

## 编译（岛协议，无 `lake build`）

- 工具链：Lean 4.32.2（`.lake` 默认池）。
- 方式：`lean -o /tmp/.../out/Kepler/Text/TaylorCert/<Mod>.olean <src>.lean`，
  `LEAN_PATH=/tmp/taylor-cert-nli-unified-w1/out:<lake env LEAN_PATH>`；
  island pool 为池 olean 的**复制**（0 symlink），逐文件编译；同一时刻 ≤1 Lean。
- 实测（`/usr/bin/time -l`）：

| 文件 | RC | 墙钟 | 峰值 RSS |
|---|---:|---:|---:|
| `NliUnifiedX.lean` | 0 | 7.23 s | 5.76 GB |
| `NliUnifiedToy.lean` | 0 | 7.51 s | 5.90 GB |
| `NliUnifiedRegress.lean` | 0 | 75.02 s | 9.16 GB |

日志：`logs/core.out`、`logs/toy.out`、`logs/regress.out`（含 `#print axioms`）。

## 负控数量

4 条（`neg11Rev`、`negLit7`、`negNoTag11`、`neg11Index`）。

## 设计备注 / 与工单的差异

1. **operand guard 用 `s1KidsOKX` 而非 `s1KidsOK`**：两者在 tags 0–6/7/10
   上逐字相同；`s1KidsOKX` 额外正确处理 tag 9 的 arm-id `b` 与 tag 11 的
   未用 `b`。这使统一 checker 对 8/9/11 可用，且对 C549/T11 无行为差异
   （kernel 回归已证）。
2. **接受 tags 8/9**：`s1step_matan8`/`s1step_matan9` 已在库中真证，拒绝它们
   只会让规则严格弱于 `s1ruleX`；Ox 目标只需 tag 11 + tag 7。
3. **tag-7 表按节点（`NNode n`）索引**，不按 selector 索引；selector 语义
   （mm1/mm2 → π 比值等）属于 `ox-atan2-bridge-w1`。
4. `Lit7` 的 `eq`/`mem` 只用 `op = 7` 前提（非 7 节点表可为 `none`）。

## UNRESOLVED

- **未**把 42 条真实 Ox 债接到统一 checker（显式 out of scope）。
- Toy 未覆盖 tags 8/9（本车道不依赖；其 soundness 由 landed
  `s1step_matan8/9` 提供）。
- `nliValidAWithX` 的 `ValidA` 是语义 root `r.f` 的；与具体 Ox 叶函数的
  同一性仍是桥接车道的工作。
- 新 olean 尚未进入主池；由编排者按 §5 落库/入池。
