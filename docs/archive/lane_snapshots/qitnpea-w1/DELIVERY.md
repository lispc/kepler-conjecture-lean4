# DELIVERY — qitnpea-w1：`nliRestQITNPEA4003532128a` 纯代数真证

- 车道：qitnpea-w1（单车道，2026-11-15）
- 基线：`2970647ca6e9aa91175c9d51b6a85f1f8919c0e2`（detached worktree `/tmp/qitnpea-w1`）
- 目标：`lean/Kepler/Assembly.lean:1394`
  `theorem nliRestQITNPEA4003532128a : bank_QITNPEA4003532128a := sorry`
- 结论：**真证完成（MATH，零农场、零证书）**。新模块单文件直编 `RC=0 / 0 error / 0 warning`；
  `#print axioms Kepler.NliQitnpea.nliRestQITNPEA4003532128a_proved`
  = **`[propext, Classical.choice, Quot.sound]`**（标准三）。
- **未 commit / 未 push**（按工单）；主仓 tracked 文件零改动（`git apply --check` 已 PASS，未 apply）。

## 交付物（均在 `~/c17_backup/lane_snapshots/qitnpea-w1/`）

| 文件 | 内容 | 校验 |
|---|---|---|
| `patch.diff` | `Assembly.lean` +1 import +1 body（−`sorry`）；新增 `Kepler/Text/NliQitnpea.lean` | md5 `c29dbc52b072a9efd8316cbcc82f5856`；`+145/−1`；a/b 双侧 `lean/...` |
| `NliQitnpea.lean` | 新模块全文（142 行，证明本体 142 行内） | md5 `ae963ad009224309f72299ed8864b1a4` |
| `Evidence.md` | 编译/axioms/数值/证明链/纪律核查/哈希 | — |
| `STATUS.md` | 阶段日志与状态 | — |
| `logs/` | `compile_nliqitnpea.log`（`LEAN_RC=0`）、`probe_ax.log`、`qit4003.out`、`explore_bound.py` | — |
| `probe/ProbeQitnpeaAxioms.lean` |  axioms 探针（import 新模块 olean） | — |
| `b/` | 起点落盘：bank 定义 / Assembly 债点 / PICKS PICK-2 / NLI_MAP 行 / qit4003.py / SphereKit / hminus 定义与 `mi_hminus_prop` / NliBanks3 kit | — |

## patch 内容（逐字）

```diff
@@ import 段（PackingAuto22PackIneqA 之后）
+import Kepler.Text.NliQitnpea  -- nliRestQITNPEA4003532128a 纯代数真证（qitnpea-w1）

@@ 债点
-theorem nliRestQITNPEA4003532128a : bank_QITNPEA4003532128a := sorry
+theorem nliRestQITNPEA4003532128a : bank_QITNPEA4003532128a :=
+  Kepler.NliQitnpea.nliRestQITNPEA4003532128a_proved
```

- **陈述逐字未动**（只换 body）；无 `set_option`/`open` 改动。
- 新模块内容：`import Kepler.Text.PackingAuto21` + `import Kepler.NliBanks3`，namespace
  `Kepler.NliQitnpea`，主定理 `nliRestQITNPEA4003532128a_proved : bank_QITNPEA4003532128a`。

## 证明摘要（为什么能过）

`y3=y4=y5=√2` 被盒夹死 ⇒ `x3=x4=x5=2`（`xi=yi²`），于是
`delta4Y = x1(x2+x6−x1)`、`deltaY = (x2x6)(8−x1) − 2(x1−(x2+x6))²`。
分支 `δ<0` / `25<δ4` 直接给出；余下用 `δ4≤25` ⇔ `t(8−u) ≤ 25`（`u=8−x1`, `t=x2+x6−x1`）
+ `x2,x6≥4`（`x2x6 ≥ 4(t+u)−16`）+ `x2+x6≥8`（`u≤t`）把 `δ` 压到凹二次
`g(u,t)=16u−4u²+4tu−2t²`，弦线 `T(u)=3.558+0.587(u−0.97325936)` 给出 `t≤T`，
`g` 关于 t 凹 ⇒ `δ ≥ g(u,T(u))`；`g(u,T(u))` 关于 u 凹且端点 0.31591…/13.9002…，
故全程 `>0.14`（端点余量 0.1759）。细节与实测见 `Evidence.md`。
**注意**：证明其实不需要 `δ≥0` 假设——`{δ4≤25}` 全区域都满足 `δ ≥ 0.3159`，比 PICKS 预估更强。

## 编排者验收步骤（本车道不跑）

1. `git apply --check` / `git apply` 前先 `head -5 patch.diff` 复核 a/b 双侧路径（已验证正常）；
   新文件先 `git add -N`。主仓 `git status --porcelain` 应只有 `lean/Kepler/Assembly.lean`
   （M）与 `lean/Kepler/Text/NliQitnpea.lean`（A/N）。
2. 闸建议调用（**rule 1 需要 LANE_FILES**，路径为 lean/ 相对）：
   ```
   cd lean
   LANE_FILES=Kepler/Assembly.lean,Kepler/Text/NliQitnpea.lean \
     bash scripts/auto_gate.sh Kepler/Text/NliQitnpea.lean \
       Kepler.NliQitnpea.nliRestQITNPEA4003532128a_proved
   ```
   - 闸的 rule 5 取 `$FILE` 首个 `^namespace`（本文件 = `Kepler.NliQitnpea`），THM 用
     `nliRestQITNPEA4003532128a_proved`；两处已验证对得上。
   - 闸的 rule 2/3：本文件零 `sorry` 删除（新文件），header 里的 `sorry` 字样位于 `/-…-/`
     块注释内（`$wcmt` 已滤，非代码行）；零 `admit/native_decide`。
   - roots 步按 §4 永久禁用（工单口径：模块 build 步 + 岛协议 + 编排者亲跑 axioms）。
3. Assembly 岛协议：standalone `lean -o`（**不跑 lake build**）+ `LEAN_PATH` 探针 +
   与基线根面比对 + olean 回灌。
4. 编排者**亲跑** `#print axioms Kepler.Assembly.nliRestQITNPEA4003532128a` → 期望标准三；
   根面 `#print axioms Kepler.the_kepler_conjecture_e2e` 复核（585 native 不变，锥内 sorry −1）。
5. pq §1（在飞→清）与 §8 记一笔；一个落库一笔 commit。

## 剩余风险

1. **Assembly 就地类型检查未跑**（工单禁直编）。缓解：olexan 探针 `#check` 确认项类型恰为
   `Kepler.Text.bank_QITNPEA4003532128a`（= Assembly 目标陈述同 def），且新模块 import 闭包与
   Assembly 无环；预期 `lake build`/岛协议一次通过。这是本交付唯一的装配面风险。
2. **数值常数依赖**：证明用 `sq_le_hplus` 的 `7.02674064`、`sq_ge_hminus` 的 `6.0650528`
   （经 `NliHminus.hminus_ge_12313664`）与弦线常数 `3.558 / 0.587 / 0.97325936 / 1.9349472`。
   这些是已证引理/字面量，若上游常数或 `hminus` 包络将来收紧/改动需重跑本证明（不静默漂移）。
3. `nlinarith` 在本版 Mathlib（v4.32.2，固定 rev）上已验证可复现（两次编译同一结果，零警告）；
   若升级 Mathlib 可能出现 tactic 行为漂移，属常规重验面。
4. `set_option maxHeartbeats 4000000` 仅本模块生效；单文件峰值墙钟 35 s，无并发压力。
5. 新模块 import 了 `Kepler.NliBanks3`（Assembly 本就 import 它），构建面只增一个新模块。
