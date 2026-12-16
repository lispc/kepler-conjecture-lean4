# DELIVERY — `taylor-cert-pilot-w1`（TaylorCert Phase 1 · C549 单叶端到端集成）

> 车道 `taylor-cert-pilot-w1`（2026-12-02）。≤1 Lean（Lean 4.32.2，默认池 `.lake`）；
> 主仓 **tracked 零改动**（纯新增补丁，0 symlink）；不接 `Final` 闭包，不动根面。
> 工作目录 `/tmp/taylor-cert-pilot-w1/`；快照
> `~/c17_backup/lane_snapshots/taylor-cert-pilot-w1/`。
> 交付基准 HEAD（补丁生成时）：`89169768591358292ca975f90b29f6faa96c11c4`；
> 车道开工 HEAD `67412a9bd34a9cbfdcb6c9ff77795f1ace6c06fc`（期间主仓仅 docs 变更，
> Lean 源树未动）。

---

## §0 判词

1. **端到端跑通**：Variant A 证书（`AffineData`/`CertA`，检查器 `56311c8e9`）在 C549
   93 节点叶上**由 Lean 侧根 jet 构造**（不读生成器 JSONL），`ValidA`、`tmCheckA = true`、
   `tmCheckA_sound` 的 positivity 结论全部真证；最终定理与 `C549NLI0.leaf_pos` **同陈述**。
   公理面 = `[propext, Classical.choice, Quot.sound]`（14 条 `#print axioms` 全部如此或更少；
   **零 `sorryAx`**）。
2. **`e_mem` 可用（缺口 0）**：`C549NLI0` 没有把 `v_mem/g_mem/e_mem` 单独导出成定理，但它们
   是语义 fold 根 `SJet.J : HOL2JetN` 的字段。用已落库的 `c549Check : checkNLI6 … = true`
   + `hstepC` + `fold_sound`（`Sem.lean`）把语义根抽出来（`exists_dataRoot`），
   `r.J.v_mem / r.J.g_mem / r.J.e_mem` 即为定理；`ValidA.h_mem` 就是 `r.J.e_mem`
   经 `JetEqN`（`r.ok`）搬运。**没有新增语义义务**。
3. **数值对表 bit-identical**：Lean 侧 slack（`f_int.lo − (Σw|g| + err/2)`，`err` 为
   `dErr` 全双和）由内核判定等于 `C549NLI0` 头部的精确有理数
   `735089…5997 / 289480…0000`（`pilotSlack_eq`，`by decide +kernel`），其 float64
   = **0.25393418331904016**（Python `Fraction` 独立复核）。
4. **负控 6 条全部按预期**：中心移出箱 / `w` 过小 / `f_int` 端点反 / `H_int` 端点反 /
   伪造负 `f_int`（shape）→ `tmCheckA = false`；在叶的真实数据上把 `f_int` 改成
   `[-2,-1]` → `ValidA` 被 `pilot_leaf_pos`（真实值 > 0）拒绝（`forgedFint_notValid`）。
   **`H_int` "一致收窄"不在此列**：它会保持 `tmCheckA = true`、只被 `ValidA.h_mem` 拒绝；
   对 93 节点叶要证 `¬ValidA` 需要真实 `∂²f` 值域的非包含（不可在 pilot 预算内给出），
   该语义负控仍由落库 `Toy.lean` 的 `narrowHintA_notValid` 覆盖（见 §7 限制）。
5. **成本**（同工具链、同池、`/usr/bin/time -l`，单进程串行）：
   - 全模块（384 行，含数值对表与负控）：**22.39 s wall / 6.87 GB RSS / olean 321,624 B**；
   - 证书本体（P3：抽根 + `ValidA` + `tmCheckA` + 最终定理）：**8.78 s**（其中 import 基线
     4.47 s ⇒ 本体 ≈ **4.3 s**）；
   - 数值对表 `pilotSlack_eq`（内核 decide）：**+5.1 s**；`pilotSlack_data` +2.7 s、
     `pilot_slack_certified` +3.8 s（纯附加，可裁）；
   - 对照 C549 叶自身 fresh 编译（`c549-fleet-1983-w1` 日志）：9.35 s / 6.69 GB /
     olean 1,278,992 B。**证书路径本体与叶自身证明同量级，未引入新的成本级**；数值对表是
     一次性复核成本。
6. **范围与限制**：这是**单叶**集成与成本实测，不是 8,608/378 族铺开；`H_int` 紧度
   （`agg_ratio_H = 17.15`，差 1.32×）未在本车道改动；`pilotSlack`/`pilotSlack_data`
   的 5–6 s 内核/实例化成本可以按需裁掉（不属于证书路径的运行时义务）。

---

## §1 交付物

| 文件 | 内容 |
|---|---|
| `patch.diff` | 纯新增 1 文件 `lean/Kepler/Text/TaylorCert/PilotC549.lean`（384 行）；`git apply --check` PASS（HEAD `891697685`） |
| `src/PilotC549.lean` | 模块源码（与 patch 逐字节一致，sha256 `f71ddb44…ba0f7`） |
| `probes/P0..P4slack.lean` | 成本分解探针（按 §5 截断，均为可编译模块） |
| `probes/PilotC549Prof.lean` | 加 `set_option profiler true` 的同一模块（仅探针，不入交付 patch） |
| `logs/` | 全模块编译日志、8 个探针日志、profiler、C549 叶基线日志、`git apply --check`、Python 浮点复核 |
| `Evidence.md` | 命令 + 原始输出 + 证据表 |

## §2 模块内容（`Kepler.Text.TaylorCert.PilotC549`）

- `pilotBox : Box 6 := ⟨c549Lo, c549Hi⟩`；
- `pilotData r : AffineData 6`：`c := c549Cq`、`w := c549Wq`、`fint := r.X.v`、
  `gint := r.X.g`、`Hint := r.X.e`（满矩阵，`eL` 只读下三角；上三角为死字段，与
  `56311c8e9` 的 `Jet` 约定一致）；
- `dataFold`（不透明载体）/ `dataFold_eq`：`Fold (evalStep c549Cert) c549Cert.nodes []`；
- `exists_dataRoot`：数据 fold 成功、语义 fold 成功、语义根数据 = 数据根、`dSlackOk` 成立；
- `hint_toQI`、`pilotValid : ValidA r.f pilotBox (pilotData r)`；
- `pilotBox_check`、`pilotCenterOk`、`pilotWidthOk`、`pilotIntervalsOk`、
  `pilotCheck : tmCheckA (pilotCert r) = true`；
- `pilot_leaf_pos : ∀ x ∈ pilotBox.toSet, 0 < r.f x`（`tmCheckA_sound`）；
- `pilot_leaf_pos_sRoot` / `pilot_same_statement`：与 `C549NLI0.leaf_pos` 同陈述
  （`∀ x ∈ ctxC.D, 0 < (sRoot c549Cert ctxC sStepC).f x`）；
- 数值：`pilotSlack`、`pilotSlackRef`、`pilotSlack_eq`、`pilotSlack_data`、
  `pilot_slack_certified`；
- 负控：`badCenter_rejected`、`badWidth_rejected`、`badFint_rejected`、
  `badHint_rejected`、`forgedFintShape_rejected`、`forgedFint_notValid`。

## §3 `e_mem` 路线（回答工单第 1/2 问）

- `C549NLI0` 的公开结论是 `leaf_pos`（经 `checkNLI6_sound`）；`v_mem/g_mem/e_mem`
  不在文件里单独命名。
- 但 `checkNLI6_sound` 的内部正是 `fold_sound` + `SJet.J`；本车道把这段**在叶实例上重放**
  （`exists_dataRoot`，用公开的 `c549Check`/`hstepC`/`fold_sound`），得到
  `∃ r rs, Fold sStepC … = some (r :: rs)`，于是 `r.J.v_mem/g_mem/e_mem` 是定理。
- `ValidA.h_mem` 的证明 = `r.J.e_mem x hx i j hij` 经 `hint_toQI`（`eLN`/`eL` 在
  `j ≤ i` 上退化为 `e i j`）+ `r.ok.e` 搬运。**全箱**语义原样保留。
- 最小缺口：**0 行**（无缺字段、无新假设）。

## §4 数值对表

- `pilotSlack` 定义：`match dataFold with | some (root :: _) => root.v.lo.toQ − (dInfl c549Wq root).toQ | _ => 0`。
- `pilotSlack_eq : pilotSlack = 735089…5997 / 289480…0000`（`by decide +kernel`，
  内核判定，非 `native_decide`）。
- 该有理数的 float64 独立复核 = `0.25393418331904016`（`logs/python_float_check.txt`）。
- 口径：`dInfl = dSum2 + (1/2)·dErr`，`dErr = Σ_i Σ_j w_i w_j |eL i j|`（全双和；
  与下三角 `Σ_i w_i(w_i|e_ii| + 2Σ_{j<i}w_j|e_ij|)` 同值，`Sem.lean` 头部已注明）。
  **未出现字段/索引口径分歧**。
- 交叉对表（只审计、不消费）：生成器快照 `cert/c549_affinedata.json` 的 `slack` 字段，
  以及**用它自己的 `w/gint/Hint/fint` 字段重算**的 slack，均逐位等于同一有理数；
  `errq/2` 也与该 JSON 的 `errq_half` 逐位一致（`logs/json_crosscheck.txt`）。
  即 Lean 侧证书数据与生成器数据在标量 slack 上同值；逐字段机器比对未做
  （不必要——本证书不读 JSONL）。

## §5 成本实测（详细表见 `Evidence.md` §E3）

| 探针 | 内容 | wall | maxRSS | olean |
|---|---|---|---|---|
| P0 | 仅 import（`Affine` + `C549NLI0`） | 4.47 s | 5.57 GB | 2,344 B |
| P1 | + 抽根 + `ValidA` | 8.73 s | 6.58 GB | 106,200 B |
| P2 | + `tmCheckA = true` | 8.86 s | 6.61 GB | 156,256 B |
| P3 | + 最终 positivity 定理 | 8.78 s | 6.61 GB | 168,736 B |
| P3s | + slack 定义 | 8.86 s | 6.61 GB | 190,224 B |
| P4s | + `pilotSlack_eq`（内核 decide） | 13.95 s | 6.79 GB | 192,008 B |
| P4d | + `pilotSlack_data` | 16.64 s | 6.80 GB | 199,088 B |
| P4slack | + `pilot_slack_certified` | 20.48 s | 6.85 GB | 203,504 B |
| 全模块 | + 6 条负控 + 审计 | **22.39 s** | **6.87 GB** | **321,624 B** |
| C549 叶基线 | `C549NLI0` fresh 编译（外部车道日志） | 9.35 s | 6.69 GB | 1,278,992 B |

- profiler（`logs/profiler.log`）：`elaboration 16.1 s`、`type checking 19.9 s`（多线程累计，
  不是墙钟）、`parsing 9.94 ms`、`tactic execution 328 ms`。
- 结论：**证书路径本体 ≈ 4.3 s（P3 − P0），与叶自身证明（叶 fresh 9.35 s −约 4.4 s import）
  同量级**；数值对表 +8.7 s 是一次性复核。

## §6 信任与公理

`logs/axioms.txt`（14 条，全模块编译时打印）：

```
exists_dataRoot / pilotSlack_eq / pilotSlack_data / pilot_slack_certified /
pilotValid / pilotCheck / pilot_leaf_pos / pilot_leaf_pos_sRoot /
forgedFint_notValid                       → [propext, Classical.choice, Quot.sound]
badCenter_rejected / badWidth_rejected / badFint_rejected / badHint_rejected /
forgedFintShape_rejected                  → [propext]
```

- 零 `sorryAx`；零 `axiom`/`admit`/`native_decide`（源内 `rg` 复核见 Evidence §E6）。
- 只 import 已落库模块（`TaylorCert.Affine`、`NLI6.C549.C549NLI0`）；未改任何既有文件。

## §7 限制 / UNRESOLVED

1. **"一致收窄 `H_int`" 语义负控未在 C549 上做**：它需要证明真实 `∂²f` 在某点落在收窄区间
   之外；93 节点叶的 `partial2` 值域无法在本预算内解析给出。落库 `Toy.lean` 的
   `narrowHintA_notValid` 已覆盖该模式；本车道用 `forgedFint_notValid`（同样只被 `ValidA`
   拒绝）证明 `ValidA` 是承重的。**不是**负控缺失，而是换了可判定的同型负控。
2. **单叶**：8,608 叶/378 族铺开、`H_int` 收紧（17.15→≤13）、`leafCheckWith` 接线均不在
   本车道；成本外推只到"单叶同量级"。
3. `pilotSlack_data` / `pilot_slack_certified` 的 4.2 s / 4.4 s 主要花在 4-binder 存在量词
   的实例化 + `unfold pilotSlack`；若量产不需要"数值对表"，可只保留 `pilotSlack_eq`
   或整体裁掉（不影响 `ValidA`/`tmCheckA`/positivity 三件）。
4. `dataFold` 不透明载体是**规避 Lean 在统一 `Fold (evalStep c549Cert) …` 时展开 93 节点
   fold** 的工程手段（否则 `maxRecDepth`）；`dataFold_eq` 为 `rfl`，语义零变化。

## §8 应用方式

```
cd <repo>
git apply --check patch.diff && git apply patch.diff
cd lean
nice -n 19 lake env lean -o /tmp/PilotC549.olean Kepler/Text/TaylorCert/PilotC549.lean
# 期望：rc=0；#print axioms 输出见 logs/axioms.txt
```

主仓当前工作树为干净状态（本车道文件已移出；以 `patch.diff` 为准）。
