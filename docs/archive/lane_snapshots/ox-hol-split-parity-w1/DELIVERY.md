# DELIVERY — `ox-hol-split-parity-w1`

> 车道 2026-12-04（编排者派发；用户令「看 HOL 怎么做的找灵感」）。
> 对象：HOL `prep-OXLZLEZ 6346351218` 分片 × HOL `construct_certificate0` 切树规则 ×
> 我们的 kit pass。**零 Lean**（未跑 lean/lake/build/auto_gate/地图仪器）。
> 主仓 tracked 零改动：base HEAD `17efd0ba35979d2c266106d12ba1b3f465a41412`，
> `git status --porcelain` 仅车道前既有的 3 个 ` M docs/...`（hol-parity-gate /
> nli-829-hessian / taylor-cert-layer）。
> 快照：`~/c17_backup/lane_snapshots/ox-hol-split-parity-w1/`（0 symlink，`SHA256SUMS`）。

## §0 判词：**GO（限 4 条最小债）**

1. **按 HOL 原样切树 + 我们的 pass，叶数比 1.30–1.62×（record 顶盒口径），全部 ≤3×**：
   `n1_i30` 660/506=1.304、`n2_i44` 900/583=1.544、`n3_i30` 945/595=1.588、
   `n1_i7` 1072/661=1.622；`n1_i7` 按 HOL 的两个 prep 单元分别镜像则 829+668=1497/661=2.265。
2. **零失败叶**：4 条债的 B&B 树全部闭合（`fail_leaves=0`），最深 depth 31，远低于
   `max_depth=200`；Δ/sqrt 守卫只在 depth 0–4 出现 15–16 次（inconclusive → split；
   depth 0–3 守卫盒 max x-width 恒为 2.06932，depth 4 为 1.03466，x-width<1.03 后不再出现），
   无叶子因守卫失败。
3. **决定性发现**：kit 的 `atnw` 17 阶截断在 `|t|→1` 处有**常数级**点值误差
   （单 dih 最大 ~0.087；19 个 dih 叠加 ≈0.04–0.05），**不随盒宽收敛**。plain 表示下
   n1_i30 角点路径 depth 60 仍 slack −0.045（永不过）；改用 atan2 式 π/4 range
   reduction（`u=(t+1)/(1−t)`）后同一 depth-39 盒 slack = **+0.0038**。
   auto-only 表示 n1_i30 = 3.14×（刚超带），best2 = 1.30×。
4. **CPU 投影（@10.96 s/叶）**：4 条合计 10.89 h vs HOL 2.41 h = **4.52×**；单债 3.8–5.2×。
   按 pilot 实测 2.43 s/叶则 2.42 h ≈ **1.00×**。「3× 带」按叶数：过；按 10.96 s/叶 CPU：不过。
5. **107 条 open 的 HOL 锚点全部复核**（与独立台账 107/107 相等）：995,048 叶，
   min 506=`n1_i30`，max 45,116=`n1_i10`。

## §1 交付物（全在快照；主仓零改动）

| # | path | 内容 |
|---|---|---|
| 1 | `HOL-SPLIT-PARITY.md` | 主报告（台账 / 规则 / 结果 / CPU / 结论 / UNRESOLVED / 引用） |
| 2 | `out/ox_cases.tsv` | 7,318 行逐 case：名称、n、record、variant、debt、status、pass、pass_raw、mono、glue、glue_convex、pass_mono、Time、ineqs 行号、prep ops、来源文件:行 |
| 3 | `out/ox_debts.tsv` | 230 行逐债：status、case 数、HOL 叶、pass_raw、Time |
| 4 | `out/prep_ops.tsv` | 7,318 行 prep 路径签名（`frac_left:1:0.3512` 等）+ box 表达式长度 |
| 5 | `out/split_parity.tsv` | 4 条债（+auto-only 对照）的叶数/比值/深度/守卫/CPU 投影 |
| 6 | `out/tree_*_b2.{leaves,depths,guards}.tsv` | 每个 run 的逐叶、逐 depth、逐守卫盒记录 |
| 7 | `out/tree_*`、`out/cell_*`（auto-only 对照） | 同上（灵敏度对照） |
| 8 | `probe/parse_urban.py` `build_cases.py` `parse_prep_box.py` `emit_generic.py` `hol_split.py` | 确定性可复跑脚本 |
| 9 | `probe/kit/*` + `probe/kit/data/const_literals.json` | 只读依赖副本（来源见 `PROVENANCE.md`） |
| 10 | `logs/*` | 各 run stdout（`TOTAL pass=...` 行） |

## §2 关键数据（原文可核）

- urban 7,318 块：`pass` 合计 **1,602,282**，`Time` 合计 **5,774,067.83 s = 1,603.91 h**；
  `pass_raw=mono=glue_convex=pass_mono=0` 全 0；`glue=pass−1` 7,318/7,318；
  最大单 case `1 9,52` = 997 叶 / 3,772.65 s。
- 编排者口径 1,601,434 与逐块求和差 **+848**，来源 UNRESOLVED（见报告 §1.1 ERRATA；
  逐 case Time、4 个锚点、107 债合计均一致）。
- 107 open：4,426 case / 995,048 叶 / 1,009.58 h；123 closed：2,892 / 607,234 / 594.33 h。
- 4 条债的 HOL：n1_i7 236+425=661（2,737.243 s）、n1_i30 506（1,913.666 s）、
  n2_i44 583（2,014.959 s）、n3_i30 595（1,999.503 s）。
- 我方（best2）：1072 / 660 / 900 / 945 叶；depth 24 / 31 / 25 / 28；guard 16 / 16 / 15 / 15；
  fail 0 / 0 / 0 / 0。
- 守卫位置：depth 0 根盒 1（sqrt Δ<0）、depth 1–3 2/4/8（inv 跨 0）、depth 4 0–1；
  逐盒 x 端点在 `out/*_b2.guards.tsv`。真 Δ 角点值 117.04 > 0。

## §3 纪律核对

- 零 Lean：未跑 `lean` / `lake` / `lake build` / `auto_gate.sh` / `e2e_reach_map` /
  `global_reach_map` / `orphan_histogram`。
- 主仓 tracked 零改动（`git status --porcelain | grep -v '^??'` = 车道前既有 3 个 M）。
- 工作目录 `/tmp/ox-hol-split-parity-w1/`；产物只写本目录与快照。
- Python 资源：单进程 RSS < 1 GB（6 worker 并行时总 < 3 GB），未触碰 LP 两条 lean 车道。
- 未设 agent 超时；未动 certtm / D 层 / 585 基座 / 任何已落地 checker。
- 快照 0 symlink（`find -type l | wc -l` = 0），`SHA256SUMS` 见根。

## §4 UNRESOLVED / 不外推

1. 1,601,434 vs 1,602,282（+848）聚合差异（不影响四项锚点与 107 债逐条对账）。
2. 只测了 4 条债（HOL 2,345 叶 = 107 条 open 的 0.24%）；其余 103 条未跑，
   **叶数比不可外推**（尤其 n1_i10 45,116 叶，盒/B 全不同）。
3. prep 单元镜像的切点用我们的外向 y 盒重算（与数据真盒差 ~1e-5 x），只影响单元级
   比值第 4 位有效数字。
4. CPU 两套单价（10.96 / 2.43 s/叶）都列；真实成本取决于最终 emitter/checker，
   本车道不裁。

## §5 复现

见 `HOL-SPLIT-PARITY.md` §6；快照内命令均可直接跑（脚本自包含，只读 `reference/`）。
