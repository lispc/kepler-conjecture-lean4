# DELIVERY — `mnt11-rolling` M2（S 档证书发射试点）

- 目标唯一 id：`1834976363`（`mainEstimate_1834976363`）。
- 窗口：16:15:55–16:24:12（8m17s），未用满 30 min；未运行批量、未碰 T6、未做其他 id。
- **结果：证书未发射**。卡在证书发现（plain `bb_arb` 10M 节点仍未闭合，605 pending），
  未进入 `emit_lean`，因此无证书模块、无 glue、无 axioms 输出。

## 为什么停

- 队列记录的 `probe`：`status=limit, leaves=null, pending_leaves=607, wall_s=3.886`，
  且 `leaf_tier=T1, tier_source=static` —— T1 是静态标签，不是实测叶数。
- 本机复跑：400k/2M/10M 节点分别 607/609/605 pending；`--tm` 2M 反而 163,403 pending；
  `--prec 128` 无效。pending 随节点数几乎不降，判定是在 `num1=0` 曲面上的细分瓶颈。
- 数值抽查（只读、非 solver）：`num1=0` 时 `dnum1 ≤ -4.16 < 0`，命题为真；但区间 B&B
  需要沿曲面细分，plain 模式在本机 10M 节点内不闭合。

## patch 状态

- **无 patch**：本波没有新增/修改任何文件；`patch.diff` 不适用（空的 `git apply --check` 需要
  `--allow-empty`，故不伪造 patch）。
- 主仓 tracked 零改动；`/tmp/mnt11m2/` 只含中间件。落库侧不需要 `git apply`。

## `#print axioms`

N/A（无证书/glue）。本波未产生任何 `axiom`/`sorry`/陈述改动。

## 文件

```
COST.md                         # 逐步骤墙钟 + 外推（含“28 条是否一个下午”的回答）
prep-1834976363.json            # 现场再生的 case JSON（2,250 B，104 ops，2 disj）
logs/emit_rpn.log               # case 再生（RC=0，0.18s）
logs/bb_build*.log              # 本地 bb_arb 重建（0.66s compile）
logs/probe_400k.{log,err}       # 复现队列 3.886s / 607 pending
logs/probe_2M.{log,err}         # 22.77s / 609 pending
logs/probe_10M.{log,err}        # 108s / 605 pending
logs/probe_tm.log + .err.head   # TM 2M / 163,403 pending（原始 err 9.6GB 已删，仅留头部）
logs/probe_p128.{log,err}       # prec128 / 609 pending
logs/bb_arb                     # 本机重建二进制（92 KB）
```

## 下一步（只建议，不在 M2 执行）

1. 先把本条的证书发现路线从 plain 改成 disj 专用（`--bbg --disj-gd`，需要 stage-A manifest/params）；
   当前农场缺这份 params。
2. 若要测“T0–T2 是否一个下午”，先用一条 `probe.status=closed` 的 T0 做试点；
   本条的静态 T1 已证伪，不能当 S/M 成本样本。
3. 农场前置需要“case JSON 再生/校验”一步（队列路径 `cases_prep_all/...` 不存在，现场 0.18s 可补）。
