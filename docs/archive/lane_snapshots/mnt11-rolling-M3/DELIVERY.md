# DELIVERY — `mnt11-rolling` M3（measured-closed 证书试点）

- 目标唯一 id：`8405387449`（`mainEstimate_8405387449`）。窗口 16:43:58–17:14:26（30m28s，硬停）。
- **路线**：现有 v1 路线直接吃下，**不需要 `--disj-gd`/stage-A**。40,785 叶全部 `hit=main`。
- **结果**：证书已发射并开始编译；30 min 内完成 386/497 shards，未编完 top-level。
  因此不交付 patch（未完成全量编译），源留在 `/tmp/mnt11m3/lean/`。

## 三个标尺数字（`COST.md` 详表）

| 标尺 | 数值 |
|---|---|
| Lean 证书行数 | **92,064 行**（top 531 + Base 23 + shards 91,510；25 MB 源） |
| shard 数 | **497**（`--shard-leaves=128`，每 shard ~82 叶） |
| 编译墙钟 | **~36 min/件**（3 路；实测 386/497=27m41s，投影 497=35.6 min；单 shard 11.66 s） |

补充：cert JSON 18.2 MB、40,785 leaves、81,569 nodes、求解 0.6 s；`emit_lean` 2.31 s；
olean 实测 470 MB/387 个，投影 **~605 MB/件**。

## `#print axioms`

- 全量 `C8405387449_pos` 未编出（缺 111 shards），无法打印。
- shard 级实测（`logs/shard_axioms.log`）：
  `'Kepler.Interval.Cases.C8405387449Shard1Covers' depends on axioms: [propext, Quot.sound]`
  （标准三子集；证书层干净）。

## patch 状态

- **无 patch**：未在全量编译上确认（top-level 未过），不把未验证的 25 MB 证书源当新增文件交付。
- 主仓 tracked 零改动；`/tmp/mnt11m3/` 为中间件（证书源、cert JSON、olean 部分）。
- 编译日志中 108 个 `error` 来自首次 root 未配好的旧尝试（16:45）；正式轮 386 个 shard 全部成功，`shards_fail2.txt` 0 行。
- 若下一波继续：只需把剩余 111 shards 编完 + top，`git add` 新模块后可生成 patch。

## 外推（40,785 叶标尺）

- 单件 ≈ **36 min 编译 + 605 MB olean + 25 MB 源 + 497 shards**；求解/发射 <0.2%。
- 88 条同量级 ≈ **52.8 h**；T0–T2 28 条 ≈ **16.8 h** → **“一个下午”不成立**。
- T6 50 条中 35 条 T755 共享模板，但 emitter 仍按 case 独立出模块，≈21 h；不能据此外推 T0–T2。
- M2 (`1834976363`) 是“证书发现”失败；本条是“编译成本”实测。两者是独立成本，静态档位两头都不预测。

## 文件

```
COST.md                          # 逐步骤墙钟、前置成本、三个标尺、外推
DELIVERY.md                      # 本文件
cert-manifest.txt                # 证书规模/路径/编译状态清单
samples/C8405387449.lean         # top-level 531 行（样例）
samples/Base.lean                # Base 23 行
samples/Shard1.lean              # 单 shard 183 行（样例）
logs/emit_rpn.log                # case 再生 0.12s
logs/bb_cert.log                 # CLOSED leaves=40785 / 0.6s
logs/emit_lean.log               # 497 shards / 2.31s
logs/build_base3.log             # Base 3.85s
logs/shard400_time.log           # 单 shard 11.66s
logs/shard_axioms.log            # [propext, Quot.sound]
logs/compile_progress.txt        # 16:46–17:14 进度与硬停点
logs/shards_fail2.txt            # 0 行（无编译 error）
```
