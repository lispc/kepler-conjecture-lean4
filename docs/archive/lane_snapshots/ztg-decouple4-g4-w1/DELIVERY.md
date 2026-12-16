# DELIVERY — ztg-decouple4-g4-w1

## Verdict: **UNRESOLVED（hstep 缺失）/ SORRIED −0**

完成 32 个有效 γ4 角点的真实内核证明、slice 归约工具、以及四债 `hstep ⇒ hG ⇒ bank` 的消费链。**四债盒级 hG 均未闭合，Assembly 未接线，不能宣称 −4 或任何减债。**

## 可交付资产

`patch.diff`（当前 HEAD `2f10bd77` 上 `git apply --check` PASS）：

1. `lean/Kepler/Text/ZTGG4Corners.lean` — 6,364 行；32 角 + 128 二面角元组，288/288 公理恰标准三，RC=0/error=0，92.66 s / 9.30 GB。
2. `lean/Kepler/Text/ZTGG4SliceKit.lean` — 127 行；mono/concave 步进与 boxInf 归约，5/5 标准三，4.07 s / 5.57 GB。
3. `lean/Kepler/NliBanksZTGIJCF4G4Residual.lean` — 522 行；四条 hG-of-steps + 四条 bank-of-steps + 盒定义，20/20 标准三，6.41 s / 5.86 GB。既有 hD 真实消费。

四债均为 8 个有效角、9 个所需片；hG 目标为 trio `0.05`、`0_0_1_1` `0.065`。角点最小认证下界分别为 `0.06553321128676687`、`0.0862651683167356`。逐债元组/行数与全部证据见 `Evidence.md`、`probe/g4_corner_metrics.json`。

## 未竟事项（不可省略）

- 每债 9 片的单调/凹性符号证书仍缺，故 `hstep` 是 conditional 定理的显式前提。
- 三轮一阶包络不足；按 R1 与三轮结构卡死止损，未启动通用 Bernstein 农场或新六变元二阶证书农场。
- **没有修改版 Assembly、没有四个目标 `#print axioms` 终验、没有 SORRIED 减债。** 不得给 `bank_*_of_steps` 补一个假 hstep 后接线。
- `G4CORNER_PLAN` 的 lmfun 分母有十倍笔误：正确为 `113/1040`，已在生成器与 Evidence 勘误。

## 路径

- 工作区：`/tmp/ztg-decouple4-g4-w1/`
- 快照：`~/c17_backup/lane_snapshots/ztg-decouple4-g4-w1/`
- patch：`patch.diff`
- 生成器：`probe/g4_corner_gen.py`、`probe/g4_residual_gen.py`
- 精确数据：`probe/g4_corners_manifest.json`、`probe/g4_corner_metrics.json`
- 编译/失败证据：`logs/`；详细判词：`Evidence.md`

主仓 tracked 文件与 `.lake` 均未由本车道写入；无 commit/push；joint-6、certtm、585 与其它 hold 项未触碰。
