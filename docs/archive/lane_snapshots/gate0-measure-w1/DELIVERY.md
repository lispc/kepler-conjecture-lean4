# DELIVERY — gate0-measure-w1（2026-11-17）

三行结论：

1. **p3: NO-GO（实测确认）** — certified B&B 优化引擎（提速 ×6.7：宽前沿节点
   42.1→6.33 s）实测挖到 N_converged ≥ 248（191 颗 P0 级 T2 闭叶 + 57 开前沿），
   越过 s=30 锚点叶数 134 ⟹ **s\*(p3) > 56.2（下界，非外推）**；落在
   jet3-g0-w1 外推带 35–80 内，NO-GO 维持并升级为实测。
2. **p2: NO-GO（实测确认）** — 1092 节点 / 2 CPU·h，N_converged ≥ 548
   （16 T2 闭 + 532 开）> 288(s=30 锚) ⟹ **s\*(p2) > 52.8（下界）**。
3. **p1: 灰区（未定）** — 360 节点 / 2 CPU·h，N ≥ 181 且增长中、零闭合、
   s\* > 16.7；实测衰减率（认证 dead bound 每 40 节点 ×~0.66 抬升）外推需
   ~2,000+ 节点才进入闭合带；无 GO 证据。

硬闸（全部绿）：

- **soundness 回归零偏差**：P0 188 叶全量协议重放（3 pilot），certOk 132/132、
  boundA/fClo/vmin/splits/envs 逐字段精确比对 **0 mismatch**（RC=0）；
  外加 p3#0 单叶 boundA 与 P0 存档逐位相等。
- 主仓 tracked 零改动（patch.diff 在 $S，`git apply --check` PASS，
  双侧 a/pipeline b/pipeline 已按 §7.1-26 核查）。
- 资源：≈11.7 CPU·h / ≤2 worker / 墙钟 6.8 h（工单 ≤12 CPU·h / 36 h ✓）。

工件清单（本目录）：
- `PROFILE.md` — 节点成本分解（三类节点 + cProfile + 提速表 + 杠杆判定）
- `MEASURED_VERDICT.md` — 实测判定行全档（协议声明 / 下界定理 / 逐件曲线 / 台账）
- `patch.diff` — engine_cert.py 优化（认证 T2-dead 预切 + sep_early 预切 +
  Hd/Ho 合并 + P0 协议级升级；闭合证书机器零改动）
- `out/MEASURED_P3.json` — p3 收敛树全量（曲线 + 191 闭叶逐叶盒/boundA/mono）
- `out/MEASURED_P1_decay.json`、`out/MEASURED_P2_decay.json`、`out/decay_p*.txt`
- `out/p3_state.json` — p3 可续跑前沿快照（57 开节点，endgame 可继续收敛）
- `out/profile_d0.json`、`out/profile_p3#0.json` — profile 原始数据
- `scripts/` — profile_node / smoke_v2 / regression_p0 / run_bb / analyze_decay
- `logs/` — regression_p0.log（RC=0 证据）、p3_run.log、p1/p2 运行日志
