# DELIVERY — ztg-joint6-kp-w1（K/P 两个独立增量）

两类均已完成 source、独立 patch、olean、完整编译日志与逐声明公理审计；详细交付分别见 `DELIVERY-K.md`、`DELIVERY-P.md`。

| 类 | 首槽 | 角 | 元组 | 因子 | 源行数 | 声明/审计 | RC | error / warning | 墙钟 | 峰值 RSS |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| K | `2.52 = 63/25` | 31 | 186 | 53 | 17,394 | 456 / 456 | 0 | 0 / 0 | 940.32 s | 20,916,568,064 B |
| P | `2*hplus = 6627/2500` | 31 | 186 | 53 | 18,123 | 456 / 456 | 0 | 0 / 0 | 731.33 s | 20,460,716,032 B |

两类的全部文件尾审计都恰为 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`。机器汇总：`logs/final_audit_K.json`、`logs/final_audit_P.json`。

- K：`ZTGJoint0000CornersK.lean`、`.olean`、`patch_w1_K_class.diff`、`logs/compile_K_attempt2.txt`。
- P：`ZTGJoint0000CornersP.lean`、`.olean`、`patch_w1_P_class.diff`、`logs/compile_P_attempt1.txt`。
- 两个 patch 都对指定基线 `4800c0cae958eb4953f075cd88ff419c8cada5e1` 纯新增，路径头双侧为 `a/lean/...`、`b/lean/...`；分别应用与共同应用均通过，应用后和交付源逐字节一致。
- 两模块均只 import `Kepler.Text.ZTGJoint0000Corners`，互不依赖，也不依赖 HM。

快照：`~/c17_backup/lane_snapshots/ztg-joint6-kp-w1/`。source/olean/patch 已 `cmp` 复核，快照 symlink=0。

未做边界：L1 七片 ConcaveOn、Assembly/最终定理接线、主仓 commit/push。未触碰 certtm、585 信任基座、IysL23* 或其它 hold 项。
