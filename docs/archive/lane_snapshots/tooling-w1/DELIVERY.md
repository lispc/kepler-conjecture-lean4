# DELIVERY — tooling-w1：`integrate_lane.sh` 落库流水线固化

- 日期：2026-10-28（开工基线主仓 HEAD `8a66cf8a`；任务书基线 d0cb83fd 之后
  的多件已由编排者落库。车道期内主仓又被外部推进至 `c155edd5`——本车道
  全程零触碰，收尾对账见 rehearsal transcript）
- 零主仓写入实证：整个车道期脚本从未以主仓为 `--repo`/`INTEGRATE_REPO`
  运行过（含失败路径——从 strict 解读任务书硬约束）；演练前后主仓
  `git status --porcelain` md5 一致（唯一条目始终是他人既有 staged 件
  `lean/Kepler/Interval/Cases/GiFactorization.lean`，原样留存）。
- 零构建零锁：未运行 lake/lean；闸/锁以沙盒桩代测（桩锁不取任何真锁，
  `KEPLER_LOCK_DIR` 未被指向真锁目录）。

## 交付清单

| 文件 | 内容 |
|---|---|
| `integrate_lane.sh` | 落库流水线正本（307 行，bash；编排者验收后落 `scripts/`） |
| `README-usage.md` | 用法/参数/rc 码表/两坑防线/dry-run 警示/已测未测边界/SF 边界 |
| `sandbox/run_tests.sh` | 沙盒测试 harness（9 案例，自建仓+桩闸桩锁+裸远端，可复跑） |
| `sandbox/transcript-sandbox-20261028.txt` | 沙盒测试 transcript（33 断言全绿） |
| `rehearsal/run_rehearsal.sh` + 两份 manifest | 真实快照演练 harness（stand-in 仓+主仓只读对账） |
| `rehearsal/transcript-rehearsal-20261028.txt` | 演练 transcript（13 断言全绿） |
| `PROGRESS.md` | 过程记录（含 bash 3.2 CJK 坑的发现与复现） |

## 测试结果

- **沙盒 9 案例 33 断言全绿**：T1 纯追加全流程（MD5→cp→断言→真执行桩闸→
  pathspec 提交→push，他人 staged 件原样留存）；T2 预期替换同全流程；
  T3 替换目标被他人在场改动 → rc=5 且他人改动原样保留；T4 MD5 不符 →
  rc=4 零写入；T5 桩闸失败 → rc=7 不提交不 push；T6 dry-run 语义
  （1-3 真跑、4-6 仅打印、附逐目标回滚命令）；T7 目标父目录缺失 →
  rc=3 零写入；T8 docs-only 免闸（桩闸设必败 marker 反证未被调用）；
  T9 用法错 rc=2。
- **真实快照演练 13 断言全绿**：R1 `triage-w1` docs-only `--dry-run`
  （真实快照 4 件 → docs/triage/，550 行断言过，闸段打印「跳过
  （docs-only）」，无 MD5SUMS 走跳过分支——历史快照实况）；R2 `sfprep-w1`
  patches/ 双文件场景，manifest 指向不存在目标目录（8 行 failpath
  manifest），**rc=3 断言通过、零写入**、报错含结构分叉排查提示。

## 已测 / 未测边界

未测仅一项实质项：**真闸调用**（`auto_gate.sh` + 真构建锁）。桩闸已验证
全部接线语义（LANE_FILES 剥 `lean/` 前缀、THM env+argv 双通道、闸 cwd=
lean/、rc 逐层透传、失败不提交），但 lake 构建/公理审计/锁竞争语义未被
本车道执行（硬约束禁构建）。**首轮真闸实跑由编排者盯**。次要未测：真仓
二进制/大文件的 numstat 口径（会被 rc=5 有意拦下）、push 远端凭证交互。

## 设计取舍（3 条）

1. **目标仓经 `INTEGRATE_REPO` 环境变量注入**而非加 CLI 参数：用法行与
   任务书逐字一致（落库后缺省=脚本所在仓根），沙盒/演练注入不扩公开面。
   `--dry-run` 语义照任务书「跑 1–3」实现——因此**非只读**，真实快照
   演练的「主仓零写入」由「演练必须指向 stand-in 仓」这一使用纪律保证
   （README 与脚本自身横幅均有警示）。
2. **追加/替换模式由仓态自判**（目标在不在 HEAD），manifest 保持任务书
   两列格式；且把漂移检查全部前移到**任何写入之前**（目标父目录存在性、
   工作树=HEAD、无人 staged 备件）——失败路径（R2/T7）因此可证零写入。
3. **macOS bash 3.2 + C.UTF-8 的 CJK 邻接坑**：`$VAR` 后紧跟中文字符会被
   吞进变量名（实测复现，首轮测试 21 断言因此挂）。全脚本此类位置花括号
   化（`${VAR}中文`），并在 README 留维护注记。harness 侧同样踩到
   `local a="$1" b="...$a"` 一行式展开序坑，已拆行。

## 落库建议（编排者）

```bash
cp <快照>/integrate_lane.sh scripts/integrate_lane.sh && chmod +x scripts/integrate_lane.sh
```
首轮真闸实跑建议挑一个已过人肉链的小车道重放一遍（dry-run → 实跑），
对照人肉链产物核提交内容一致后，再纳入常规编排。
