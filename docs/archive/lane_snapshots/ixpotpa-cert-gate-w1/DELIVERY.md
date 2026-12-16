# DELIVERY — `ixpotpa-cert-gate-w1`

## 最终状态：**NUMERICAL_ONLY**

`nliRestIXPOTPA` 目前**不具备 Lean 形式化施工资格（NO-GO）**。原因不是原定理被反证，而是前一侦察用于把三支命题降为共享角点的关键辅助命题为假：

> 在 `F3∩F4`（两个 eta 支均失效）上，γ23 **并非**对 `y2` 单调增。

取盒内两个精确点（`sqrt8` 为 `Real.sqrt 8`）：

- `A = (247/100, 239/100, 2, sqrt8, 2, 2)`；
- `B = (247/100, 12/5, 2, sqrt8, 2, 2)`，即仅把 `y2=239/100` 增为 `12/5`。

两点均经精确有理算术确认属于 `F3∩F4`，而两个独立表达式求值器的区间算术均认证

```
gamma23_margin(A) - gamma23_margin(B)
  ∈ [0.000045277284008995517327270852093843775,
     0.000045277284008995517327270852095334027] > 0,
```

其中 `gamma23_margin = yOfX (gamma23Full8X (h0cut y1)) … - 3*0.0057`。所以增大 `y2` 反而使 γ23 严格减小。**这只否定 SCOUT F7 / L-G1..G5 的单调角点归约，不否定 `bank_IXPOTPA`**：A、B 两点的 γ23 margin 都严格为正，分别约为 `0.03443262` 与 `0.03438734`，故原七支析取在这两点仍由 γ23 支成立。

eta 的辅助部分则通过精确代数审计：`eta126²`（同理 `eta135²`）对三个坐标严格增，eta 失效集确为坐标下集。该结论不能修复 γ23 归约。

## 证书闸结果

- **完整外证覆盖率：0%（按本工单“有限、完整、可独立重放证书”口径）；pending = 1，即整个目标盒尚未闭合。** 没有细胞证书，故不存在可少报的 cell 级 pending 清单；eta 引理与采样不折算为覆盖率。
- **独立重放：**反例和声称共享角点均由 Lean 定义直译式与原始 JSON 栈机式双实现交叉认证；完整外证不存在，因此没有完整外证重放。
- **共享角点：**`(63/25,2,2,sqrt8,2,2)` 的 margin 经双实现认证严格为正，区间约为 `[0.0016259736682055553132551058998721716, 0.0016259736682055553132551058998721728]`。但它不再具有已证明的全域最差角资格。
- **Lean pilot：未启动。** 外证闸未闭环，未写 Lean 文件、未编译 Lean、无代表 cell、无归约 glue；公理原文为 **N/A**，不能称 `LEAN_PILOT_CLOSED`。
- **源码 patch：无 `patch.diff`。** 主仓 `Assembly.lean`、陈述、定义均未改；SORRIED 净变化 0；无 SF/DEF-FIX 建议，因为 Lean/HOL 口径核对一致，失败在证明辅助命题。

## 对前侦察的必要勘误

`ixpotpa-arch-w1` 的 GO 结论应暂停使用：

1. F7 的“γ23 对 y2,y3,y5,y6 增”被上述非折点、非退化反例否决；基于它的 F8“共享最差角”与 §5 的 L-G1..G5 角点电池均无证明资格。
2. 其 `work/battery_threshold.py:45-46` 还存在达到宽度/深度上限后未经高角检查便强制归入 `F3` 的回落；源码中的 `42+102` 计数本身不是零 pending 证书。本车道未把该计数当完整外证，也未实测其 pending 数。
3. 原 HOL 的 61 片形式化区间证书路线不因本反例受质疑；被否定的是本仓侦察新增的单调性捷径。

后续若继续，必须另做非单调值证书/细分证书，或把反例附近及所有同类区域纳入新的可证归约；不得沿用“低角自动是 γ23 下界”的假设。本车道不承包该新路线。

## 交付物

- `Evidence.md`：定义核对、精确代数、反例、角点与未决项的完整证据。
- `work/`：`exact_eta_gate.py`、`iv_direct_check.py`、`iv_stack_check.py`、`counterexample_points.json`、`probe_monotone.py`、`replay.sh`。
- `out/`：最终脚本输出，包括 `replay.txt`。
- `logs/`：计时、环境、复现、进程与主仓状态核查、`SHA256SUMS`。

复现：

```bash
cd ~/c17_backup/lane_snapshots/ixpotpa-cert-gate-w1
bash work/replay.sh
```

结果为 `REPLAY PASS`，最终状态仍为 `NUMERICAL_ONLY`。

## 纪律

未 commit/push；未写主仓 tracked 文件或主仓 `.lake`；未跑 `lake build`、`auto_gate`、地图仪器；未动 certtm、Mono*、D 证书层或 585；未新增 axiom/sorry/admit/native_decide/假定理；未开其它 subagent；未启动残留后台任务。
