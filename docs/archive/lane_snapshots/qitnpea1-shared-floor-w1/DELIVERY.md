# DELIVERY — qitnpea1-shared-floor-w1

## 0. 最终判词

**UNRESOLVED。当前候选仍有正面数值证据，但没有得到精确全盒证书与显式完整覆盖，故不交付 `EXTERNAL_CANDIDATE_READY`。**

- 未否定 `nliRestQITNPEA1_1_2` 或共享下界；所有阻塞均限定于本次使用的区间表示与搜索实现。
- 零 Lean：未创建/编译 `.lean`，无 olean、无 patch、无 `#print axioms`、无 PhaseD。
- 未重跑 HOL，未跑全树/八根/农场；真实树只读离线复用。
- 未改 certtm/Mono*/D/585，未接 Assembly，未预支 −1；`lean_debt_delta_claimed=0`。
- 主仓 tracked、`.lake`、`reference` 及其它车道只读。主仓开工时的既有改动和未跟踪文件均未触碰。
- 最终机器状态：`out/final_status.json`；后台任务为 0。

## 1. 当前 Lean 陈述与精确服务算术

按当前 `lean/Kepler/Text/PackingAuto21.lean:681-698`，fat1 是 `bank_QITNPEA1tmpl 1 2`，所以 `w=2`，不是沿旧摘要猜分母。主支为

```text
γ4 / 2 > 57/10000  ⇔  γ4 > 57/5000 = 0.0114.
```

候选 `γ4 ≥ 23/2000 = 0.0115` 给出严格服务余量

```text
23/2000 / 2 − 57/10000 = 1/20000 > 0.
```

`1_1` 的分母才是 `w=3`：

```text
23/2000 − 3·57/10000 = −7/1250 = −0.0056,
```

所以共享面即使将来真证，也不能用来服务 `1_1`。分离后候选 `γ4 ≥ 43/2500` 对 `1_1` 有 `1/30000` 的严格余量，但本车道没有得到它的全盒证书。

机器可读陈述、盒和范围说明在 `data/statement_contract.json`；原版模板核对在 `reference/flyspeck/text_formalization/nonlinear/ineq.hl:827-862`。

## 2. 候选与数值勘误

两套不同表示（Lean 直接定义与 HOL RPN）复算了关键点。旧并盒报告遗漏了更低的 kink 点：

```text
y = (2.52, 2, 2.52, 2, 2, 2)
γ4 = 0.01397267044868875307866255…
γ4 − 23/2000 = 0.00247267044868875307866255…
```

因此旧 `0.01698928795569221` 不能继续作为“全局最小值”叙述。新观察只说明真实全局最小值**至多**为该数，扫描本身不证明最小值位置。该点属于 `1_0`，不属于 fat1 的 `y4≥2.6508` 区域。

fat1 文档点附近复算值为 `γ4≈0.08133775348800865`，候选余量约 `0.06983775348800865`。共享候选没有出现数值反例。

严格区分的证据：

- **数值导航**：`out/numerical_probe.json` 与 `out/targeted_scan.json`；后者有 214,607 次快速求值，包括非单峰纤维和边界偏置扫描。
- **局部严格区间**：`out/key_enclosures.json`。新 kink 点在 `x` 半宽 `10^-6` 的盒上
  `γ4∈[0.01395294548753113, 0.01399239547414504]`，仍高于共享面。半宽 `10^-9` 的盒也闭合。它们只是局部包络，不是全盒覆盖。
- **精确有理算术**：分母、严格化余量和符号微分检查见 `out/symbolic_checks.json`。

## 3. 实际覆盖与成本

以下均为**部分树或失败/被替代的实现**，不能拼成完整覆盖。详细机器账在 `out/partial_methods.json`。

| 方法 | 实际完成 | 未完成 | 墙钟/停止原因 |
|---|---:|---:|---|
| 朴素 IV 并盒 | 34,800 splits，69,601 evaluations，0 accepted | 34,801 pending | 331.095 s；依赖放大，改路线 |
| BFS 单调性并盒 | 1,160 Jet evaluations，0 accepted | 8,119 pending | 204.319 s；队列膨胀 |
| 闭式 DFS 单调性并盒 | 8,020 evaluations，4,000 accepted | 30 pending，仍只在第一偏导/局部树 | 728.739 s；被二阶路线替代 |
| 闭式 DFS 单调性 fat1 | 4,821 evaluations，2,400 accepted | 31 pending，仍只在第一偏导/局部树 | 444.228 s；被二阶路线替代 |
| dyadic Taylor fat1 搜索 | 未序列化接受叶 | 无完整区域 | 419.306 s；改为 IV 搜索 + dyadic 复验 |
| 闭式 IV Taylor fat1 | 1,700 attempts，左部树 845 accepted | 11 pending，最后路径 `LLLLRRLLLLLLL`，无完整区域 | 2,027.831 s；真实终端证明包络过宽 |
| 闭式 IV Taylor 并盒 | 1,400 attempts，左部树 694 accepted | 13 pending，最后路径 `LLLLLLLLRLRRRRRR`，无完整区域 | 1,709.280 s；真实终端证明包络过宽 |

这些数字只描述当前实现的实际成本，不设 cell/时间/倍率数学门槛，也不构成数学 NO-GO。

## 4. 真实树与表示诊断的边界

`fat1-terminal-export-w1` 的唯一 #2028 树是 `prep-...split(3/4),2`，根已有 `x1=x3≥2.52²` 且 `x6` 被缩窄。其 248 Taylor pass + 247 glue 不能直接当作全 fat1 或并盒覆盖。

本车道离线比较三片真实终端，确认：

- HOL 保存的 enclosure 本身有正主支余量；
- 本车道的闭式、`atan2` 以及非原版 RPN hull 都给出显著更宽的下界并拒绝这些叶；
- 原版 `m_taylor_arith2.hl:388-403` 的 `abs` 要求区间严格正或负，最后的广义 RPN hull 不是可替代的原版验收算法。

所以当前结果是**表示与包络不足**，不是原命题反例，也不是对全部 RPN/Taylor 路线的否定。详见 `out/hol_terminal_comparison.json`、`out/rpn_terminal_comparison.json` 与 `Evidence.md`。

## 5. 已完成的独立检查

- `out/symbolic_checks.json`：`deltaX4=∂Δ/∂x4` 及全部 `delta/delta4` 偏导残差均为零；分母和 glue 为精确有理。
- `out/primitive_properties.json`：501/501 项 `sqrt/atan/四则/π` 属性检查通过。
- `out/taylor_calibration_60_10.json`、`out/taylor_calibration_40_8.json`、`out/iv_taylor_calibration.json`：两套二阶实现的代表点值、18 个梯度和 63 个 Hessian 分量包含检查通过。
- `out/taylor_calibration_atan_60_10.json`、`out/iv_taylor_calibration_atan.json`：直接 `atan2` 版同样通过点级校准；点级通过不等于全盒包络足够紧。
- `data/source_provenance.json`：旧求值器、RPN、真实树与案例的来源和 SHA-256；本地副本与旧快照逐字节一致。

## 6. 重放与文件

```bash
cd /tmp/qitnpea1-shared-floor-w1
./REPLAY.sh quick      # 数值、符号、底层算术、局部区间与点级 Jet 校准
./REPLAY.sh compare    # 三片真实终端的离线表示对照
./REPLAY.sh partial    # 汇总已停止的部分搜索
./REPLAY.sh all        # 上述全部
```

`./REPLAY.sh search-fat1` 与 `search-union` 仅复现已停止的闭式部分搜索，不会给出本车道的完整证书。单文件脚本均在 `scripts/`。

主要文件：

- `DELIVERY.md`、`Evidence.md`、`START.md`、`REPLAY.sh`、`SHA256SUMS`；
- `data/`：陈述、案例、真实树副本和来源；
- `scripts/`：数值、区间、符号、覆盖与验证脚本；
- `out/`：机器结果、校准、部分检查和最终状态；
- `logs/`：对应运行日志。

交付镜像：`~/c17_backup/lane_snapshots/qitnpea1-shared-floor-w1/`。

## 7. 后续必要工作

需要更紧且 sound 的全盒包络和完整覆盖，而不是继续把当前实现的 pending 当成数学困难。可优先研究原版 `m_taylor` 的严格 `abs/ite` 分支处理与求值次序，或新的 Taylor 表示；完成后再做独立逐叶重放。`1_1` 分离候选、二盒/分段常数面只有在前述共享证书闭合后才值得展开，本次未预支其成果。
