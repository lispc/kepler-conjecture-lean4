# DELIVERY — cell3-wt1-matanDD-lean-w1

派单 HEAD：`c310df80ed87e8d971513051ea19bdcd81554a9b`。施工期间主仓 HEAD 由其他工作推进；最终只读核查为 `17e52eb94b6354826f634db1d9ce7716cd1030cb`。本车道未修改主仓 tracked 文件，现有 `Wt1TowerKit.lean/Wt1TowerDeriv.lean` 与派单基线无差异；补丁是纯新增文件，主仓 `git apply --check` 通过。

## 总判词

- **A：PASS（正支）。** 已把 `matan''` 的严格反单调与正区间端点包络变成真实 Lean 资产。
- **B：`LEAN_NOT_READY`（当前 Lean 通用接口），未闭。** 已选真实 pp=3 宽余量叶并给出精确合同；没有把 Python 外证、中心点或单切片导数冒充 Lean 叶证明。此判词不否定原命题，也不否定后续实现通用接口后闭合该叶。

## A 实际交付

- Lean 源：`lean/Kepler/Text/Wt1MatanDDAnti.lean`，**186 行**。
- 补丁：`patch.diff`，**191 行**，标准 `a/lean/... b/lean/...` 纯新增头。
- olean：`olean/Wt1MatanDDAnti.olean`。
- 最终日志：`logs/12_A_final.log`。
- 单文件编译：**RC=0，error=0，无警告**；6 条 `#print axioms` 均恰为 `[propext, Classical.choice, Quot.sound]`。
- 源文件禁用项扫描：无 `axiom/sorry/admit/native_decide`；最终日志无 `error/sorryAx/native_decide`。

6 条声明：

1. `wt1_arctan_gt_matanDDD_bound`：辅助严格 `arctan` 有理下界；
2. `matanDD_eq_matanD_of_ne`：非零点二阶导的 `matanD` 形式；
3. `matanDD_hasDerivAt_of_pos`：正支三阶导公式；
4. `matanDD_deriv_neg_of_pos`：`deriv matanDD t < 0`；
5. `matanDD_strictAntiOn_pos`：`StrictAntiOn matanDD (Set.Ioi 0)`；
6. `matanDD_mem_Icc_of_pos`：`0<l ≤ t ≤ u` 时 `matanDD t ∈ [matanDD u,matanDD l]`。

A 只声称正支，未为推广到 `t>-1` 拖延终叶需求。

## B 选定叶与未闭边界

- 首盒 `p0_i0j0k0`，path **`LRLRLRLRL`**，depth 9，实际 **pp=3**，search pp=6，glue pp=1。
- 569 个 pp=3 终叶中精确负余量最宽者。
- `D11 = w1F2` 整盒区间为 `[-119341/1600000,-101749/8000000]`，上端约 `-0.012718625 < 0`；独立重放上端约 `-0.022008899 < 0`。
- 原始函数 `upper ≈ +0.0064995`，不与目标上端混淆。
- 完整 domain、6 项 Hessian、祖先分裂轴、兄弟状态、base-200 原始端点、6 个严格正 matan 输入、重放与覆盖数据在 `out/selected_leaf_LRLRLRLRL.json`。
- 本叶是已验收 577 叶覆盖的一叶；本任务只选此叶，**没有生成 577 叶 WIP，也没有在本车道重新声称首盒 Lean 覆盖**。

真实缺口是：整盒 `diff2c_domain`、6 项 `second_bounded` 及递归 Hessian 闭包、pp=3 base-200/右结合求和的 soundness 桥。现有 `w1aF_hasDerivAt2_y5` 只覆盖 y5 单切片，`CertTM.TaylorM.Valid` 不含 Hessian。精确后续合同见 `LEAN_NOT_READY.md`。B 无 Lean 文件/olean/RC/公理输出，均为 N/A，不写成 PASS。

## 验证与交付清单

最终编译采用带三槽/资源 guard 的单文件、单 Lean 进程命令：

```bash
bash /tmp/cell3-wt1-matanDD-lean-w1/compile.sh \
  /tmp/cell3-wt1-matanDD-lean-w1/lean/Kepler/Text/Wt1MatanDDAnti.lean \
  /tmp/cell3-wt1-matanDD-lean-w1/olean/Wt1MatanDDAnti.olean
```

`compile.sh` 只把 orchestrator guard 的固定主仓 root 改为车道 `-R`，不 `exec` Lean、不设置超时、不 `lake build`。首次使用固定 root 的官方脚本因 `/tmp` 源不在主仓 root 而 RC=1；未进入证明检查，日志保留为 `logs/01...`。后续等价 rooted guard 编译通过。

交付：`START.md`、`CHECKPOINT.md`、`DELIVERY.md`、`Evidence.md`、`LEAN_NOT_READY.md`、A 源/olean/patch、选叶导出脚本与 JSON、全部日志、`SHA256SUMS`。

未改旧车道、主仓 tracked、`.lake`、`reference`、certtm/Mono*/D/585；未跑全树/八根/`auto_gate.sh`/地图仪器/Assembly/Final，不占第二并发槽，不派 subagent，不留后台进程，不预支 sorry −1。
