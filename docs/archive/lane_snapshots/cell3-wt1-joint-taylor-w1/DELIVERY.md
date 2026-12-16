# DELIVERY — cell3-wt1-joint-taylor-w1

派单 HEAD：`d2a3f0104b2b7a41dd59c1af195c644caededc5b`。

## 判词：UNRESOLVED_ORIGINAL_MAX_DEPTH（当前表示/引擎/首盒）

已实际构造并求值首盒 `p0_i0j0k0` 的完整 `w1aF` 联合二阶 Taylor 对象，不是路线建议。原版搜索在首次 `depth=200` 停止，**0 个严格负 cell**，所以不交 `EXTERNAL_CANDIDATE_READY`，也不写 Lean 候选合同。该结果只说明当前原版表示/引擎未能闭此 P1 目标，**不是 `w1F2≤0` 的反例，更不是原命题为假。**

## 实际对象与结果

- 共享 DAG 共 **155 nodes**：完整三槽 SE/DIH、共同 `w1Dlt/a/d4/t/g/W/lfun`，h0cut `m4=1`，C 槽 D4 在 gamma 与 `0.008` RHS 中各出现一次。D4 权重保持 `K2*lfun(y4/2)*h0cut(y4)-0.008`。
- 使用 y 坐标和完整下三角 Hessian，目标直接为 `ddf(y5,y5)=w1F2`，没有混用 x-Hessian，也没有退回九槽独立上界。
- 原版 base-200 ifloat、递归 Taylor bound/partial bound、`ddmatan=±0.65` 包络、右结合误差合并、pp=6、最宽 `w` 坐标中分均保留。
- 中心及八角各 10 个 `f/df/ddf` 字段均通过独立高精度 jet 包含检查；HOL 负式 `-w1aF` 的符号翻转一致。中心点值为 `w1F2≈-0.044245462088670778`，只作导航。

主搜索结果：

| 指标 | 实测 |
|---|---:|
| pp=6 评估记录 | 201 |
| 完整 `f/df/ddf` 对象 | 196 |
| 原版 domain-error cell | 4 |
| 实际最宽轴 split | 200 |
| 完成的 PASS terminal | 0 |
| 严格负 cell | 0 |
| 首次停止 | depth=200（原版 `max_depth`） |
| recorded eval 成本 | 22.820502792 s |
| 新搜索 wall 成本 | 23.060839875 s |

根盒在 `matan_gC`（DAG node 123）触发原版 `dmatan series domain`，按原版规则切分。首个完整对象 `LLLL` 的 `w1F2` 区间为 `[-10.866230031981249, 10.823375217709374]`。最深处完整对象上端仍为 `+1.1634331865375001`，没有负上界。

第二实现独立重放 **196/196 `REPLAY_MATCH`**，成本 **8.788692425 s**：全部 `f/df/ddf/target` 字段嵌套、符号一致，两套 original bounds 均包住高精度 `f`。重放使用独立 mpmath.iv 后端及原版 half-angle atan 级数，不复用 base-200 求值代码。

## 阻塞边界

原版 `ddmatan_interval` 的 ±0.65 包络在退化 cell 仍留下不确定性，因此缩小盒宽并未给出负的 `w1F2` 上界。未取得全首盒严格负，故没有 Lean 候选合同，未扩到其余 15 盒、全 P1 或 Assembly，未预支 −1。

早期工程控制流试验把 depth=200 当叶继续扩展，已仅因工程原因停止并排除；`out/search_cells_engineering_abort.jsonl` 不计入上述 201/196。随后按原版“首次 depth=200 即终止”完成正式搜索。

## 交付物

- `START.md`、`CHECKPOINT.md`、`DELIVERY.md`、`Evidence.md`
- `data/wt1_dag.json`：共享完整表达式与 D4 两次出现
- `out/identity_probe.json`、`center_point_pp6.json`、`negative_center_point_pp6.json`、`root_pp6_error.json`
- `out/cells.json`、`cell_bounds.json`、`cell_bounds.tsv`、`search_summary.json`：实际对象、界、pp、split、成本与停止路径
- `out/replay_root.json`、`replay_cells.json`：独立重放及逐字段比较
- `out/final_verification.json`：最终机器闸
- `scripts/`：构造、原版求值、搜索、独立重放、导出与校验脚本
- `logs/`、`SHA256SUMS`

零 Lean 文件/编译/olean/patch；主仓 tracked、`.lake`、`reference` 和其它 lane 只读；未派 subagent、未设超时、未运行全树或其它 case。
