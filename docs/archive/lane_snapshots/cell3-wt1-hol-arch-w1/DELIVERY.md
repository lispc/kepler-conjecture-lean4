# DELIVERY — cell3-wt1-hol-arch-w1

派单 HEAD：`292949390df0e9ff9d407309c1a7b296642f97ad`。
参考库：`reference/flyspeck` 锁定 `1ce0353008eba83d3c76ae9a25c3c242e4802d53`。

## 判词

**原版源码考古完成；直接 `w1F2` 证书仍 UNRESOLVED。** 原版有同一 `QZECFIC wt1` 的完整证明路径，但没有名为 `w1F2`、`w1DIHCDD`、`D5chain` 或 `D6w` 的对象，也没有可直接搬来的 `w1F2≤0` 结论或逐叶数值证书。

原版处理相关性的方式是：**先把 `h0cut y4` 分支切开，再把整个第一析取式作为单个多变量二阶 Taylor 对象处理；不是把 D4 和各槽分别证界后独立聚合。** 九个正式外层 cell 共记录 **619 个 Taylor 终端、610 个 glue**，全部 `mono=pass_mono=glue_convex=0`。外层 facet 只是切域，内部不确定时按最宽坐标中分；没有单调或凸性缩域作为本件的证明机制。

## 双向定位结论

- Lean `bank_QZECFICwt1`（`lean/Kepler/Text/PackingAuto21.lean:230-237`）与 HOL `QZECFIC wt1`（`reference/flyspeck/text_formalization/nonlinear/ineq.hl:1425-1438`）同盒、同严格 `>`、同 `0.008*dih4`、同 `eta_y²>2` 第二析取，且 wt1 没有 wt2A 的 `/2`。
- `w1aF = gamma3f(h0cut(y4),1,1) - 0.008*dih4`；HOL verifier 检查其负形式 `0.008*dih4-gamma3f < 0`。
- A/B/C 槽分别为 rotate5/rotate6/rotate4：`x4=y4²,x5=y5²,x6=y6²`，固定 `x1=x2=x3=2`。D4 是 closure 对 C 槽 `w1DIHCDD` 的标签，不是 `delta_x4/w1d4C` 本身；它在 gamma3f 与 `-0.008*dih4` 两处同时出现，合并权重为 `K2*lfun(y4/2)*h0cut(y4)-0.008`。
- `w1F2` 是 Lean 塔路线新增的 `∂²w1aF/∂y5²`，不是 HOL 注册对象。HOL Hessian 对 `x5=y5²` 求导，若复用其成分必须满足 `F_yy = 2*F_x + 4*x*F_xx`，不能只取 `ddf(x5,x5)`。

九项 D-slot 映射已全部给出：`D4_A/B/C`、`D5chain_A/B/C`、`D6w_A/B/C`。全部共享 `w1Dlt`；D4/SE3、D5/SE1、D6/SE2 分别共享 C/A/B 槽向量，另有各自的 `d4/g/W` 分母链。

## 原版路径与 pp

- `Split[3]` 在 `y4=2*h0=2.52` 分支：`split(0/2)` 为 `m4=1`，`split(1/2)` 为 `m4=0`。
- 正式外层 ID `15866–15874` 的精确 `frac_left/right` 路径、盒表达式、pass/glue、hash 全在 `data/original_path.json`。其中 `side=true` 的 facet 小数在正式路径中取补数，例如 `.8596→.1403`、`.7761→.2239`。
- 搜索/切分入口使用 `pp=6`，但默认 `adaptive_precision=true`；非正式复核在 `1--6` 中选取首个成功精度。**逐叶实际 pp 未保存，不得写成 619 叶都用 pp=6。**
- 619 个内部终端的逐盒域、最宽坐标切分序列、所选析取支和实际上界未保存；旧 C++ 日志的 340/1444 cells 是另一套历史非正式运行，不能冒充正式 619 叶的证书路径。

## 当前独立聚合损失

只读复用 closure 首盒 `p0_i0j0k0` 的既有精确数据，未重跑任何外证：

| 项 | 独立槽区间上端 | 加权贡献上端 |
|---|---:|---:|
| D4 | +24.583401633850199 | +0.066846554550912038 |
| D5chain | +0.12343899775444191 | +0.0079939094945776584 |
| D6w | +0.10529009440409912 | +0.0068185865136094589 |
| 总聚合 | — | +0.04627663065390077 |

D4 正贡献上端大于总正误差，与 closure 的“主要来源”判断一致。九项精确有理区间及其 JSON 引用已保存在 `data/d4_correlation_map.json`；这些区间宽度**不是**逐项相关性损失测量。逐原子相关性损失归因仍为 UNRESOLVED，且首盒不是 `w1F2≤0` 的点反例。

## 唯一推荐的下一小步（有原版依据）

**只在 `p0_i0j0k0` 构造并审计一个原版形状的联合二阶 Taylor 对象：以完整 `w1aF` 为单一标量函数，在同一 y 坐标中心/域上保留所有 D4、D5、D6、SE 及其共同子式，检查其 `ddf(y5,y5)=w1F2` 的符号；若使用 x 坐标，则检查 `2*df(x5)+4*x5*ddf(x5,x5)`。**

这是复用原版联合 Taylor 架构，不是再试一种独立包络。不得先拆成九个独立 D-slot 上界。记录实际得到的界和实际切分，不预设 64、4× 或固定 cell 上限；若不闭合，只能记当前引擎/当前 cell 的 UNRESOLVED，不能判原命题为假。

依据边界：

- **有原版依据**：联合 `f/df/ddf` Hessian、共同域和共同子表达式、h0cut 先分支、商/逆的 Taylor 运算。
- **只是我们候选**：九槽全局通分、Bernstein/全张量编码及其尺寸。原版没有指定这些表示。
- **不能搬用**：619 个 cell 的路径、pp 或任何未保存的 Hessian 数值；facet 不是相关性证明；原版没有直接 `w1F2≤0` 证书。

本车道没有执行这一下一小步，没有 Lean、外证量产或 Assembly 工作，也不预支 SORRIED −1。

## 交付物

- `Evidence.md`：完整源码锚、九条路径、相关性分析、验证命令与边界。
- `data/d4_correlation_map.json`：九项 Lean/HOL/共同分母/原处理/当前损失映射，精确既有区间和证书结构分级。
- `data/d4_correlation_map.tsv`：同九项的表格视图。
- `data/original_path.json`：九个正式外层 cell 的精确路径、盒、pass/glue/hash、pp、glue 链与 UNRESOLVED。
- `scripts/build_data.py`：只读生成器；断言两份原版日志、digest、九条路径及 closure 精确字段。
- `scripts/validate_delivery.py`：JSON/TSV、精确引用、路径、计数和零证明产物校验。
- `logs/`、`SHA256SUMS`。

最终验证：`SOURCE_DATA_OK`、`DELIVERY_DATA_OK`、`ZERO_PROOF_ARTIFACTS_OK`，SHA256 全绿。主仓 tracked 文件零改动；未 apply/commit/push，未派 subagent，未设置超时，未运行 Lean/HOL/16 盒/Bernstein/IA/N·D/全树重放。
