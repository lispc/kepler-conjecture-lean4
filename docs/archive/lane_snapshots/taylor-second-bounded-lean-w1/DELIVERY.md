# DELIVERY — taylor-second-bounded-lean-w1

派单 HEAD：`a64c9203`。

## 状态

- **G1：通用整盒 C²/下三角 Hessian/连续与对称桥完成；wt1 全三维 C²与 `D11=w1F2` 桥完成。选叶具体开集数据和六项数值 enclosure 未闭。**
- **G2：`second_bounded` 消费对象及 add/sub/mul/inv/sqrt/matan 递归完成。**
- **G3：采用精确有理外包路线；QInterval、iabs、右结合求和、base-200 精确解码和端点比较完成。pp=3 全定向舍入镜像未实现。**
- **单片：`LEAF_NOT_READY`。** `SelectedLeafEvidence` 未构造，故没有无条件 `LRLRLRLRL` 叶负性定理；不是数学 NO-GO，不声称首盒或顶层减债。

## 交付文件

- `patch.diff`：10 个新 Lean 源文件、共 1176 行，所有路径均为双侧 `a/lean/... b/lean/...`。
- `source-manifest.json`：逐文件行数、SHA-256、日志、RC/error 与公理口径。
- `Evidence.md`：G1/G2/G3 逐项证据、原版锚点和精确未闭项。
- `START.md`：原命题、方法、证书单位、终止参数与施工纪律。
- `scripts/`：单文件 guard 编译、import 岛复制与 patch 生成脚本。
- `logs/`：所有最终 Lean 日志、`.log.rc`、import 岛清单和集成 `Audit.log`。
- `SHA256SUMS`：上述交付文件的 SHA-256。

Lean 源均位于 `lean/Kepler/Text/TaylorSecond/`：`Basic`、`Arithmetic`、`QInterval`、`Bounds`、`InvSqrt`、`Matan`、`Coordinate`、`Wt1C2`、`Base200`、`LeafContract`。每个文件 RC=0、error=0，相关 `#print axioms` 恰 `[propext, Classical.choice, Quot.sound]`。逐文件行数见 `source-manifest.json` 与 `Evidence.md` 表格。

## 复核方式

在车道根目录：

```bash
PYTHONDONTWRITEBYTECODE=1 python3 scripts/make_patch.py
cd ~/repos/kepler-conjecture-lean4
git apply --check /tmp/taylor-second-bounded-lean-w1/patch.diff
shasum -a 256 -c /tmp/taylor-second-bounded-lean-w1/SHA256SUMS
```

集成审计实际运行：

```bash
bash scripts/compile_one.sh Audit.lean Audit
```

结果：`logs/Audit.log` RC=0、error=0，17 组关键 `#print axioms` 全部恰标准三。旧快照可直接检查 `logs/` 与 `SHA256SUMS`，无需运行 Lean。

## 唯一剩余 gated 输入

`LeafContract.lean` 已证明：若构造 `SelectedLeafEvidence U`，则选叶盒内 `w1F2≤-101749/8000000<0`，并有精确 D11 双侧 enclosure。该证据要求：

1. 选定开集上的 `Wt1C2Data` 与 `selectedBox⊆U`；
2. 完整 `WholeBoxJet w1F3 selectedBox`；
3. value、3 个一阶区间、全部 6 个 Hessian 区间与 pp=3 精确数据逐项相等。

这些数值证明尚未完成。机器合同通过不等于叶通过，JSON 数据也没有被当作公理或定理注入。

零新增 axiom/sorry/admit/native_decide；未改主仓 tracked、既有陈述、certtm/Mono*/D/585；未跑 lake build、全树、auto_gate、Assembly/Final；未派 subagent、未设超时或外部 killer；无后台任务。
