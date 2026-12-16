# DELIVERY — ztg-joint6-l1-w1（UNRESOLVED；真实支撑件完成，非 SORRIED −1）

日期 2026-11-20。工作区 `/tmp/ztg-joint6-l1-w1/`；快照
`~/c17_backup/lane_snapshots/ztg-joint6-l1-w1/`。
基线主仓 HEAD `40b1b174e494a6fbabb45b103d99a76b5e7c4a73`。

## 0. 判词

**不具备真实 `SORRIED −1` 条件。** 七片的连续性、一二阶导闭式、开区间
`ConcaveOn` 桥、96 角消费与条件 bank 均已真实编译且公理恰标准三，但七条
`ztgDMainSecond ≤ 0` 的全盒符号证书没有完成。故：

- 未改 `Assembly.lean`，未删除或替换 `nliRestZTGIJCF4_0_0_0_0` 的 sorry；
- 没有无条件 bank 定理，没有 Assembly 最终公理验收；
- `patch_l1_support.diff` 只是**支撑件候选**，不是 −1 patch，不应按“目标已闭合”落库；
- 未新增 axiom/sorry/admit/native_decide，未改既有定义/陈述，未触碰 certtm/585/hold。

## 1. 七片逐片状态与余量

下表的 `max main''` 为 **[sampled]**：35 dps、片内中心差分 `h=1e-4`，每片
3^5 基点 × 9 个切片点（y1 避开 kink 的跨支差分）。它们只用于选路，**不是 Lean
证明，也不是 exact 余量**。所有七片目前的正式状态均为“条件桥已证，符号前提未证”。

| 片 | 采样 `max main''` | 已完成的 Lean 件 | 路线 | 真正未决项 |
|---|---:|---|---|---|
| y1 左 `[2hminus,2.52]` | −0.4058154691 | `ztg_concave_y1_left_of_nonpos` | 开区间二阶导 → ConcaveOn | `ztgDMainSecond_y1 … (-1/(h0-1)) ≤ 0` |
| y1 右 `[2.52,2hplus]` | −0.3870041876 | `ztg_concave_y1_right_of_nonpos` | 同上，右支 `L=0` | `ztgDMainSecond_y1 … 0 ≤ 0` |
| y2 `[2,2hminus]` | −0.1239421572 | `ztg_concave_y2_whole_of_nonpos` | 同上 | `ztgDMainSecond_y2 … (-1/(h0-1)) ≤ 0` |
| y3 | −0.1239421572 | `ztg_concave_y3_whole_of_nonpos` | 同上 | `ztgDMainSecond_y3 … (-1/(h0-1)) ≤ 0` |
| y4 | −0.3358736673 | `ztg_concave_y4_whole_of_nonpos` | 同上 | `ztgDMainSecond_y4 … (-1/(h0-1)) ≤ 0` |
| y5 | −0.1239421572 | `ztg_concave_y5_whole_of_nonpos` | 同上 | `ztgDMainSecond_y5 … (-1/(h0-1)) ≤ 0` |
| y6 | −0.1239421572 | `ztg_concave_y6_whole_of_nonpos` | 同上 | `ztgDMainSecond_y6 … (-1/(h0-1)) ≤ 0` |

重要勘误：SCOUT 的 `worst_d2=-2.843832646e-5` 是**未除步长平方的离散二阶差**，
不是二阶导余量。片内差分探针显示相应连续尺度约 −0.4。无论取哪个口径，本车道都
没有把紧片假定为凹：形式符号证书仍全部保留为未决项。R1 片再切/单片 cell fallback
没有量产，没有跑证书农场。

## 2. 已真实完成的证明件

1. `ZTGJoint0000Box.lean`：`ztg0000Wide`、`g4wBox`、`deltaY>0`、Heron 四因子
   `upsX>0`。盒边均落在 `[2,2hplus]`，无附加数学假设。
2. `ZTGJoint0000DihSecond.lean`：六槽 `dihY` 二阶导 atan-free 闭式及
   `HasDerivAt` 链，直接消费 `Gamma4DerivSecond`。
3. `ZTGJoint0000MainSecond.lean`：全部 `solY`、六个加权边项、`volY`、`vol4f` 与
   `ztgMain` 的一阶/二阶导组合。最终符号对象是 `ztgDMainSecond_y1..6`。
4. `ZTGJoint0000Continuous.lean`：`atn2 x y = arctan(y/x)`（`x>0`）、六槽
   `dihY` 连续性、`lmfun` 的 max 连续形式与 `ztgMain` 连续性。
5. `ZTGJoint0000Concave.lean`：正确的“闭区间连续 + 开区间两阶导”桥及七片
   条件 `ConcaveOn`。kink 端点没有被错误要求可导。
6. `ZTGJoint0000Bank.lean`：真实消费现有 96 角，完成七片 `ConcaveOn` 前提下的
   盒上正性和 bank。
7. `ZTGJoint0000FinalWIP.lean`：`nliRestZTGIJCF4_0_0_0_0_of_nonpos`，把七条
   `ztgDMainSecond ≤ 0` 前提集中为唯一剩余接口。

96 角覆盖 = 3 个锚（HM/K/P 各一）+ HM 31 + K 31 + P 31 = **96/96**，无新角点。

## 3. 编译与公理证据

均为复制式岛、单 lane 单 Lean、`nice -n 19`、三槽信号量与 `orch_guard`，无
`lake build`、无全树构建。RC 均为 0、Lean error 均为 0；lint warning 另列。

| 模块（定型日志） | 墙钟 | 峰值 RSS | 公理审计 |
|---|---:|---:|---|
| `ZTGJoint0000Box`（attempt3） | 10.27 s | 5,747,982,336 B | 6/6 标准三 |
| `ZTGJoint0000DihSecond` | 4.23 s | 5,716,033,536 B | 7/7 标准三；6 个 unused-variable warnings |
| `ZTGJoint0000MainSecond`（attempt3） | 4.92 s | 5,835,849,728 B | 18/18 标准三；18 个 unused-variable warnings |
| `ZTGJoint0000Continuous`（attempt2） | 4.46 s | 5,805,211,648 B | 14/14 标准三 |
| `ZTGJoint0000Concave`（attempt3） | 8.51 s | 5,841,469,440 B | 8/8 标准三 |
| `ZTGJoint0000Bank`（attempt2） | 11.04 s | 5,776,048,128 B | 2/2 标准三；2 个 unused-simp warnings |
| `ZTGJoint0000FinalWIP` | 6.12 s | 5,724,045,312 B | 1/1 标准三 |
| `ZTGJoint0000Audit` | 6.48 s | 5,579,980,800 B | **89/89 全恰标准三** |

岛内预建缺件：`Gamma4Concave` 4.80 s / 5,800,050,688 B；`Gamma4Wide`
30.03 s / 6,247,776,256 B。`audit_all_result.txt` 实测 `bad 0 missing 0`，无
`sorryAx`，无其它公理。完整失败/迭代日志也保留在 `logs/`。

## 4. 结构止损与未决原因

- 旧 `g4-hessian-lean-w1` 已否证全基点 `Q=N·D` 的单调/盒级凹凸/张量三条路线；
  本车道没有重复硬试。
- `N,D` 对五个基坐标的普通单调性精确探针全部 mixed（`nd_order_probe.txt`）。
- `main''` 逐坐标凸性在多数方向正负混合（`second_convex_probe.txt`）。
- `main''` 逐坐标单调性在每片都有非单调基点（`second_order_probe.txt`），所以不能
  把全盒符号归约到现有 96 角。
- 因此剩余不是 Assembly 池问题，而是**七张全盒二阶导符号证书本身**。本轮达到
  结构止损点，未用假设、假定理或新增 native_decide 填洞。

原版考古：`reference/flyspeck/text_formalization/nonlinear/ineq.hl:489-492` 对该族
只有 `Cfsqp/Branching` 外部验证标签，无可移植凹性定理；AFP 同对象检索零命中。

## 5. patch 与交付边界

- `patch_l1_support.diff`：7 个纯新增支撑文件，2,460 diff 行；`git apply --check` PASS；
  另在空 scratch 应用并与岛源逐文件 `cmp`，`PATCH_VERIFY_OK`。收线时主仓前进至
  `3e12214e930bc140f5ac43eec168eb42af53dbcc`，再次 `git apply --check` 仍 PASS。
- SHA256：`b72d14c78ea6a233243e6873ec1fa0c9ba78be2047464f7a54c5d26f9fa5b91d`。
- patch 双侧头均为 `a/lean/...`、`b/lean/...`；不含 Assembly，不含目标 sorry 删除。
- 源码/olen/生成器/完整日志/审计脚本/`Evidence.md`/`MANIFEST.sha256` 均在本快照。
- 主仓 tracked 零改动、`.lake` 只读、stage symlink=0，未 commit/push。主仓出现的其它
  车道 staged/untracked 文件均非本车道产物，未触碰。

**下一步唯一合格工作**：为七条 `ztgDMainSecond ≤ 0` 直接生成精确片内证书（必要时
按 R1 片再切），每条独立 RC+公理审计后，才可用 `of_nonpos` 接 Assembly 并亲跑最终
`#print axioms nliRestZTGIJCF4_0_0_0_0`。在那之前不得宣称 −1。
