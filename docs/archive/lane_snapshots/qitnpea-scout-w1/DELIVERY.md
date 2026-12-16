# DELIVERY — `qitnpea-scout-w1`（零 Lean 侦察）

**日期** 2026-11-26。**主仓 HEAD `c054b99b`，tracked 零改动**（`logs/git_status.log`：
`git status --porcelain` 为空）。无 Lean 编译、无锁、无仪器。

## 交付物

| 文件 | 内容 |
|---|---|
| `QITNPEA-SCOUT.md` | **主交付**：13 条剩余债逐条表（Assembly 行号 / bank 定义 / 盒 / 主支 / 一致支 / margin / 路线档）、先例 `nliRestQITNPEA4003532128a` 配方解剖、共享下界（仿射包络）、凹性/角点电池决定性测量、最便宜 3 条实现草案、UNRESOLVED 清单 |
| `scratch/*.py`（14 件） | 数值模型 + 全部测量脚本（`g4model.py` 沿用 `nli-rest-b2` 快照，已复验并对齐其角点表逐位） |
| `logs/*.log`（14 件） | 每个脚本的实录输出 |
| `SHA256SUMS` | 上述全部文件的校验和 |

## 三条结论（供编排者决策）

1. **纯代数路线否证**：13 条里没有一条存在整盒一致的代数析取支；
   先前"`rad2X>2` 可用 `NliBanks3` 模板外推到 `QITNPEA1` 其余四条"的直觉**已被数值否证**
   （`rad2−2` 角点极小：`1_2_0 −5.66e−2`、`1_1_2 −1.50e−2`、`1_1_1 −8.55e−2`、`1_1_0 −1.68e−1`）。
   `H_mono_*` 全部依赖 `x3 ≥ 5.76`，`i3∈{0,1}` 时角点 `H` 变负。
2. **共享下界成立且可"一证四条"**：5-盒族 `B5` 上
   `min(γ4 + λ·dihY) = A + λ·B`（`A = −0.0055589354`、`B = 1.3990024524`、
   argmin 恒为 `(2.52,2,2,2,2,2)`）对 `λ ∈ [−0.042, +0.1195]` 精确成立，
   故 `λ` 两端点各一证即覆盖 `3848804089 / 5814748276 / 6206775865 / 5653753305`
   （+ 邻家 `BIXPCGW9455898160`）。但其中最紧的 `3848804089` margin 仅 **7.97e−5**，
   属"新证书"档，不是纯代数白拿。
3. **最便宜三条 = `1_1_2`（最优先，机件 90% 已在库 `NliQitnpea12ArctanSeries` +
   `fat1-g3-exact-w1` 快照）、`1_2_0`/`1_1_1`（同模板）、`5400790175a`
   （复用 `FhbEtaCurve` 的 η-guard，guard 上 margin +1.40e−2）。**建议第一波
   `1_1_2`+`1_2_0`+`1_1_1` 同车道，一落 −3。**

## 关键测量（数值，非证明）

- 全族**角点范式**成立：`γ4` 在 `[2hmin,2hplus]×[2,√8]⁵` 上对 `y2…y6` 逐变量严格凹
  （`∂²γ4/∂yᵢ²` 采样 max ≤ −0.116），`lmfun` 折点 `y=2.52` 为**凸折点**（斜率上跳 +0.174（实测区间 +0.135…+0.236））
  ⟹ 逐轴极小 ∈ `{lo, 2.52, hi}` ⟹ 整盒极小 = 精化角点电池（96/144/216 点）极小。
  全部 13 债的局部下降 argmin 无一落在电池外。
- 盒可**有理化**（`2hmin↦2.4635`、`√8↦2.8285`，放大故更强）⟹ 电池全为有理点。
- `γ3`（`gamma3f … √2`）在 `B5` 上有 `1/√Δ` 奇点（`∂²` 达 ±1e6）⟹ `5400790175b`
  与 `FHBVYXZb` **不能**走凹性/角点路线，需联合证书。

## 复现

```
cd /tmp/qitnpea-scout-w1/scratch
python3 -I validate.py && python3 -I banks13.py && python3 -I algebraic_share.py
python3 -I shared_envelope.py && python3 -I refine.py && python3 -I v2_algebra.py
python3 -I v2_residual.py && python3 -I branch_partition.py && python3 -I guard_175a.py
python3 -I concavity.py && python3 -I concavity_wide.py && python3 -I cert_design.py && python3 -I dihy_linear.py && python3 -I gamma3_singular.py
python3 -I corner_paradigm.py
```
（`python3 -I` 隔离模式；脚本用绝对路径把 `scratch/` 插入 `sys.path`。）

## 未决（详见 SCOUT §11）

U1 凹性证明（K1 混合偏导族）· U2 `2134082733` 单峰性 · U3 5-盒证书叶数标定 ·
U4 `v24003532128` 六支覆盖证明形状 · U5 `G` 正性 Bernstein 叶数 ·
U6 `FhbEtaCurve` 头部导数措辞与实测不符（建议核后加 ERRATA）· U7 `1_1_1` 的 `w=3` 口径。
