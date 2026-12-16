# DELIVERY — lane `829-hessian-precision-w1` (2026-12-03)

## 交付物总览

**目标达成**：829 M4b Lean 检查器的 **96/128-bit 自适应精度 A/B**——
`roundQI` 局部泛化为每叶可判定的 `roundQIk k`（Hess829 命名空间内，公共
Wt0Jet `roundB`/`roundQI` 零改动），k 穿过 pevT1 / hEval / v/g/H / checkLeaf
与叶证书；同一真实 Leaf0 在 96/128/256 三档端到端定理全部成立（全标准三、
零 sorryAx）；精确镜像 sub0 **124 叶三档闭合率 124/124/124**，自适应
96→128→256 = 124/124。隔离口径守住：AST 递归求值结构、hEval/pevT1/f2F
语义、QR 表示、同一棵树与基线逐字节同构（`incremental.diff` 只含 11 个
条目：10 改 + 1 新）。

- `patch.diff`：**22 个新文件**（6,269 行），全部位于
  `lean/Kepler/Text/TaylorSecond/Hess829/`；对主仓 `4af2de158`
  `git apply --check` **PASS**（本车道亲跑）；主仓 tracked 零改动。
- `incremental.diff`：相对基线 `829-hessian-lean-w1` src 的增量
  （Ival/PolyEnc/DihVal/HEval/AsmG/AsmH/VChan/Checker/Leaf0/NegCtl 改 +
  LeafAB 新；其余 11 个语义层文件逐字节同基线）。
- `PARITY_CARD.md`（编码前写就，含实测回填）、`Evidence.md`（A/B 全数据 +
  归因）、`PROGRESS.md`、`logs/`（22 模块编译日志 + 探针 + 镜像）、
  `out/`（ab_report + 四档叶证书）、`scripts/`（参数化镜像 + 生成器）、
  `compile.sh`/`guard.sh`/`rebuild_all.sh`/`gen_patches.sh`、`SHA256SUMS`。

## 核心数字（同时段同协议；机器状态见 Evidence §0 的混淆变量说明）

| 指标 | 96 | 128 | 256 | 自适应 |
|---|---|---|---|---|
| 镜像闭合（sub0 124 f2 叶） | 124/124 | 124/124 | 124/124 | 124/124（全在 96 档闭合） |
| Leaf0 单跑内核 decide | 115.08 s | 121.10 s | 123.23 s | 102.20 s |
| peak RSS | 17.2 GB | 17.2 GB | 17.1 GB | 17.2 GB |
| 证书 bracket 数据 | 1,674 位 | 2,233 位 | 4,391 位 | —（96-grid 列表三档通用） |

- 基线固定 256 同时段复测 **113.68 s**（早间低负载参考 84.17 s）；
  我的 96 vs 基线 256 = **0.988×（平价）**；96 vs 256（同代码）= 1.071×。
- **归因**：单叶内核成本由 k-无关项主导（项图遍历 + t1radG/atan 级数/
  s1/s2 精确有理链）；网格位宽只值 ~7%/rung。96 档收益 = 证书 −62% +
  闭合率不降 + 与基线平价。攻 k-无关项是 DAG/hoist 车道的对象（正交）。
  不做全 333 fleet，不外推（§7.2 口径：本结论限「本叶、本引擎、本预算」）。

## 模块变化地图（相对基线 21 件）

| 模块 | 变化 |
|---|---|
| Ival | +`roundQIk k`/`outer_roundQIk`/`mem_roundQIk`/`ediv_gridk_lo/hi`（k 泛化 soundness）；`qadd/qsub/qmul/qinv/qscale` 加 k 首参 |
| PolyEnc | `qpowI/powIV/termWith/pevWith/pevMono/pevPoint/pevT1D/pevT1` 及 soundness 穿 k |
| HEval | `hEval k`/`hEval_sound k`（c1 bracket 保持精确有理，k-无关） |
| DihVal | `dihEncl k`（atan bracket 保持原精确 bracket，k-无关；最终 roundQIk k） |
| AsmG/AsmH | `g2Term/g2Encl/h2Term/h2Encl` 穿 k（AsmH 坐标名 k→l 避让） |
| VChan | `vConstQI k`、`vEncl k` |
| Checker | 全层穿 k；`checkLeaf k`（证书 = (k, box, brackets)）；**+`checkLeafAdaptive`（96→128→256）+ `checkLeafAdaptive_sound` 真证** |
| Leaf0（重生成） | 96-grid brackets 单列表；`leaf_check_96`、`leaf_check_adaptive`、`leaf0_sound`（k=96）、`leaf0_sound_adaptive` |
| LeafAB（新，生成） | `leaf_check_128/256`、`leaf0_sound_128/256`（A/B 证据；256 = 基线同档计算） |
| NegCtl（重生成） | 基线 3 控（sqrt/guard/coeff）+ **内舍 bracket 控**（`negctl_inward`）+ **错精度控**（`negctl_prec`，k=8 良构证书被拒） |
| 其余 11 件 | 逐字节同基线 |

## 负控与纪律核对

- 五控全拒且全标准三：缩 bracket、**内舍 bracket**（截断冒充外包 ⇒
  dSqrtOK 拒）、**错精度**（k=8 良构证书 ub≥0 ⇒ 拒）、丢 guard、错系数。
  低精度不闭合只有 `none` 一条路，无内舍/截断冒充外包路径。
- 零新 axiom/sorry/admit/native_decide；不改既有陈述/定义（Hess829 全系
  本战役未落库新文件）；不触碰 certtm/Mono*/D hold；主仓 tracked 零改动；
  与 DAG 车道零共享写目录（`/tmp/829-hessian-dag-w1` 仅被 `pgrep` 观测）。
- atan/pi/c1 bracket = 精确有理（k-无关，全档共用，任务书允许）；sqrt
  bracket 每 k 镜像重导、内核 dSqrtOK 重校验（本叶 96-grid 列表实测三档通用）。

## 复现

```
# 镜像 A/B（sub0 124 叶 × 3 档 + 自适应 + 失败清单）
python3 scripts/export_leaf.py ab          # -> out/ab_report.json
python3 scripts/export_leaf.py emit 0 96   # 单叶证书（96；128/256/8 同理）
python3 scripts/gen_leaf.py                # 重生成 Leaf0/LeafAB/NegCtl
# Lean（岛协议单文件；池 = 主仓 .lake 复制式克隆，0 symlink）
bash compile.sh Kepler.Text.TaylorSecond.Hess829.<Mod>   # 依赖序见 rebuild_all.sh
bash rebuild_all.sh                        # 全 22 模块 + 汇总
```

编译成本提示（给编排者）：`Leaf0` ≈ 285 s、`LeafAB` ≈ 224 s、`NegCtl` ≈ 170 s
（晚间双车道负载下；低负载按 ~0.75× 估），均 15–17 GB 峰值——建议三件
单独窗口跑；其余 19 件 3–9 s。

## 遗留 / 后续

- 与 `lpIneqStatement_099` 的根接线仍未做（同基线遗留，单叶范围外）。
- 固定二进制网格表示（任务书标注的后续项）与 DAG/hoist（另一车道）正交；
  本 A/B 表明后者才是内核时间的攻击面。
- `Probe*.lean` 计时探针不进 patch（快照 `src/` 内保留）。
- 自适应阶梯当前硬编码 96/128/256 三档；镜像显示该树全部 124 叶最小可闭
  精度 = 96（叶 0 甚至 k=12 可闭）——若未来要下探 64/48 档，镜像先行、
  每档重导 bracket 即可，检查器无需再改。
