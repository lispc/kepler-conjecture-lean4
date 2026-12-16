# DELIVERY — BIXPCGW 残叶攻坚下一波决策

日期: 2026-10-23. 结论基于本快照内的实测数据；推断/未跑见文末。

## 1. go / no-go

### NO-GO: 继续 TM / mono 作为本 case 主攻
- 全案 200k 节点：`--tm` 216 次尝试 0 有效（guard 跨 0）；
  `--tm --ite-hull2` 162,015 个有效模型、**0 闭合**；`--tm-fixed` 下 200,000
  次尝试仍是 0 闭合。TM 在本案的失败不是“模型不够紧”，是“模型有效但
  loBound 不够正”，且 hull 把 guard 两支并起来后结构性地肥。
- 残叶盒样本：`--tm` 叶数 68,410→63,141（1.08×）；
  `--tm-tight`/`--tm-div2` 0 改善；`--ite-hull2` 反而只 1.04× 且慢 5×。
- `--mono-tree --mono-dom-rung-keepconst=128` 是 emit_lean 的 Lean 证书发射
  变换，不减少 bb_arb 叶数；gen-9 实测 BIX kd 根 d2/d3 的 case 覆盖率 0%
  （根 8/8 guard-straddle），251k 叶 ≈148 CPU-days。对“让 134,788 盒消失”
  没有直接作用。

### GO: guard 面感知切分 + 多项式子式紧致化（下一波主线）
- `--tm --ite-hull2 --gsplit2` 在残叶 100 盒上：叶数 68,410→**48,936
  （1.40×）**，节点 1.40×，wall 178 s（比 hull2 单开快 1.9×）。这是本波
  唯一 >1.2× 的杠杆，且方向与根因一致（guard 跨 0 是 100% 盒子的第一道门）。
- 根因 census：23 个最硬盒 × 28 个变量分母，**真实符号变化 0/644，
  区间符号丢失 109/644（16.9%）**。因此下一步应优先做**纯多项式子式的
  sound 紧致求值**（centered form / affine arithmetic / 精确二次型界），
  而不是继续优化 atan/Taylor 或 sqrt 的区间端点。
- 具体建议（按性价比排序）：
  1. **C 侧多项式 centered form（~500–800 行）**：识别 RPN 中的纯多项式
     子式（本 case 的 28 个行列式 guard/分母/radicand 因子），在盒中点算
     精确梯度 + 二阶 Hessian 界，返回 `f(c)+∇f·δ ± ½Σ|H_ij|w_iw_j`。
     我们的 Python 预演（box 0）把 D 的区间从 [-17.11,53.33] 收窄到
     [-2.69,38.91]（宽度 66→42，仍有跨 0，但已显著）。
  2. **导向 guard 面的切分（gsplit2 强化）**：gsplit2 目前只用首个 guard 的
     7 维敏感度；可改为对 guard 的梯度做精确有理计算，或对多个 guard 取
     最大收缩维，预期把 1.40× 推到 2×+。
  3. 若 1+2 仍不够，再考虑 BBTreeGD/域切分（按 guard 符号分支生成子树），
     而不是继续在裸区间上二分。
- 判定门槛：先在 `resid336` 上要求 ≥3× 叶数削减且 100 盒全闭合；再上
  21 个 FLINT 前沿盒；最后才谈全案。

### 备选：挂起等强机器
- 若下一波不做多项式紧致化，则本 case 应**挂起**：HEAD bb_arb 在 1M 节点
  仍有 21 个未闭合盒；按残叶样本的硬度分布，全案闭合估计需要 ≥1e10 节点
  （~百 CPU-小时量级到千 CPU-小时），且 Lean 证书层还有 rung/out 粒度问题。
  单纯加机器只能线性买时间，买不到算法。

## 2. 精确断点

| 对象 | 命令 | 结果 |
|---|---|---|
| 全案 HEAD 基线 | `--max-nodes 1000000` | rc=2, 21 pending |
| 全案 HEAD 基线 | `--max-nodes 200000` | rc=2, 9 pending |
| 最硬 21 盒的派生 336 盒 | 每盒 `--max-nodes 20000` | 23/336 未闭合 |
| 100 盒子集 | 同上 | 6 未闭合；`--gsplit2` 仍 5 未闭合 |
| Lean repair | pinned rung (12,-64) | 历史记录 8 轮 STUCK；本机未能复跑 |

断点实体：`samples/pending21.json`（1M 节点前沿）、`samples/resid336.json`
（21 盒 × 16 子盒）。

## 3. 关键数字（一眼版）

- 种子证书: 70,870 叶 / 141,739 节点（pre-960 二进制，逐数字复现）。
- HEAD 1M 节点: 21 pending；200k: 9 pending。
- guard 跨 0: artifact 叶 100%，残叶盒 51.5%；div/sqrt 跨 0: 残叶盒 21.7%。
- 硬盒符号 census: 0 真实跨 0 / 109 区间丢符号 / 535 定号。
- TM+hull 全案: 162,015 valid, 0 closed (200k nodes, 1108 s)。
- 残叶 100 盒: bare 68,410 叶；TM 63,141 (0.923×)；hull2 65,978 (0.964×)；
  **gsplit2 48,936 (0.715×)**。
- 边界对齐切分: 97,530 叶（比 baseline **+42.6%**，负结果）。
- rung N=12 模型: 18% fail；N=128: 9%；裸 arb: 7.5%。

## 4. 诚实性声明

**实测**：以上所有数字；诊断二进制默认路径逐字节回归；
`evalFill`/`sqrtI`/`arctanI` 源码事实；70,870 证书复现。

**推断**：原始 134,788 盒与 resid336 同属“多边角点 + 行列式符号丢失”类
（原始清单缺失，无法逐盒对齐）；历史零收敛是“符号丢失 + 固定 rung 12”
叠加。

**未跑**：原始 134,788 盒 Lean 重放；全量 206,120 叶重建；centered-form
C 原型；mono-tree 的 Lean 端到端；gsplit2 200k 全案完整跑（>1 h 后 kill，
无闭合迹象）。

## 5. 快照内容

```
DIAGNOSIS.md       病因分型与证据链
EXPERIMENTS.md     表 + 命令 + 结果 + 日志索引
DELIVERY.md        本文件
PROGRESS.md        滚动进度
MD5SUMS            所有文件校验
samples/           固定盒清单（artifact 2000/500、pending21、resid336、
                   strat360、corner60、subcases index）
patches/           bb_arb_diag.patch + 编译/回归说明
scripts/           复现脚本（boxlib/repair_proxy/subexpr/classify/boundary/...）
logs/              关键运行日志与结果 JSON
```
