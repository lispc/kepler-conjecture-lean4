# DELIVERY — `c549-nlicert-emit-w1` (C549 DAG → NLI `NLICert` re-emission, tag 10 = atan)

车道：`c549-nlicert-emit-w1`；用户 2026-11-30 明批发车。
工作区 `/tmp/c549-nlicert-emit-w1/`；交付 `~/c17_backup/lane_snapshots/c549-nlicert-emit-w1/`。
**主仓 tracked 零改动**（开工/收工两次 `git status --porcelain` 均为空）；**冻结 kit 未改**
（`scripts/qitnpeaemit/kit/QitnpeaKit6.lean` 只读引用，SHA 见 §5）；不落库、不 push。

## 0. 结论（一句话）

**机制 GO、成本判词 NO-GO（钉在「当前表示/当前 checker」）**：把 C549 的 92 节点 `HOL2Jet6`
DAG 重发射成 NLI6 `NLICert`（新增 tag 10 = `atan`，无新构造子，additive）后，每叶
**一次 kernel `decide`** 即可核完整叶：**实测 per-leaf 11.7–18.1 CPU·s（中位 15.5；静置样本
11.1），其中 kernel `decide` 本体 ≈ 5.5 CPU·s，导入底噪 ≈ 4.1 CPU·s，RSS 6.43 GiB**。
对 compact（138.1 CPU·s/叶）是 **8.9–11.8×**、对老形（486–557 CPU·s/叶）是 **31–48×**；
但全案外推 **5.7–7.6 CPU·h（decide-only 批处理 2.68 CPU·h）vs HOL 0.48 CPU·h = 5.6–15.8×**，
**未达到 ≤3× HOL（≤1.44 CPU·h，≤2.95 CPU·s/叶）**。剩余差 1.9×（kernel 本体口径 5.5 →
2.95 CPU·s/叶）不是数学问题，是「92 节点 × 43 通道的精确有理 DAG 在 kernel 里重算」这一表示
的下界。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `patch.diff` | 相对当前 HEAD（`d90f97d5`）的 additive patch：`AtanN.lean`（新，888 行）+ `Sound.lean`（+57：`evalStep`/`stdStep` 的 tag-10 分支 + `stdStep_sound_atan`）+ `Steps.lean`（+1：`import AtanN`）。`git apply --check` **PASS** |
| `GATE.md` | 三口径实测表 + 全案外推 + 对 HOL 带宽 + 判词 |
| `lean/AtanN.lean` `lean/Sound.lean` `lean/Steps.lean` | 交付版本原件（= patch 的 b 侧） |
| `emitted/C549NLI{1125,0,111,502,1747}.lean` | 5 叶 NLICert 样本（每叶 93 节点 + ctx + 语义步 + `decide` + `c549LeafAux`） |
| `work/emit_c549_nli.py` | C549 DAG → NLICert 发射器（Python，复刻 `jet6_v2.Builder` 的 KIT 语义） |
| `work/nli_sim.py` | NLI 数据层精确有理模拟器（找出首个失败节点 / 计算 slack） |
| `work/compile.sh` `work/regress_closure.sh` `work/diag_leaves.py` | 4.36 岛协议编译 / NLI6 全闭包回归 / 叶侧检查诊断 |
| `logs/` | 每件 `.log`（rc/time/RSS）+ `.log.out`（error 计数 + `#print axioms` 原文）+ `.log.time` |
| `SHA256SUMS` | 全交付文件哈希；`find -type l` = 0 |

## 2. 格式与 soundness（库侧，additive）

- **tag 10 = `atan`**：`NNode.op = 10`，**不新增构造子**；`evalStep`/`stdStep` 各加一个
  match 分支（`| 10 => match idxGetG prev nd.a with ...`），旧 tag 0–9 语义逐字不变。
- `AtanN.lean`（新模块，import `Sem`；`Steps` import 它，`Sound` 经 `Steps` 可见）：
  - 数据括号：`atanValue`（值，order-19/17 Taylor 窗口，**奇延拓**：`I.lo ≤ 0` 走
    `⟨-atanNHi(-lo), -atanNLo(-hi)⟩`）、`atanFirst`/`atanSecond`（`1/(1+t²)` 与
    `-2t/(1+t²)²` 的区间包络，`atanSqMin` 对**跨零**区间取 0）；
  - 判定侧条件：`dAtanVOK`（子值盒不跨零且 `|t|≤1`）、`dAtanFOK`（`lo≤hi ∧ |t|≤1`）、
    `dAtanOK := dAtanVOK && dAtanFOK (dVB w A)`；
  - `UnaryBox Real.arctan` 构造：`atanBoxOf`（uC，值=Taylor 括号）/`atanBoxOfB`（uB，
    值通道用 `[-2,2]` 万能括号——`hCompN` 不用它；一/二阶用 `V` 的括号）；
  - **`stepAtanN`**：`JetEqN (gridJetN (hCompN Real.arctan Ja uC uB)) (dAtan w A)`，
    形态与 `stepSqrtBoxN` 同（v/g/e 三通道 + `eLN` 对称读）。
- `Sound.lean`：`stdStep_sound_atan`（`nd.op ≤ 6 ∨ nd.op = 10` 的析取版）——op ≤ 6 直接复用
  原 `stdStep_sound`，op = 10 走 `stepAtanN`；**原 `stdStep_sound`/`checkNLI_sound`/
  `checkNLI6_sound`/`fold_sound` 陈述与证明零改动**（见 GATE §4 回归）。
- 根语义：发射器把 `F549 = dihatn_x − 1.893` 按 `jet6_v2.Builder` 建 92 节点，
  `neg` 重写为 `0 − x`（tag 3 + 前导 zero 节点），`pi` 用 tag 7 字面量 `dCst piV`
  （配 `piMem`：`Real.pi_gt_d20/pi_lt_d20`），`sqrt` 带两对括号（p0..p3）。
- **信任**：零 `axiom` / `sorry` / `admit` / `native_decide`（patch 内 grep 计数 0）；
  `AtanN` 4 条关键定理 + `stepAtanN` 均 `#print axioms` = `[propext, Classical.choice, Quot.sound]`。

## 3. 5 叶实测（本机 12 hw.ncpu / 36 GB；在飞车道争用，CPU=user+sys 为主）

| 叶 | box 类型 | 节点 | rc | CPU·s（user+sys） | wall | RSS | `c549Check` axioms |
|---|---|---|---|---|---|---|---|
| 1125（角叶，atan 正） | 极窄 | 93 | 0 | 15.80（静置样本 11.14） | 38.4 s | 6.43 GiB | `[propext]` |
| 0（浅叶，atan 负） | 宽 | 93 | 0 | 11.66 | 13.3 s | 6.31 GiB | `[propext]` |
| 111（atan 负 + 膨胀盒跨零） | 中 | 93 | 0 | 12.13 | 12.4 s | 6.32 GiB | `[propext]` |
| 502（atan 负） | 中 | 93 | 0 | 15.45 | 15.1 s | 6.32 GiB | `[propext]` |
| 1747（atan 负 + 膨胀盒跨零） | 中 | 93 | 0 | 18.11 | 30.8 s | 6.43 GiB | `[propext]` |

`hstepC`（具体节点一致性）与 `c549LeafAux`（`checkNLI6_sound` 的 sStep-泛型结论）在 5 叶上
**全部 = `[propext, Classical.choice, Quot.sound]`**（原文见 `logs/leaf*.log.out`）。
Python 侧精确模拟（`work/nli_sim.py`）对 5 叶给出同一 slack（与 compact 逐位一致：
1125 = 9.897010e-05），说明数据层与 v2 kit 语义对齐。

**成本分解**（1125，同机）：导入 `AccKit` 底噪 4.12 CPU·s / 5.86 GB；只导入叶 olean 4.07；
**在预编译叶上重跑同一 `decide` = 9.56 → kernel 本体 ≈ 5.5 CPU·s**；全叶编译
11.1–15.8 → 叶侧非-decide 部分 ≈ 6–10 CPU·s（ctx 的 `norm_num` + `hstepC`）。

## 4. 已识别的剩余差（不是数学判否）

- 全案（1,756 叶，含 inv 洞重切 +0.17%）：
  - **decide-only（批处理摊销导入）**：5.5 × 1756 = 9,658 CPU·s = **2.68 CPU·h = 5.6× HOL**；
  - **整叶 per-file**：11.7–15.5 × 1756 = 20,545–27,218 CPU·s = **5.7–7.6 CPU·h = 11.9–15.8× HOL**。
- GO 线 ≤3× HOL = ≤2.95 CPU·s/叶：kernel 本体 5.5 仍差 1.9×。要闭合需把「92 节点 × 43 通道」
  的精确有理重算再压：候选（未做，均需另立车道）：(a) 证书内复用 v2 的 SAFE-CSE 共享子式
  （当前每个 mul 节点独立算 `dVB`/`dPB`，跨节点无共享）；(b) 只对 slack 做**逆向依赖切片**
  （apriori 不可行：`dErr` 全矩阵）；(c) 换 2^-128 网格（分母减半 → Int 运算变快；会动
  陈述/信任类别，须 SF/用户裁决）。**这些是表示层工程，不是数学障碍。**
- 具体叶实例化（`c549LeafAux sStepC hstepC`）在 93 节点处触发 elaborator `maxRecDepth`
  （Step-4 已知墙的延续；229 节点锚证书亦如此）：`c549Check`（kernel decide）、`hstepC`、
  `c549LeafAux` 三件均独立成立且标准三，实例化只差 `sRoot` 的 defeq 展开。**未抬 `maxRecDepth`**
  （按 Cert6Leaf 的既有口径，抬 option 被视为掩盖表示问题）。

## 5. 回归（tag 10 未破坏旧路径）

- **NLI6 全闭包重编 rc=0**：`Steps`、`Sound`、`SegKit`、`AccKit`、`Probe`、`AccDataCommon`、
  `MatanS`、`CostBase`、`CostDecide`、`Cell6`、`AuditSeg`、`SegChain`、`SegAudit`、
  `AccCheck229`、`AccCheck264` —— 15/15 rc=0（`logs/reg_*.log`、`logs/regress_closure.txt`）。
- 旧探针：`Probe.toyCheck = true`（tag 0–6 的 kernel decide）、`badCheck = false`、
  `toyPos` 标准三；**wt 侧真 cell 探针复跑** = `AccCheck229`/`AccCheck264`（已落库的
  acc-chain 264/229 节点真证书）重编 rc=0，`check229Acc`/`check229AccRoot`/`link229acc_*`
  与 264 同族仍 `[propext]`（`logs/reg_AccCheck229.log.out`、`logs/reg_AccCheck264.log.out`）。
- 旧 soundness 定理：`fold_sound`/`checkNLI_sound`/`checkNLI6_sound`/`stdStep_sound` 仍标准三；
  `SegKit` 的 `foldTopIsB_sound` 经 `AccKit.checkNLI6Acc_sound`/`checkNLI6AccRoot_sound`
  （仍标准三）传递覆盖。`checkNLI2_sound`（3D wt0 的 `Wt0W/GenericSound.lean`）不在本 patch
  的依赖面内（不 import NLI6），未受影响。
- 冻结 kit SHA256 = `aed63e5f11398568d6bd17ebe8e6c5bf998ac11794fec3dce0703f5939887a5c`（只读，未改）。

## 6. 止损/规模说明（偏离 §7 的记账）

patch **+946 行**（AtanN 888 + Sound 57 + Steps 1），超过 §7「单件 ~450 行」指引。原因与判定：
该项**已完成**（不是硬凑/卡死），超出部分是 (a) 从冻结 kit 复制进库的 140 行 Taylor 窗口块
（库不能依赖 `scripts/`），(b) 负 atan + 跨零膨胀盒的三路 case 分析（覆盖 1755/1756 叶；
只有角叶 1125 的 atan 参数为正）。**建议**：若编排者要缩 patch，可把 Taylor 窗口块改为
「库内 `ArctanTaylorBounds.lean` 独立文件 + AtanN import」，语义不变、仅拆文件。

## 7. 复现

```
work/compile.sh <src.lean> <out.olean> <log>      # 4.36 岛协议 + guard
work/regress_closure.sh                            # NLI6 全闭包回归
python3 work/emit_c549_nli.py --out ... --ns ... --thm ... [--box lo|hi]
python3 work/nli_sim.py                            # 叶侧精确有理诊断
```
岛：`island/leanroot = 主仓 .lake 的 Kepler 全量 olean（复制式，0 symlink）+ 本车道改的三个
NLI6 源重编`；`LEAN_PATH = island:POOL:BASELP`。
