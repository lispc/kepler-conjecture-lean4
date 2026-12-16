# DELIVERY — `ox-prep-leaf-channel-probe-w1`

> 零 Lean 数值/archaeology 车道（2026-12-04，编排者派发；回答用户
> 「两叶能做到吗？几百叶太慢」）。工作目录 `/tmp/ox-prep-leaf-channel-probe-w1/`；
> 快照 `~/c17_backup/lane_snapshots/ox-prep-leaf-channel-probe-w1/`。
> 主仓 tracked **零改动**；未跑 `lean`/`lake`/`build`/`auto_gate`/地图仪器。
> 全部 Python `-I` + `nice -n 19`，单进程。

## §0 判词（钉对象）

**`TWO-LEAF`（affine/centered 通道；当前 kit 不可用）**：

- 对象：`n1_i7` 两个 prep 叶（x2 在 `i7Cut = 5908260709/1250000000` 切开）+
  `n1_i30` 单叶；每叶盒 = Lean x 盒有理外包的 `sqrt` 像（`out/boxes.json`）。
- **每叶一棵 5 节点树：4 `mono` + 1 `pass`**，**零 glue 分段**；
  `y2,y3,y5,y6` 全宽单调增（完美通道余量 `+0.023…+0.113`），坍缩到 `lo` 面；
  `y4` 在该 2 维面单调减（`+0.105…+0.169`，0 段）；`y1` 变号但**不需要 mono**：
  直接在 `(y1,y4)` 面 `pass`，slack `+1.8e-3 / +4.0e-2 / +3.3e-4`。
- **prep 切分本身不需要**：同一棵树在整债盒 `i7_root` 上也通过（pass slack
  `+1.803e-3`）。⇒ 每债 **1 张证书**就够；「2 叶」是上界。
- **所需通道**：第一个 `mono` 节点的 Hessian 全箱包络 ≤ **1.77–2.14×** 真包络
  （centered 通道实测用 **1.23–1.48×**，余量 1.3–1.6×）；`pass` 的点值/点梯度
  精确，对 H 膨胀不敏感（i30 H×3 slack 仍 `+1.54e-4`）。
- **当前 kit：0/3 盒能构造**（i30 `sqrt(Δ)`、i7 两叶 `inv(sqrt(4x1Δ))` 的 VB
  跨 0，需收紧 1.044× / 4.01× / 6.24×）。能在 k=4 子盒构造时，同盒 Hessian
  相对膨胀 **30–791×**，且 k=4→8 只降 2.2–3.6× ⇒ 分裂救不了（≥10^5 点胞/债）。
  **「几百叶」对 kit 路线是低估。**
- **主缺件**：sound 的全箱 Hessian 包络（及其 `∂³` 支撑）。plain 自然
  区间 `∂²F` 比真包络宽 **228–37,396×**，`∂³F` ~10^5–10^6 绝对量；centered
  通道是**数值**（`∂³` sup 为采样），不是 Lean 证书。

**`FULLBOX-GUARD: kit FAIL / affine PASS（采样）；sound 版 i7 PASS、i30 差 6.4`**
- kit：`i30` 全陈述盒 `Δ` VB `[-12.75, 597.51]`（需 **1.044×**）；
  `i7_leafL/R` 的 `inv(sqrt(4x1Δ))` VB `[-243.3,405.1]` / `[-455.0,628.7]`
  （需 **4.01× / 6.24×**）。
- affine（采样 `sup|H_Δ|`）：`Δ` centered 包络 `[77.2,449.4]` / `[82.7,524.9]` /
  `[31.7,553.1]`（三盒 lo>0）；`4x1Δ` 包络 `[1.87e3,1.14e4]` /
  `[2.01e3,1.33e4]` / `[8.05e2,1.42e4]` 正 ⇒ `sqrt`/`inv(sqrt)` 可构造。
- sound 版（自然区间 `sup|H_Δ|`）：`i30` `[-6.39,591.15]`（FAIL by 6.4；
  只需 `HΔ` 自然区间再紧 5.6%：503→≤475，真值 419），`i7_leafL/R`
  `[54.65,471.93]`/`[54.70,552.93]` PASS。
- 一阶（只用梯度）路线**也失败**：`∂F` 自然区间 451–4.8e4× 真区间宽、不定号
  ⇒ 「用一阶 mono 绕过 Hessian」的捷径不存在。

> 不作数学 NO-GO：这是「当前表示/当前引擎/当前盒」的通道缺口，不是原命题。
> 不外推到 107 全量（样本 3 盒；§8.4）。

## §1 交付物

| 文件 | 内容 |
|---|---|
| `PREP-LEAF-CHANNEL.md` | 主报告（方法/全部表/判据/缺件/采样边界） |
| `out/leaf_channels.tsv` | 逐叶逐轴：g 范围、真 H rad、perfect inc/dec、点 g、centered rad/inc、allowed/used 倍率、kit k=4 rad/ratio、mono-only 段数、pass slack、Δ guard |
| `out/boxes.json` | 三个 y 盒（50-dps sqrt，1e-12 外向有理）+ i7_root |
| `out/truth.json` | 50-dps 真值 g/H/Δ 采样包络 + perfect margins |
| `out/face2d.json` | `(y1,y4)` 2 维面：g1/g4、H11/H14/H44、mono 段数、y4 dec 余量 |
| `out/kit.json` | kit 构造状态/首个失败 guard/区间、k=4 slack·max\|e\|·dPB、Δ VB |
| `out/k4truth.json` | k=4 同盒真值 rad 与 kit 比值 |
| `out/scaling.json` | k=4 vs k=8 的 kit 相对膨胀（分裂收敛性） |
| `out/affine.json` | centered H 包络、ratio、mono 余量、2D pass |
| `out/sim.json` | 4 mono + pass 树逐节点（`used`/`allowed` 倍率、slack） |
| `out/guard.json` | Δ/sqrt FULLBOX-GUARD（kit vs centered） |
| `out/sound_gap.json` | 自然区间 `∂²`/`∂³` 的 sound 缺口 |
| `probe/*.py` | 全部复跑脚本（`run_all.sh` 一键） |
| `probe/lib/`, `probe/va/` | **只读复制**的 kit（`jet6_v2`/`emit_gamma4`/`emit_f`/`adprobe`）与 daglib（variantA） |
| `logs/` | `01_boxes … 10_ad3` 全量输出 + `run_all.out` |
| `SHA256SUMS` | 全快照（0 symlink） |

## §2 关键数字（全部实测，复跑见 §4）

| 项 | 值 | 出处 |
|---|---|---|
| 盒 | i7 叶 y1,y4 ∈ [2.4634995,2.52]，y2 ∈ [2,2.1741]/[2.1741,2.4635200]，y3,y5,y6 ∈ [2,2.4635200]；i30 y1 ∈ [2.52,2.53635]，y4 ∈ [2.6181,2.6508] | `out/boxes.json`, `logs/01` |
| 完美通道 | y2..y6 inc OK：leafL `+0.113/+0.032/+0.053/+0.034`；leafR `+0.043/+0.024/+0.047/+0.032`；i30 `+0.0626×4`；y1,y4 FAIL | `out/truth.json`, `logs/02` |
| y4 @2D 面 | mono dec，余量 `+0.169/+0.149/+0.105`（**0 段**） | `out/face2d.json`, `logs/04` |
| y1 @2D 面 | 变号；纯 mono 需 ≥22/12/31 段（网格分辨率下界）⇒ 改 `pass` | 同上 |
| 2D pass slack | `+1.803e-3 / +3.994e-2 / +3.264e-4`（i7_root 同 leafL） | `out/sim.json`, `logs/06` |
| kit 构造 | 0/3；i30 `sqrt(Δ)` VB `[-12.75,597.5]`；i7 `inv(sqrt(4x1Δ))` VB `[-243,405]`/`[-455,629]` | `out/kit.json`, `logs/03` |
| kit k=4 | slack `-1.026/-0.206/-2.861`；max\|e\| `64.1/8.4/97.1`；dPB 全 FAIL | 同上（与 pilot 逐位一致） |
| kit 同盒膨胀 | leafL 145–347×，leafR 30–74×，i30 389–791×；max\|e\| 比 61×/8.3×/84.9× | `out/k4truth.json`, `logs/08` |
| kit 分裂 | k=4→8 比值降 2.2–3.5×，仍 12.9–105× | `out/scaling.json` |
| centered H | cent/true = 1.06–2.41×（中位 ~1.25–1.55） | `out/affine.json`, `logs/05` |
| 所需通道 | 首节点 allowed = 1.77×/1.86×/1.94×/2.14×（i7_root/leafR/leafL/i30）；used = 1.34/1.26/1.23/1.48× | `out/sim.json` |
| Δ guard | kit：i30 need 1.044×（FAIL），i7 叶 Δ 过但 inv 4.01×/6.24×（FAIL）；centered Δ 下界 31.7–82.7 > 0（PASS） | `out/guard.json`, `logs/07` |
| sound 缺口 | `∂²` 自然区间 228–37,396×；`∂³` 宽 7.7e4–3.3e6 | `out/sound_gap.json`, `logs/09` |

## §3 与任务判据对照

| 任务 | 状态 |
|---|---|
| 1. 重建 3 盒 + 50-dps g/H + perfect margin + y1/y4 段数 | **完成**（§3/§4 of report；段数：y4=0，y1 ≥22/12/31 但改 pass 后不需要） |
| 2. kit 同盒 dPB/slack/max\|e\| + 膨胀倍率 | **完成**（0/3 构造；k=4 全量；同盒 30–791×；纠正 pilot 的 170× 口径） |
| 3. centered/affine 通道 + 所需倍率 | **完成**（cent 1.06–2.41×；required 1.77–2.14×；整树 3/3 数值通过；sound 缺件量化） |
| 4. 判词三选一 | **TWO-LEAF**（affine；不依赖 prep 切分，1 证书/债） |
| 5. `PREP-LEAF-CHANNEL.md` + `out/leaf_channels.tsv` + `DELIVERY.md` + 快照 | **完成** |
| 补充（协调者）：Δ/sqrt 包络 kit vs affine | **完成**（`FULLBOX-GUARD: kit FAIL / affine PASS（采样）；sound 版 i7 PASS、i30 差 6.4`） |

## §4 复现

```
cd /tmp/ox-prep-leaf-channel-probe-w1/probe
./run_all.sh                 # 01_boxes … 10_ad3，日志 logs/
python3 -I make_tsv.py       # out/leaf_channels.tsv
```
依赖：python3（3.14 实测）+ mpmath（user site 3.9 路径，脚本内 `sys.path.insert`）。
无网络、无 lean、单进程。

## §5 纪律核对

- 主仓 tracked 零改动（`git status --porcelain` 只有车道前既有的 ` M docs/...`）；
  只在 `/tmp/ox-prep-leaf-channel-probe-w1/` 写；快照 0 symlink。
- 零 `lean`/`lake`/`build`/`auto_gate`/地图仪器；本车道不产出 Lean，故零
  axiom/sorry/native_decide 风险面。
- 只读引用：`reference/`（HOL/Isabelle lmfun 语义）、`OxPrepCoverInstances.lean`
  @ `ad596d62a`、快照 `ox-mtaylor-mono-glue-pilot-w1` / `ox-variantA-probe-w1` /
  `ox-prep-cover-pilot-w1`、`/tmp/ox-valuedag-pilot-w1/probe`（复制）。
- 每个数字带复跑脚本（§4）与 `out/*.json`；采样边界写死在报告 §2/§8.4；
  未把预算写成数学 NO-GO；未外推 107。
- 未设 agent 超时。
