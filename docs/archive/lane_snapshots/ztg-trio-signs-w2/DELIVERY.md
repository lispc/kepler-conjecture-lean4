# DELIVERY — ztg-trio-signs-w2

日期 2026-11-28。车道 `/tmp/ztg-trio-signs-w2/`（开工基线 repo HEAD **`fdc92a30`**，main clean；
收线时 main 已前进到 **`c385ab8e`**——`patch.diff` 只**新增**两个文件，
在 `fdc92a30` 与 `c385ab8e` 上都 `git apply --check` PASS；
worktree 只在 `/tmp`，主仓 tracked **零改动**，收线 `git status --porcelain` = **0 行**）。
产物快照 `~/c17_backup/lane_snapshots/ztg-trio-signs-w2/`
（`DELIVERY.md` `Evidence.md` `SHA256SUMS` `patch.diff` `lean/` `recon2/` `logs/`）。

## 0. 判词

**PARTIAL，但把两条路都钉死了，并留下可用的模板 + 条件桥 + 一条已闭的证书。**

| # | 结果 |
|---|---|
| 1 | **簿记缺口已修并升级成模板**：前车道卡死的 `inBox → boxMem` 16 路 `linarith` **整段作废**；改用 in-tree 的 `HullTreeC.covers_point`（`Kepler/Interval/HullTreeC.lean`，主树已有）。覆盖论证 = 精确二分树 + 每叶 `checkPosTMHullC ... := by decide` + 一次 `coversB = true` 的 `decide`；`boxMem` 只剩**一个 root 盒**的 12 个有理不等式。 |
| 2 | **vol 分量证书在【全 `1 0 0 0` 盒】上闭合且已内核验收**（不是前车道的 `y1,y3 ≤ 2.52` 窄区）：`ztgVolY2_y6/2·√Δ ≤ −1/5`，512 叶 / 895 节点多项式，**RC=0 / 0 error，全标准三，无 `sorryAx`**；56.6 分钟内核 / 8.34 GB。 |
| 3 | **推翻前车道的「4 片模块化落地形态」**（本车道最重要结论）：各片独立取矩形上界，**32 个 region/分支里 24 个不闭合**（最大 +4.10）。`vol` 与 `SD` 强负相关，分开取界损失 2–7。合并 `vol+SD` 的分子 ≥ 1.6×10⁵ 单项式 ⇒ 本机不可行。 |
| 4 | **8 条符号义务全部为真**（数值确证，最紧余量 `+0.2710`）⇒ `ZtgTrioSigns` 成立，缺的只是证书成本。 |
| 5 | 交付**条件桥** `ZtgTrioScaledSigns → ZtgTrioSigns → 3 条债`（内核 RC=0，六条全标准三，无 `sorryAx`）。下一车道只需证 8 条 **scaled（无根式）** 义务。 |
| 6 | **Assembly 未动**（D3 仍 hold）；三条债 `#print axioms` 与基线**逐字相同**（删除面 0）。 |

## 1. 交付物

| 文件 | 行数 | 状态 |
|---|---|---|
| `lean/ZTGTrioSignsCert.lean`（生成） | 1,710 | **RC=0 / 0 error**，八条全 ⊆ `[propext, Classical.choice, Quot.sound]`，见 §2 |
| `lean/ZTGTrioSignsBridge.lean`（手写） | 139 | **RC=0 / 0 error**，六条全 `[propext, Classical.choice, Quot.sound]` |
| `recon2/`（10 个脚本） | — | 奇偶正规形 / 多项式 / 树形 / 精确二分 / 测量 / 生成器 |
| `patch.diff` | 两个**新文件** | `git apply --check` 通过；主仓未改 |

## 2. `ZTGTrioSignsCert.lean` 的验收

`/usr/bin/time -l nice -n 19 lean -o out/ZTGTrioSignsCert.olean`：

**RC=0 / 0 error；3,396 s（56.6 min）墙钟；峰值 RSS 8,342,224,896 B = 8.34 GB；
olean 9,105,128 B；源码 1,710 行 / 1.06 MB**（`logs/ZTGTrioSignsCert.log`）。

```
'Kepler.Text.ztg1000_rat_bounds'     depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.volScaledExpr_6_eval'   depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.volTree_6_covers'       depends on axioms: [propext, Quot.sound]
'Kepler.Text.volTree_6_box'          depends on axioms: [propext, Quot.sound]
'Kepler.Text.volScaled_6_pos'        depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.volRoot_6_mem'          depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ztgVolY2_y6_scaled_le'  depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ztgDTrioSecond_y6_nonpos_of_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
```

八条全部 ⊆ `[propext, Classical.choice, Quot.sound]`，**无 `sorryAx`**。

证书内容：

* `volScaledExpr_6`：`−24·Δ − 5·Num_y6` 的 `IExpr 6`，**0 sqrt / 0 div / 全 dyadic
  整数系数** ⇒ `TMParams.empty` 直接适用。
* `volTree_6 : HullTreeC 6 volScaledExpr_6`：**512 叶 / 511 节点**，分裂维序列
  `[0,2,0,2,1,3,4,5,1]`（逐次精确二分；`y1` 4 份、`y3` 4 份、`y2/y4/y5/y6` 各 2 份）。
* `volTree_6_covers : coversB = true`：`splitOKB` 层**一次** `decide`。
* `volRoot_6_mem`：12 条有理不等式。
* `ztgVolY2_y6_scaled_le`：**`ztgBox 1 0 0 0 y → (ztgVolY2_y6 y / 2)·√Δ ≤ −1/5`**。
* `ztgDTrioSecond_y6_nonpos_of_scaled`：`f''·√Δ ≤ 0 → f'' ≤ 0`。

引擎预演（`tmexact`，bit-exact 复刻 `evalTMHullD2`）的叶子数阶梯（`v0 = −1/5`）：

| 分裂计划 | 叶数 | 失败叶 | 最坏 `loBound` |
|---|---|---|---|
| `[0,2,0,2,1,3,4,5]` | 256 | 39 | −2249 |
| `[0,2,0,2,1,3,4,5,1]` | **512** | **0** | **+5154** |
| `[0,2,0,2,1,3,4,5,1,3]` | 1024 | 0 | +4302 |

**成本实测（重要）**：1024 叶版本在本机跑 **57 分钟 CPU 仍未结束**（被 harness 收线）；
512 叶版本 **56.6 分钟**收线 ⇒ 内核 `decide` 的吞吐约 **135 node-evals/s**
（512×895 = 458k → 3,382 s user），比 Python 探针慢一倍。
**后续车道的叶子预算：每 500 叶 × 900 节点 ≈ 1 小时内核**（≈ 8 GB RSS）。
`24 region × 4 片` 的 96 张如果都用这个载体，合计 ~100 小时内核 ⇒ 载体本身要换。

## 3. `ZTGTrioSignsBridge.lean` 的验收（已亲跑）

```
'Kepler.Text.nonpos_of_mul_sqrt_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.nonneg_of_mul_sqrt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ztgTrioSigns_of_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.nliRestZTGIJCF4_1_0_0_0_of_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.nliRestZTGIJCF4_0_0_1_0_of_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.nliRestZTGIJCF4_0_0_0_1_of_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`ZtgTrioScaledSigns` 就是**全部剩余数学内容**的清单（8 条 scaled 义务）。

## 4. 下一车道（按本车道实测排序）

**不要走「4 片独立矩形界」。**

1. **`SD` 段是唯一的墙**：`ztgDSolY2_6·√Δ` 的分母只有 5 个正因子
   （`2048·y1³·y2³·y3·Δ³·upsX(0,1,5)²`），但分子 **40 206 单项式**；
   `ztgDVol4f2_i` 的 SD 段是 4 个这样的和。⇒ 必须先找 `DihY2` 的**结构恒等式**
   化简。**AGENTS §8：先考古 `reference/flyspeck`（HOL `dih_y`）/ `reference/afp-flyspeck-tame`**
   ——原版用的是 `vol`/`sol` 的对称组合，很可能存在把 12 个 `DihY2` 折叠成
   2–3 个的恒等式。这是唯一可能把 `SD` 拉进预算的方向。
2. **本模板可直接复用**，逐 slot 复制：`gen_lean.py SLOT V0 PLAN OUT`
   （slot 1/3/5 的 vol sup 分别是 −3.466 / −3.453 / −2.164，`v0 = −1/5` 都成立；
   region 相同 ⇒ 512 叶即可，每张 ≈ 15 分钟内核）。
3. **TM 误差是硬瓶颈**：`err = Σ_nodes W0f·W0g`，随节点数线性、随盒宽二次下降
   （实测 16→729 叶只把 `vol` 的误差从 5.8e4 压到 3.1e4，近线性）。
   任何新载体先按 §2 的叶子预算算成本。
4. **`f'` 两条（`y2mono`/`y4mono`）还没做**：`f'·√Δ` 的奇偶正规形本车道没验证
   （`treepoly.scaled` 会因 parity 偶数而抛错则说明需另找载体）。
   数值上 `f'·√Δ ∈ [+0.271, +5.35]`，最紧余量 `+0.2710`。

## 5. 三条债的状态（未变）

```
'Kepler.Assembly.nliRestZTGIJCF4_1_0_0_0' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Assembly.nliRestZTGIJCF4_0_0_1_0' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Assembly.nliRestZTGIJCF4_0_0_0_1' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

与基线逐字相同；删除面 0；Assembly 未动（D3 仍 hold）。

## 6. 纪律自查

* 主仓 tracked 零改动；`patch.diff` 只含**两个新文件**，`git apply --check` 通过
  （已亲跑；`git status --porcelain` = 0 行）。
* ≤1 lean 并发；`nice -n 19`；起编前 guard：`pressure = 1`、lean 0 个。
* 复制式池（`cp -Rc`），`find pool -type l` = **0**；不跑 `lake build`、不跑地图仪器。
* 两文件内 `sorry`/`axiom`/`native_decide`/`admit` 词元 = **0**；未改任何现有陈述/定义。
* 未设任何 agent 超时；无 subagent。

## 8. 最终数字一览（亲跑）

| 件 | `#print axioms` | 成本 |
|---|---|---|
| `ZTGTrioSignsCert.lean`（1,710 行 / 1.06 MB） | 八条全 ⊆ `[propext, Classical.choice, Quot.sound]`（`volTree_6_covers`/`volTree_6_box` = `[propext, Quot.sound]`） | **RC=0 / 0 error；3,396 s / 8.34 GB**；olean 9,105,128 B |
| `ZTGTrioSignsBridge.lean`（139 行） | 六条全 `[propext, Classical.choice, Quot.sound]` | RC=0 / 0 error；4.2 s / 5.87 GB |

**零 `sorryAx`、零新 `axiom`/`native_decide`、零删除。** Assembly 未动。

## 7. 复现

```sh
mkdir -p /tmp/<lane>/pool
cp -Rc <repo>/lean/.lake-432/build/lib/lean/. /tmp/<lane>/pool/
rm -f /tmp/<lane>/pool/shadow/Kepler/{Final,Assembly}.olean \
      /tmp/<lane>/pool/shadow/Kepler/LP/{ColMajor,Cert}.olean
find /tmp/<lane>/pool -type l | wc -l        # 0
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.32.2
PKGS=$(for d in <repo>/lean/.lake-432/packages/*/.lake/build/lib/lean; do printf "%s:" "$d"; done)
export LEAN_PATH="/tmp/<lane>/pool:${PKGS}$TC/lib/lean"
nice -n 19 $TC/bin/lean -o out/X.olean lean/X.lean
cd recon2 && python3 gen_lean.py 6 -1/5 "0,2,0,2,1,3,4,5,1" ../lean/ZTGTrioSignsCert.lean
```
