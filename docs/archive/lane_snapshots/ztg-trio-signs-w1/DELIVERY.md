# DELIVERY — ztg-trio-signs-w1（PARTIAL：8 字段 0/8；pilot 链全通；三债未闭）

日期 2026-11-28。车道 `/tmp/ztg-trio-signs-w1/`（基线 repo HEAD **`5f4c405e`**，main clean；
worktree 只在 `/tmp`，主仓 tracked **零改动**，`git status --porcelain` = **0 行**）。
产物快照 `~/c17_backup/lane_snapshots/ztg-trio-signs-w1/`（`recon/` `logs/` `lean/`）。

## 0. 判词

**PARTIAL。`ZtgTrioSigns` 的 8 个字段一个都没有证出；三条债
`nliRestZTGIJCF4_{1_0_0_0,0_0_1_0,0_0_0_1}` 未闭（`#print axioms` 仍恰
`[propext, sorryAx, Classical.choice, Quot.sound]`，与基线逐字相同）；
删除面 0；Assembly 未动（D3 仍 hold）。**

但本车道交付两件**可复用、且已内核验收**的东西，把这条义务从"不知道该怎么做"
推进到"剩余工作全是机械的"：

1. **精确 recon（新增，已数值验收）**：8 个字段的 Lean 表达式被**机械解析**成 AST
   （`recon/leanarith.py` 直接解析仓库里的 `def` 正文，无手抄），并与独立高精度模型
   对表：6 条 `f''` 全部 **1e-51**（3 种 lmfun 分支组合 × 6 槽），2 条 `f'`
   **2e-8**（受系数区间端点限制）。这把"表达式到底是什么"钉死了。
2. **结构定理（新增，数值精确 + 已 Lean 化一部分）**：`f'' = √Δ · V`，
   **V 不含任何根式**（`U ≡ 0`，124 个采样点/角点精确为 0）。理由是每个分量的
   分母都是 `√Δ` 的**奇次幂**（`ztgVolY2 = N/(12Δ^{3/2})`、
   `g4dDihX = P/(√Δ·ups²)`、`ztgDihX2 = Q/(√Δ·Δ·ups²)`）。
   因此在盒上（`Δ > 0` 已证）**`f'' ≤ 0 ⟺ f''·√Δ ≤ 0`，而后者是无根式的有理式**。
   这条把"sqrt 闸门"（下面 §3 的致命障碍）整体消掉。
3. **pilot（已内核验收，链全通）**：dominant 分量 `(ztgVolY2_y6/2)·√Δ` 在
   region 1 上 `≤ -1/5`——**16 个 `checkPosTMHull ... := by decide` 全 PASS**
   （axioms `[propext, Quot.sound]`）+ IExpr 桥（标准三）+ 代数收口（标准三），
   整文件 RC=0 / 0 error / 30.8 s / 7.40 GB / olean 2.72 MB（`logs/Pilot1_final.log`；
首次跑 28.4 s / 7.39 GB）。

## 1. 为什么 0/8：三条量化负结果（全部可复算，`logs/MEASUREMENTS.txt`）

**朴素区间（前车道已测）**：整盒 `f''` 上界 +3.88（真 −0.1376）。

**一阶 Taylor-model 全表达式（本车道实测，bit-exact 内核复刻 `tmexact`）**：

| 表示 | 规模 | 结果 |
|---|---|---|
| 整条 `f''`（y6whole，region 1） | 34,017 IExpr 节点 / 106 sqrt / 83 div | ks=1/2/3 每维细分**全部失败** |
| `volY2_y6/2` 单项 | 849 节点 / 3 sqrt / 2 div | k=3（81 盒）过闸但包络 [−4.95,+4.23]（真 −0.27）；k=4（256 盒）err 0.55 ≫ 真实变化 0.01 |
| `DihY2_y6` 单项 | 1,468 节点 | k=4（256 盒）包络 [−4.00,+4.12]（真 0.16） |

**两个独立成因（区分"引擎限制"与"数学"）**：

1. **sqrt/div 闸门**：`msqrt`/`invCore` 要求 `c = fB.lo − W > 0`；而
   `W(Δ) = 372 > Δ(center) = 300`（Δ ≥ 177 已证），所以 `√Δ`、`Δ^{3/2}`
   的每个闸门都不过，回落到 IA 后必然失败。细分只能把它推到 k≈3–4。
2. **误差乘法累积**：即使过闸，`err` 沿 `Δ → √Δ → (√Δ)³ → 1/(12Δ^{3/2})`
   逐层放大（`mmul` 的 `err = W0f·W0g + …`），在 256 盒时仍是真实变化的 ~50 倍；
   且 err 随盒宽只**线性**下降（k=3→k=4 时 2.5→0.55），要压到 0.05 需 ~10⁴ 盒。

结论（口径限定）：**"整条表达式的精确闭式 + 一阶 TM 包络"这一表示上，
8 条符号义务在本机预算内不可判**；不是数学判否，不是命题为假，也不禁止同法续作。

## 2. 载体（下一车道直接可用）：`f'' = √Δ·V` → 无根式 → 多项式证书

`recon/scaled.py` 实现奇偶正规形 `val = s^p · N/D`（`s = √Δ`，`s² = Δ`，
`add` 用 `min` 奇偶 + `Δ^k` 补齐），把每个分量变成**无 sqrt 的 IExpr**。于是：

* `volY2_i/2 · √Δ = N/(24Δ)`，其中
  `N = Δ·(∂Δ/∂x_i − 4x_i·x_pair) − x_i·(∂Δ/∂x_i)²`，`∂²Δ/∂x_i² = −2·x_pair`
  （slot 1..6 的 pair = 4,5,6,1,2,3）——**纯多项式**；
* 证 `N/(24Δ) ≤ v0` ⟺ 证多项式 `24v0·Δ − N ≥ 0`（乘正数保号）——
  **无 sqrt、无 div、`TMParams.empty` 即可**，内核 `decide` 直接吃。

实测可证强度（556 节点多项式，`ks=[1,2,1,2,2,2]`=16 盒）：

| 目标 v0 | 盒数 | 内核复刻下界 |
|---|---|---|
| −0.2 | 16 | **+6,358** |
| −2.0 | 16 / 81 | −9,211 / **+237** |
| −2.5, −3.0 | 81 | −2,475 / −6,278（不够） |

真 sup = **−3.316**。即：**16 盒可拿到 v0 = −0.2，81 盒可拿到 v0 = −2；
要 −3.3 需 ~10³–10⁴ 盒**（err 与盒宽近似线性）。

**模块化组合已探明数值上很宽**（`recon` 采样，region 1）：
`vol_scaled ∈ [−6.543, −3.316]`、`SD_scaled = (Σ₄ ztgDSolY2)·√Δ ∈ [−7.142, −3.468]`
（**恒负**）⇒ `−cA·SD_scaled ∈ [+1.12, +2.30]`，因此
`UB_vol + UB_solY` 已 < 0（−3.32+1.12 = −2.21），剩余两片只需 < 2.2。
**即：4 片模块化 + 每片 81 盒是本路线的落地形态**（24 个 region × 4 片 ≈ 96 张证书）。

## 3. pilot（`lean/Pilot1.lean`，288 行，生成器 `recon/gen_pilot1b.py`）

目标：region 1（`y1,y3 ∈ [2·hminus, 2.52]`，其余槽 `[2, 2.46352]`）上

```
(ztgVolY2_y6 y / 2) * Real.sqrt (deltaY y)  ≤  -1/5
```

内容与验收：

| 声明 | 含义 | `#print axioms` |
|---|---|---|
| `expr_eval` | IExpr 语义 = 实数多项式（桥） | `[propext, Classical.choice, Quot.sound]` |
| `chk0 … chk15` | 16 个子盒 `checkPosTMHull pilotExpr bK TMParams.empty = true` | `[propext, Quot.sound]` |
| `vol_scaled_of_poly` | 多项式符号 ⇒ 曲率上界（含 `ztgVolY2_y6` 定义展开 `field_simp`） | `[propext, Classical.choice, Quot.sound]` |

成本：**RC=0 / 0 error / 0 warning；30.80 s 墙钟（user 80.66 s，内核 decide 为主）；
峰值 RSS 7,404,666,880 B = 7.40 GB；olean 2,721,656 B；源码 288 行**（全生成；
`logs/Pilot1_final.log`，首次跑 28.39 s / 7.39 GB 两份日志都在）。

**未完成的一步（纯记账，无数学）**：`inBox` 假设 → `boxMem bK ρ` 的 16 路
`linarith` 传递（12 条网格事实 `hgl_*`/`hgh_*` + 4 个 dyadic 中点已生成在文件里，
`show` 形式已按维生成；只差把 16 个分支与 `rcases` 顺序对上）。已试 4 轮，
落在 `first`/bullet 的目标排序 + `toReal` 归一的簿记上；按 §7 止损交班。
**注意**：`Pilot1.lean` 的 `chk0..15`/`expr_eval`/`vol_scaled_of_poly` 都已内核通过，
只有"盒覆盖"那一条装配引理缺失——它不改变任何数学内容。

## 4. 交付件

| 件 | 位置 | 说明 |
|---|---|---|
| `Pilot1.lean` | 快照 `lean/` | 288 行，RC=0，16/16 `decide` + 桥 + 代数，全标准三 |
| `Pilot1Expr.lean` | 快照 `lean/` | 16 个子盒证书的最小版（137 行，RC=0） |
| `ProbeDebts.lean` + log | 快照 `lean/` `logs/` | 三债 `#print axioms` 亲跑原文（仍 `sorryAx`） |
| `recon/leanarith.py` | 快照 `recon/` | Lean 算术子集 → AST 解析器（def 正文抽取 + 应用/优先级/`ℝ` 类型标注剥离） |
| `recon/defs.py` | 快照 `recon/` | 载入 22 个 ingredient def + 8 字段构造函数 + lmfun 分支替换 |
| `recon/validate.py` | 快照 `recon/` | 与独立 mpmath 模型对表（fd/mp.diff），f'' 1e-51、f' 2e-8 |
| `recon/tmprobe.py` `tmexact` 桥 | 快照 `recon/` | leanarith AST → `IExpr`/`tmexact` AST（dyadic 端点 2^-72 外括） |
| `recon/scaled.py` | 快照 `recon/` | **奇偶正规形 `s^p·N/D`**（本车道核心资产） |
| `recon/piece1.py` `splitprobe.py` `wholeprobe.py` `uvsplit.py` `phiprobe.py` | 快照 `recon/` | 全部负结果/正结果的测量脚本 |
| `recon/gen_pilot1.py` `gen_pilot1b.py` | 快照 `recon/` | 生成器（Lean 打印、盒子、桥、代数） |
| `logs/MEASUREMENTS.txt` | 快照 `logs/` | 所有数字的原始测量（含命令口径） |

**`patch.diff`：无**（本车道 0 条声明、0 行仓库改动；无可应用内容）。
若编排者要落库 pilot，把 `lean/Pilot1.lean` 放进
`lean/Kepler/Nli/Kernels/Ztg/Trio/` 并把 `namespace Kepler.Text.Pilot1`
改成 `Kepler.Text` 即可（无 import 改动，无陈述/定义改动）。

## 5. 下一车道的最小路径（按性价比排序）

1. **补 pilot 的盒覆盖装配**（0.5–1 h，纯 `linarith` 簿记）→ 得到第一条
   "分量级已证"定理；这一步同时把 `inBox ↔ ztgBox` 的桥接模板固定下来。
2. **把 4 片模块化扩到 region 1 的 slot 6 整条 `f''`**：
   `vol`（已有） + `SD`（12 个 `g4dDihX·√Δ` + 12 个 `ztgDihX2·√Δ` 项，分母只有
   `ups²`、`Δ·ups²`——**ups 是良态二次型，闸门不咬**）+ `SL` + `DihY2`。
   每片 16–81 盒，估计 4 张证书 ≈ 1–2 天（含桥引理：每个分量一条
   `分量·√Δ = 无根式` 的 `field_simp; ring`，规模都在 40–300 节点）。
3. **只有 8/8 才动 Assembly**：`Nli.lean:1506/1543/1549` 三行 body 换
   `nliRestZTGIJCF4_*_of_signs ⟨…⟩` + 加 import `…ZTGTrioConcave`；删除面 3。
   本车道未动，D3 仍 hold。

## 6. 复现

```sh
# pool（copy-only，禁 symlink）
mkdir -p /tmp/<lane>/pool && cp -Rc <repo>/lean/.lake-432/build/lib/lean/. /tmp/<lane>/pool/
rm -f /tmp/<lane>/pool/shadow/Kepler/{Final,Assembly}.olean /tmp/<lane>/pool/shadow/Kepler/LP/*.olean
find /tmp/<lane>/pool -type l | wc -l        # 必须 0
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.32.2
PKGS=$(for d in <repo>/lean/.lake-432/packages/*/.lake/build/lib/lean; do printf "%s:" "$d"; done)
export LEAN_PATH="/tmp/<lane>/pool:${PKGS}$TC/lib/lean"
nice -n 19 $TC/bin/lean -o Pilot1.olean Pilot1.lean      # RC=0
# 数值 recon（mpmath 1.3.0；`python3` 需带 user site，`-I` 会屏蔽 mpmath）
python3 recon/validate.py      # f'' / f' 对表
python3 recon/wholeprobe.py y6whole
python3 recon/piece1.py
python3 recon/scaled.py
python3 recon/gen_pilot1b.py && lean Pilot1.lean
```
