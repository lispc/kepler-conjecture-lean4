# DELIVERY — ztg-joint6-trio-w2（C1 闭；D1/D2/D3 条件式；C2/C3 未闭）

日期 2026-11-28。车道 `/tmp/ztg-joint6-trio-w2/`（worktree HEAD 基线 **`88700aa9`**），
快照同名 `~/c17_backup/lane_snapshots/ztg-joint6-trio-w2/`。4.32.2 单文件直编；
复制式池（`cp -Rc`，0 symlink）。主仓 tracked **零改动**（车道未 commit/push；
主仓 `git status` 里的 docs 改动是编排者侧并发，不在本车道 patch 内）。

## 0. 判词（PARTIAL，用户/编排者已记录口径）

**三条债未闭，SORRIED 不变，删除面 = 0；D3（Assembly 三行 body）未动。**
交付 3 个已编译过闸的新模块（纯新增，零陈述/定义改动，零
`sorry`/`axiom`/`admit`/`native_decide`），把剩余缺口压到**一个 8 字段的
Prop 结构**（`ZtgTrioSigns`）：6 条 `f'' ≤ 0` + 2 条 `f' ≥ 0`，全部 pointwise。

| 模块（新，`lean/Kepler/Nli/Kernels/Ztg/Trio/`） | 行数 | sha256 | 声明审计 |
|---|---:|---|---|
| `ZTGTrioSecond.lean`（C1） | 457 | `ea13315f8b4e5333f71fec24fbd8736c966e8140abbf7c7fed851247ddb7a033` | 20/20 恰标准三 |
| `ZTGTrioBank.lean`（D1+D2） | 347 | `3f89ea05d5afee720cdeba5760fd5d08169a65056ee9be46c9a968f1381aa99c` | 6/6 恰标准三 |
| `ZTGTrioConcave.lean`（桥 + 债务级条件桥） | 702 | `2f1677035dcb453e19c7d84e71760683abfa9ae767582d53d4428e7ed2b9bf09` | 22/22 恰标准三 |

`patch.diff`（对 `88700aa9`，1524 行，sha256
`e4f4d56766405c72b6e5d95610af014fd921c369ec9b26f2e5619be502c00321`）：纯新增
3 文件，**0 删除行**；在独立 pristine worktree
（`/tmp/ztg-joint6-trio-w2/verify`）`git apply --check` **PASS**，apply 后
`git status` 恰三条 `??`，三文件 sha256 与编译件逐字节一致；从该 pristine+patch
树**重编三模块 RC=0 / 0 error**，审计仍 48/48 标准三（`logs/verify_*.log`）。

## 1. C1（已闭，工单"独立义务"）— `ZTGTrioSecond.lean`

`ztgMain 1 0 0 0 = gamma4fgcy/2 − (a5 + b5·dihY)`（`ztgW 1 0 0 0 = 2`、
`ztgM 1 0 0 0 = 0`）。新闭式 + 3 组切片定理（i = 1..6）：

```lean
ztgDTrioFirst_yi  = (g4dDVolY_i − g4dDVol4f_i L)/2 − b5·g4dDDihY_i
ztgDTrioSecond_yi = (ztgVolY2_yi − ztgDVol4f2_i L)/2 − b5·ztgDihY2_yi   -- 工单要求的 main''
ztg_mainTrio_hasDerivAt_yi        -- HasDerivAt (fun t => ztgMain 1 0 0 0 …t…) (ztgDTrioFirst_yi …) yi
ztg_mainTrio_hasDerivAt2_yi       -- HasDerivAt (fun t => ztgDTrioFirst_yi …t…) (ztgDTrioSecond_yi …) yi
ztg_mainTrio_continuousAt_yi      -- 切片在闭区间连续（喂 ConcaveOn 桥的 hcont）
```

另有 `ztgTrio_box_brackets`（`2 ≤ yᵢ ≤ 2.8285` 于整盒）与 6 条
`ztg_g4cpCurv{i}_eq`（`g4cpCurv_i = ztgVolY2_yi − ztgDVol4f2_i`）。

**省件关键（对工单原估的修正）**：`Gamma4ConcavePieces` 的 `g4cp_hasDerivAt2_y*`
与 `g4cp_upsX_sq_pos` 的 per-slot 括号是 `2 ≤ yᵢ ≤ 2.8285`，
**覆盖 trio 临界槽 `y3 ≤ √8 = 2.828427`**。因此不需要工单预估的
trio-wide 链（`ztg_dihY_hasDerivAt2_*_trio` / `ztg_solY_hasDerivAt2_*_trio` /
`ztg_vol4f_hasDerivAt2_*_trio`，约 26 条）：直接消费 `g4cpCurv*` +
`ztg_dihY_hasDerivAt2_y*`。这是 C1 只有 457 行的原因。

## 2. D1/D2 — `ZTGTrioBank.lean`（条件式，36 角全接线）

- 字母表：`ztgTrioLo = ![2hm,2,2hm,2,2,2]`、`ztgTrioHi = ![2hp,2hm,√8,2hm,2hm,2hm]`、
  `ztgTrioCands = ![{2hm,2.52,2hp},{2},{2hm,2.52,√8},{2},{2,2hm},{2,2hm}]`
  ⇒ **36 角**（3×1×3×1×2×2），逐一由 `ztgcTrio_c0…c35` 分派
  （`first | exact ztgcTrio_c0 | …`），无新角点证书。
- `ztg_main_1000_pos_of_slice`（8 条假设）→ `∀ y ∈ ztgBox 1 0 0 0, 0 < ztgMain 1 0 0 0 y`
  经 `ztg_main_pos_of_slice_corners`。
- `ztg_main_0010_pos_of_slice` / `ztg_main_0001_pos_of_slice`：
  `ztg_main_0010_of_1000` / `ztg_main_0001_of_1000`（已落 `ZTGTrioSym`）实例化 = **D2**。
- `nliRestZTGIJCF4_1_0_0_0_of_slice`：`ztg_of_main 1 0 0 0`（债务级条件桥）。

## 3. 桥层 + 唯一剩余缺口 — `ZTGTrioConcave.lean`

- 6 条 `ztgTrio_concave_{y1 left,y1 right,y3 left,y3 right,y5,y6}_of_nonpos`：
  `ztgDTrioSecond_yi ≤ 0 on Ioo piece` ⇒ `ConcaveOn`（经
  `ztg_concaveOn_of_hasDerivAt2_open` + C1 三件套）。
- 2 条 `ztgTrio_mono_{y2,y4}_of_nonneg`：`0 ≤ ztgDTrioFirst_yi on (2, 2hm)` ⇒
  mono-up 值形式（经 `monotoneOn_of_hasDerivWithinAt_nonneg`）。
- **`structure ZtgTrioSigns : Prop`（8 字段）= 唯一剩余义务的冻结接口**，
  加 4 条收口：`ztg_main_1000_pos_of_signs`、
  `nliRestZTGIJCF4_1_0_0_0_of_signs` / `_0_0_1_0_of_signs` / `_0_0_0_1_of_signs`
  （三条债级定理都恰标准三，**条件式**）。

即：下一车道只需证 `ZtgTrioSigns` 的 8 个字段，三条债即闭（D3 三行 body
换成 `nliRestZTGIJCF4_*_of_signs ⟨…⟩`，或先把 `ZtgTrioSigns` 实例化）。

## 4. C2/C3 未闭：精确 residual + 为什么（口径限定）

**数值（`recon/recon7.py`；片盒 = 其它 5 槽取其 hull，kink 端点 1e-9 内缩）**

| 字段 | 槽/片 | 需证 | 实测极值 | 余量 |
|---|---|---|---:|---:|
| `y1left` | y1 ∈ [2hm,2.52] | f'' ≤ 0 | **−0.166507** | 0.167 |
| `y1right` | y1 ∈ [2.52,2hp] | f'' ≤ 0 | **−0.137611** | 0.138 |
| `y3left` | y3 ∈ [2hm,2.52] | f'' ≤ 0 | **−0.170652** | 0.171 |
| `y3right` | y3 ∈ [2.52,√8] | f'' ≤ 0 | **−0.143319** | 0.143 |
| `y5whole` | y5 ∈ [2,2hm] | f'' ≤ 0 | **−0.117886** | 0.118 |
| `y6whole` | y6 ∈ [2,2hm] | f'' ≤ 0 | **−0.136364** | 0.136 |
| `y2mono` | y2 ∈ (2,2hm) | f' ≥ 0 | **+0.0179728** | 0.0180 |
| `y4mono` | y4 ∈ (2,2hm) | f' ≥ 0 | **+0.0304651** | 0.0305 |

**为什么没证（当前表示/当前引擎）**：三项独立证据，全部可复算。

1. 朴素区间（二阶级前向 AD + mpmath `iv`，Δ 值区间按已证 `Δ ≥ 177` 收紧）：
   整盒 `f''` 上界 **+3.8818**（真 −0.1376）；每坐标 2 分（64 盒）**+2.9171**、
   3 分（729 盒）**+2.4625** —— 误差比余量大 20–30×，细分只按 ~1/√k 收敛
   （主导项 `volY'' = (Δ(g+2x∂²Δ) − x·g²)/(12Δ^{3/2})` 内部相消 ~1e4）。
2. 一阶（mono）同理：y2 内点 IA 给 `f' ∈ [−0.871, +0.762]`（真值 **+0.0180**），
   3 分细分下界仍 **−7.40**（`recon/recon6.py`）。
3. 前例同构：`ztg-joint6-sign-pilot-w1`（2026-11-20，0000 盒）用"紧凑分子 + 归一化
   Bernstein 方向 + 单调性"三条路线，三轮后 UNRESOLVED。本盒余量厚 4 个量级
   （0.12–0.17 vs 1e-5），但承载体仍是同一套（**多项式分子 + 多维 Bernstein /
   单调性证书**，trio 计划里的 "1-D Bernstein peel" / `BernsteinLeaf0011`），
   本车道预算内建不出。

**判词口径**：这是「精确闭式 + 朴素 IA」这一表示上的**不可判**，不是数学判否，
不是命题为假，也不禁止同法续作（§7.2）。`ZtgTrioSigns` 是这些义务的冻结陈述，
可直接作为下一车道的工单元数据。

## 5. 验收证据（原文）

- `logs/ZTGTrioSecond_172431.log` / `logs/ZTGTrioBank_172457.log` /
  `logs/ZTGTrioConcave_173439.log`：RC=0、error 0、warnings 0；
  `#print axioms` 20 + 6 + 22 = **48/48** 恰
  `[propext, Classical.choice, Quot.sound]`，**零 sorryAx**。
- `logs/verify_ZTGTrio{Second,Bank,Concave}.log`：从 pristine+patch 树重编同一
  48 条审计全标准三。
- `logs/ProbeAsm_172615.log`：三条 Assembly 债仍
  `[propext, sorryAx, Classical.choice, Quot.sound]`（与基线逐字相同 ⇒ 零假绿）。
- 主仓 tracked 零改动（本车道只在 `/tmp` 工作；patch 为交付物）。

## 6. 交接（下一条车道的最小路径）

1. 证明 `ZtgTrioSigns` 的 8 个字段（承载体建议：多维 Bernstein 或
   "分子多项式 + 精确区间 + 单调性"；余量见 §4）。
2. `have S : ZtgTrioSigns := ⟨…⟩`，然后
   `nliRestZTGIJCF4_{1_0_0_0,0_0_1_0,0_0_0_1} := nliRestZTGIJCF4_*_of_signs S`。
3. D3：`Nli.lean:1506/1543/1549` 三行 body 换上述三条 + 加 import
   `Kepler.Nli.Kernels.Ztg.Trio.ZTGTrioConcave`；删除面 = 3。

## 6b. 与并发落库的 `SignCert` 接口的对接（2026-11-28 观测，`7f470376`）

编排侧在 17:32 落了 `Kepler.Nli.Core.SignCert`（`IntervalCert`/`SignCert` +
`ofInterval`/`weaken`/`mono`/`add`/`glue`）。本车道的 8 个字段与它**同形**：
固定其余 5 个坐标后，每个字段就是一条一维 `SignCert (fun t => ztgDTrioSecond_yi …) lo hi`。
下一车道的自然写法是

```lean
have hy1left : ∀ x ∈ box, SignCert (fun t => ztgDTrioSecond_y1 t (x 1) … (x 5) L) (2*hm) 2.52 := …
-- 再由 SignCert.nonpos 得到 ZtgTrioSigns.y1left
```

注意：`SignCert` 只封装一维区间证书；**统一性（5 维参数盒上的同一证书）仍是
Bernstein/区间工作的本体**，本车道的负结果（§4）正是指向这一点。
另：`patch.diff` 对 **`88700aa9`（工单基线）** 与 **当前主仓 `599eeb15`** 均
`git apply --check` PASS（后者实测，见 §0）。

## 7. 复现

```
cp -Rc <repo>/lean/.lake-432/build/lib/lean/. /tmp/<lane>/pool/   # 删 pool/shadow（外指 symlink）
LEAN_PATH=<lane>/pool:<packages>/.lake/build/lib/lean:…:<toolchain>/lib/lean
nice -n 19 <toolchain>/bin/lean -o pool/Kepler/Nli/Kernels/Ztg/Trio/X.olean \
  Kepler/Nli/Kernels/Ztg/Trio/X.lean          # cwd = work/src（或 verify/lean）
# 生成器（快照 recon/）：gen_trio_second.py / gen_trio_bank.py / gen_trio_concave.py
# 数值（快照 recon/）：recon2.py（分解+fd 对表）、recon3/5.py（IA）、recon6.py（一阶 IA）、recon7.py（8 字段余量）
```
