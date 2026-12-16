# DELIVERY — lane `nli-banks-close`（T1/T2/T3）

日期 2026-11-06。主仓 HEAD `bb69056d`（`nli-sign-scout2` 落库后）。
**主仓 tracked/staged 零改动**（`git status --short` 空）；未碰 `pa22-edge-two` 的任何文件。
全部产物在本快照目录；工作区 `/tmp/nlibclose/`。

## 0. 一句话结论

**T1 / T2 / T3 全部 GAP（未闭合），但三条的残余义务已经从"数值上看起来是正的"
压缩成三条可复核的、明确的 Lean 命题。**

- T1 `nliTskGXSA`：**GAP** —— 已证 `0 < gxsaMain(顶点) ≥ 0.00462094`（机器检查），
  余下 **6 条逐轴单调性**；树内**没有** `matan` / `solEulerXDivSqrtdelta` /
  `dihXDivSqrtdeltaPosbranch` 的任何导数引理（全树 grep = 0），这是真正的成本项。
- T2 `nliCell3QZECFICwt0sqrt8`：**GAP** —— 已证 `0 < c3Main(顶点) ≥ 0.00280684`，
  余下 **3 条逐轴单调性**（同样的缺件）。
- T3 `nliCell3QZECFICwt0corner`：**GAP，且比 scout 的诊断更硬** —— 顶点值**精确为 0**
  （dps=90 下 7.7e−93，dps=60 下 −1.5e−62，即 0）；所以 `mm1/mm2` 收到 1e−9 是
  **必要但不充分**：任何区间算术都只能给出 `[−C·w, +C·w]`，永远跨零。
  这条需要的是**顶点的精确恒等式** + 从零值顶点出发的单调性，不是精度工程。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `NliBanks10.lean` | 442 行：`matan` 有理双边界 + 角点行走 + **T1** 的 kernel、顶点正值证明、`bank_TSKAJXYGXSA_of_mono` |
| `NliBanks11.lean` | 424 行：同一套小 kit 的自包含副本（`nb11_*`）+ **T2** 的 unfold/独立性、顶点正值证明、`bank_QZECFICwt0sqrt8_of_mono` |
| `patch.diff` | **只加两行 import**（Assembly 陈述一字未动；未应用）。转发 hunk 见 §4 |
| `Evidence.md` | 精确有理原子表、逐轴数值、认证区间、T3 精确零分析、缺件清单 |
| `logs/` | 两次 `-o` 编译日志（RC=0）、axiom 审计、数值扫描、禁词审计 |

两个 `.lean` 各自独立可编译（≤450 行/文件，符合工单）：

```
cd lean && nice -n 19 lake env lean -R /tmp/nlibclose -o /tmp/nlibclose/NliBanks10.olean /tmp/nlibclose/NliBanks10.lean
cd lean && nice -n 19 lake env lean -R /tmp/nlibclose -o /tmp/nlibclose/NliBanks11.olean /tmp/nlibclose/NliBanks11.lean
```

（`-R` 是 Lean 的 package-root 开关：不给它，`lake env lean -o` 会因为源文件在包根之外
直接拒绝；这是本车道唯一一处口径说明。）

## 2. T1 `nliTskGXSA`（GAP）

**已交付（机器检查）**

1. `bank_TSKAJXYGXSA_of_mono : (6 轴单调性前提) → bank_TSKAJXYGXSA` ——
   陈述逐字取自 PA21:267；证明是"把每个坐标压到盒下界"的 6 步行走
   （`nb10_corner_walk`），每一步只用一次显式前提，无采样、无 `sorry`。
2. `nb10_gxsa_corner_pos : 0 < gxsaMain 7.84 4 4 7.84 4 4`，
   并经 `matan ≥ 1 − t/3`、`matan ≤ 1` 得到**认证下界 0.00462094**
   （真值 0.0048582751，scout 区间 `[4.858267e−3, +4.858283e−3]` 含之）。

**顶点精确原子**（`x = (7.84,4,4,7.84,4,4)`，全部有理）

| 量 | 精确值 | 数值 |
|---|---|---|
| `a`（Euler 因子，4 个 solEuler 槽相同） | `3388/125` | 27.104 |
| `Δ = deltaX` | `307328/15625` | 19.668992 |
| solEuler 的 matan 变元 | `98/14641` | 6.6935e−3 |
| `Δ₄`（4 个 ldih 槽相同） | `38416/625` | 61.4656 |
| ldih 的 matan 变元 | `200/2401` | 8.3299e−2 |
| `lfun(√x/2)`（四个权重） | `1` | 1 |

**残余义务（唯一）**：`hstep`，即
`∀ v ∈ 盒, ∀ i, gxsaMain (update v i lo_i) ≤ gxsaMain v`（6 个轴）。
数值上成立，最小偏导（网格 4⁶ + 800 随机点，mpmath dps=30，中心差分 h=1e−13）：

| 轴 | min ∂/∂xᵢ | 取到点 |
|---|---|---|
| x1 | **+7.9527e−4** | (8, 4, 4, 7.84, 4, 4) |
| x2 | +4.2813e−3 | (7.84, 4.0401, 4.0401, 7.84, 4, 4.0401) |
| x3 | +4.2813e−3 | (7.84, 4.0401, 4.0401, 7.84, 4.0401, 4) |
| x4 | **+7.9527e−4** | (7.84, 4, 4, 8, 4, 4) |
| x5 | +4.2813e−3 | (7.84, 4, 4.0401, 7.84, 4.0401, 4.0401) |
| x6 | +4.2813e−3 | (7.84, 4.0401, 4, 7.84, 4.0401, 4.0401) |

scout 的独立自适应 B&B（`SIGNS2.md` §3）在**整盒**上给同一符号，盒数 7–1535/轴。
两者一致，但都不是 Lean 证书 —— 这就是 GAP 的位置。

**卡在哪一步**：`∂/∂xᵢ` 需要对 `matan(Δ/(4a²))/a` 与
`(√(4x₁)/Δ₄)·matan(4x₁Δ/Δ₄²)` 求导。全树 grep：

```
hasDerivAt.*matan                       0
hasDerivAt.*solEulerXDivSqrtdelta       0
hasDerivAt.*dihXDivSqrtdelta            0
hasDerivAt.*ldihXDivSqrtdelta           0
```

即：**导数闭式一条都没有**；`Gamma4Deriv3..8` 那套是 `y`-空间 `dihY/solY/volY/vol4f`
的，不覆盖 x-空间的 `sqrtdelta` 家族。补这套（`matan'` 两分支 +
`solEuler'`/`dihDiv'` 六个槽位）+ 盒上区间包络，按 `Gamma4Env` 的写法估
**600–1200 行新 Lean**（每轴 100–200 行），不是工单估的 60–150 行。

## 3. T2 `nliCell3QZECFICwt0sqrt8`（GAP）

**已交付（机器检查）**

1. `nb11_c3_unfold`：`gamma3fXDivSqrtdelta 0 1 1` 的显式展开（`m4=0` 项被 `0` 杀死）；
2. `nb11_c3_indep`：该 kernel **不依赖 `y1,y2,y3`**（`mk456` 先把 `x1,x2,x3` 换成 2 再旋转，
   所以银行的 `y1=1` 条件实际上不承载内容）——把 6 维问题严格降成 3 维；
3. `nb11_c3_corner_pos : 0 < c3Main (2hplus) 2 2`，认证下界 **0.00280684**
   （真值 0.0037446884，scout 区间 `[3.744681e−3, +3.744697e−3]` 含之）；
4. `bank_QZECFICwt0sqrt8_of_mono : (3 轴单调性前提) → bank_QZECFICwt0sqrt8`，
   陈述逐字取自 PA21:221。

**顶点精确原子**（`y=(1,1,1,2hplus,2,2)` → `x=(1,1,1,(2hplus)²,4,4)`，`(2hplus)²=43917129/6250000`）

| 量 | 精确值 |
|---|---|
| 三个 solEuler 的 `Δ` | `267142230397359/19531250000000` = 13.677682196345 |
| `Δ₄`（两个活 ldih） | `43917129/1562500` = 28.10696256 |
| ldih 的 matan 变元 | `12165742/43917129` = 0.2770158769 |
| `lfun(√4·0.5)` | 1 |
| `a` 下界（三个 solEuler 槽） | 24.7 / 14.3（有理下界，`a` 本身含 `√x₄` 无理） |

**残余义务**：`∀ v ∈ [2hplus,√8]×[2,2hminus]², ∀ i∈{4,5,6}, c3V(update v i lo) ≤ c3V v`。
数值最小偏导（x-空间，网格 4³ + 800 随机点）：

| 轴 | min ∂/∂xᵢ | 取到点 |
|---|---|---|
| x4 | **+8.8451e−4** | (1,1,1, 8, 4, 4) |
| x5 | +1.1987e−3 | (1,1,1, 7.0267406, 6.0688758, 4) |
| x6 | +1.1987e−3 | (1,1,1, 7.0267406, 4, 6.0688758) |

scout B&B：约 9.0k 盒/轴（`Δ=0` 曲面用 Taylor 外壳）——**成本最高的一条**。

结构性注意：T1 的 `matan` 变元在整盒非负（只在角点 `(8,4,4,8,4,4)` 取 0），
而 **T2 的变元在盒内变号**（`Δ` 三个旋转槽 ∈ [−34.24, +13.68]，两个活 ldih 的
变元 ∈ [−0.352, +0.15]）。所以 T2 的导数证书必须把 `matan` 的 `t<0 / t=0 / t>0`
三支缝合（`t > −0.352 > −1`，`log` 支无极点）；T1 只需 `t=0 / t≥0` 两支。
这也是 T2 比 T1 贵的原因，也是 scout "9.0k 盒/轴" 的来源。

## 4. T3 `nliCell3QZECFICwt0corner`（GAP，诊断已修正）

scout 说"顶点值 ≈ 0，需 `mm1/mm2` 收到 ~1e−9"。本车道用 **精确 `mm1/mm2`**（dps=90，
`sol0=0.55128559843253080794`、`tau0=1.540658645708556795`）重算顶点：

```
1/12 - 3·A·S + 3·B·G  在 (1,1,1,2,2,2)
  S = matan(32/(4·16.4852814²))/16.4852814   (三元组 (4,2,4,2,4,2)，a 为有理)
  G = (4/16)·matan(2)                        (Δ=32, Δ₄=16, 变元=2)
  = 7.67e-93   (dps=90；dps=60 给 -1.46e-62)
```

⇒ **精确为 0**。`A/B` 的区间只要非退化，就必然给出 `[−C·w, +C·w]`：
`g4v_AB_bounds` 的 A 宽 6.4e−8、B 宽 2.55e−8，乘上 `ΣS≈0.18`、`ΣL≈0.507` 就是
**±2.4e−8** —— 正是 scout 的 `[−1.302e−8, +1.138e−8]`（不对称来自带中心不是真值）。
**收到 1e−9 只会把带缩到 ±2.4e−10，仍然跨零。** 这条要的是顶点的
**解析恒等式**（形如 `gamma4_at_regular = 0` 那种），不是常数工程。

数值事实（支撑"银行是真的、顶点是唯一极小"）：

- 盒 `y ∈ [2,2.01]³` 网格 11³：min = 顶点值（0），max = 5.375e−4；
- 顶点三向偏导全正：`∂/∂x4 = ∂/∂x5 = ∂/∂x6 = +4.51772e−3`。

所以 T3 = "零值顶点 + 三轴单调性"，是三条里**结构最贵**的一条（要先证恒等式）。
按工单要求：不硬凑，只交量化结论。

## 5. 纪律核对

| 项 | 状态 |
|---|---|
| `sorry` / `admit` / `native_decide` / `axiom` 关键字 | 0（禁词审计见 `logs/forbidden_tokens.log`；文件里只有工单要求的 `#print axioms`） |
| 陈述 | 两个 bank 的陈述**未改**（`*_of_mono` 只把银行原句当结论） |
| 新增 `sorry` | 0 |
| axioms | 两文件全部声明 = `[propext, Classical.choice, Quot.sound]`（标准三） |
| 编译 | 两个文件各一次独立 `nice -n 19 lake env lean -R … -o …`，RC=0 |
| 主仓 | `git status --short` 为空 |
| 其它车道 | 未读写 `P22Edge*`（现已入库） |

## 6. 转发 hunk（**预留，不随本次应用**）

当 `hstep` 落地后，Assembly 两处按工单公式替换（陈述行不动）：

```diff
-theorem nliCell3QZECFICwt0sqrt8 : bank_QZECFICwt0sqrt8 := sorry
+theorem nliCell3QZECFICwt0sqrt8 : bank_QZECFICwt0sqrt8 :=
+  Kepler.NliBanks11.bank_QZECFICwt0sqrt8_of_mono hstep_c3
...
-theorem nliTskGXSA : bank_TSKAJXYGXSA := sorry
+theorem nliTskGXSA : bank_TSKAJXYGXSA :=
+  Kepler.NliBanks10.bank_TSKAJXYGXSA_of_mono hstep_gx
```

`patch.diff` 里只有 import 两行（纯追加、无陈述改动），其余如上，等 `hstep_*` 就位。

## 7. 复现

```bash
# 编译 + axiom 审计
cd lean && nice -n 19 lake env lean -R /tmp/nlibclose -o /tmp/nlibclose/NliBanks10.olean /tmp/nlibclose/NliBanks10.lean
cd lean && nice -n 19 lake env lean -R /tmp/nlibclose -o /tmp/nlibclose/NliBanks11.olean /tmp/nlibclose/NliBanks11.lean

# 数值
cd /tmp/nlibclose/scripts && python3 scan2.py     # T1/T2 逐轴偏导（4^6/4^3 网格 + 随机）
cd /tmp/nlibclose/scripts && python3 scan_t3.py   # T3 顶点精确零 + 网格最小
```
