# DELIVERY — lane `xspace-deriv-kit`（w3: x-空间导数 kit + T1/T2/T3 结算）

日期 2026-11-06。主仓 HEAD `da8c2df2`。
**本车道对主仓 tracked 文件零改动**（`git status --short` 里 `docs/priority-queue.md` /
`lean/Kepler/Assembly/IdLists.lean` / `lean/Kepler/Text/PackingAuto20.lean` /
`docs/def-fix-charters/hygiene-probe-axiom/` **都是别的在飞车道留下的**，与本车道无关；
本车道只写 `/tmp/xskit/` 与本快照目录）。
工作区 `/tmp/xskit/`（`/tmp/xskit/Kepler/*.lean`）。

## 0. 一句话结论

**kit 建成并全部机器检查（3 个文件、1095 行、49 定理 + 17 定义 = 66 个声明，0 axiom/sorry；19 件关键定理逐条 `#print axioms` 全标准三）；T1/T2/T3 仍全部 GAP**，
但 T1 的残余义务从"6 条逐轴单调性、一条都未认证"压到 **"x1/x4 两轴各剩 1 个角点邻域盒"**
（其余 4 轴已由有理区间算术**认证**符号为正，不是采样），T2 的残余义务定位到**唯一**的
技术卡点：`u = 4x₁Δ/Δ₄²` 的**紧包络**（Δ₄ 的区间相关性问题），T3 未被本 kit 触及。

- `sorry` 净变化 = **0**（本车道没有删任何 `sorry`，也没有加）。
- 主仓 Assembly 三条 `sorry`（`nliTskGXSA` / `nliCell3QZECFICwt0sqrt8` / `nliCell3QZECFICwt0corner`）
  **一条都没动**——它们的 `hstep` 前提还不成立。

## 1. 交付物

| 文件 | 行数 | 内容 |
|---|---|---|
| `NliBanks12.lean` | 360 | `arctan` 到 s⁵、`artanh` 到 s⁵ 的级数双侧界；`matan` 的**二次**双侧括号 `|matan t − (1 − t/3)| ≤ (4/15)t²`（`|t| ≤ 1/4`，两支）；`s ↦ log((1+s)/(1−s))/2` 的导数 |
| `NliBanks13.lean` | 303 | `matanDerivPos` / `matanDerivNeg` / `matanDeriv`（三支）；`HasDerivAt matan (matanDeriv t) t` 对**每个** `t > −1`（`t=0` 缝合值 `−1/3`）；`matan` 在 `(−1,∞)` 上的连续性 |
| `NliBanks14.lean` | 432 | `eulerAX`（Euler `a`）+ `deltaXx1…6` + `eulerAXx1…6` 及其 `HasDerivAt`（6 轴）；通用链式法则 `nb14_hasDerivAt_matan_div`；`solEulerDx` + `solEulerXDivSqrtdelta` 的 **6 条** `HasDerivAt` |
| `patch.diff` | 1098 行 `+` | **纯 addition**（3 个新文件，0 删除）；`git apply --check` 通过 |
| `Evidence.md` | — | 级数界/括号的证明出处、`matanDeriv` 与 `solEulerDx` 的独立数值校验、区间认证的全部数字、T1/T2 残余义务的精确定位 |
| `logs/` | — | 3 份 `-o` 编译日志（RC=0，尾部 `#print axioms` 全标准三）+ `certification.log` |
| `scripts/` | — | 区间算术引擎（`ivlib.py`，有理端点 + 闭式超越界）、核函数导数（`nlicert.py`）、认证脚本（`certify.py`）、数值校验脚本 |

## 2. kit 的三点设计决定（给下一个接手的人）

1. **`matanDeriv` 必须是全函数、三支、且 `t=0` 的支是 `−1/3`**（不是 0）。
   `NliBanks10` 的线性括号 `1 − t/3 ≤ matan t ≤ 1` 只把 `t=0` 的单侧斜率夹在 `[−4/3, 0]`，
   **不足以**证明可微；本 kit 先证 **二次**括号 `|matan t − (1−t/3)| ≤ (4/15)t²`
   （正支用 `atan` 到 s⁵，负支用 `artanh` 到 s⁵，系数取 `max(1/5, 4/15)`），
   再用 squeeze 得 `HasDerivAt matan (−1/3) 0`。**这是 T2 那种"盒内变号"场景的硬前提。**
2. **`t=−1` 是真的奇点**：`√(−t)=1` 时 `1−√(−t)=0`，`matan` 跳到 junk 值 `0`，所以
   统一陈述只能是 `∀ t > −1`（不是全 ℝ）。两个目标银行的所有 `matan` 变元都落在
   `[−0.353, +0.281] ⊂ (−1,1)`，覆盖没问题。
3. **`solEulerDx` 的商法则少乘 `a` 会静默错**：`(matan(u)/a)′ = (m·u′·a − m·da)/a²`
   （`NliBanks14` 里 `nb14_hasDerivAt_solEulerSlice` 的 `field_simp` 会把错误的 `*a`
   直接判死，已验证）。`du = dD/(4a²) − Δ·da/(2a³)`。

## 3. T1 `nliTskGXSA`（GAP）

**本车道新增的机器证据**

- `HasDerivAt` 层：`solEulerXDivSqrtdelta` 的 6 条切片导数已证（`nb14_hasDerivAt_solEuler1…6`）。
- 数值符号层（`logs/certification.log`，**有理区间算术，非采样**）：
  T1 盒 `[7.84,8]×[4,4.0401]²×[7.84,8]×[4,4.0401]²`，
  整个盒**一次区间求值**即认证：

  | 轴 | `∂gxsaMain/∂xᵢ` 的认证包络 | 结论 |
  |---|---|---|
  | x2, x3, x5, x6 | `[+1.897e−3, +5.983e−3]` | **正（认证）** |
  | x1, x4 | `[−7.562e−4, +3.138e−3]` | 未定（需细分） |

  均匀 2-分（64 盒）：x1/x4 **只剩 1/64 盒**未认证（min 下界 `−3.689e−4`）；
  其余 4 轴 0/64 未认证（min 下界 `+2.615e−3`）。

**残余义务（唯一）**：`hstep` 里 x1/x4 的单调性在**角点邻域的那一个盒**上。
它不是"符号可能是负"，而是"自然区间扩张的依赖性太差"——真值由 25 位数值给出
（x1 轴最小偏导 `+7.95e−4`，取到点 `(8,4,4,7.84,4,4)`）。
**成本**：每条轴的 Lean 证书需要把 `∂gxsaMain/∂xᵢ` 的 8 个槽位分别做闭式余项界
（本车道的 `ivlib.py` 就是它的数值影子：atan/artanh 级数、matan 二次括号、
`matanDeriv` 的**无相消**级数形式）；按 4 个 solEuler 槽（已证导数）+ 4 个 ldih 槽
（导数尚未 Lean 化）估 **每轴 250–400 行**，x1/x4 两轴 500–800 行，且只需再细分 1 盒。

## 4. T2 `nliCell3QZECFICwt0sqrt8`（GAP）

**本车道新增**：`solEuler` 三槽的 6 轴导数已证（T2 只用 x4/x5/x6 三条）。
**卡点（本轮新定位，比 scout 的"9.0k 盒/轴"更具体）**：
唯一挡住认证的是 **`u = 4x₁Δ/Δ₄²` 的紧包络**。
- 真值范围（角点扫描，mpmath dps=30）：`u ∈ [−0.352639, +0.277016]`，
  两个活 ldih 槽相同；`Δ ∈ [−34.24195, +13.67768]`、`Δ₄ ∈ [28.10696, 48.551]`。
- 自然区间扩张（即使对 Δ/Δ₄ 用了均值（centered）形式）在整个盒上给
  `u ∈ [−3.81, +3.73]`，离开 `(−1/2, 1/2)` ⇒ `matan` 的括号不适用、符号不可判。
- 结论：T2 的认证**不是盒数问题，是 Δ₄ 的依赖性**：需要把 Δ₄ 写成
  `(x₂,x₃,x₅,x₆ 的单调分解)` 或对 Δ₄ 做二级 Taylor（本 kit 的 `deltaXx4`/`ddX4` 是现成的原料）。
- 一旦 `u` 的包络收进 `(−1/2,1/2)`，T2 就只剩 `matan` 三支缝合（**本车道已交付**）。

## 5. T3 `nliCell3QZECFICwt0corner`（GAP，未被本 kit 触及）

顶点值精确为 0 的事实不变，仍需**顶点精确恒等式**。x-空间导数 kit 对它**没有帮助**：
它缺的不是"导数"，是 `kernel(2,2,2) = 0` 的解析恒等式（或一个能在零值顶点起步的
单调性论证，而任何区间算术在零值点都跨零）。本车道不动它，也不建议用它做试点。

## 6. kit 的缺口（诚实账）

- **`dihXDivSqrtdeltaPosbranch` / `ldihXDivSqrtdeltaPosbranch` 的 Lean `HasDerivAt` 没做**。
  它们与 `solEuler` 的差别只有两处：`u = 4x₁Δ/Δ₄²`、`v = Δ₄/√(4x₁)`，外加 `ldih` 的
  `lfun(√x₁/2)` 因子（其导数 `−1/(4·0.26·√x₁)` 是常数倍）。`nb14_hasDerivAt_matan_div`
  与 `deltaXx1…6` 直接复用；估 **300–400 行**（同样的 6 轴 × 2 函数 + 一个 `lfun` 乘积层）。
  本轮没做是因为 T1 的 x1/x4 与 T2 的 `u` 包络都还没过，先把 solEuler 半边立住更有价值。
- `gamma3fXDivSqrtdelta`（T2 的核）本身的 `HasDerivAt` 没单独写，但它是
  `solEuler`/`ldih`/`lfun` 的线性组合，可由上述拼出来。

## 7. 复现

```bash
cd ~/repos/kepler-conjecture-lean4/lean
# 本机唯一可行口径：把 /tmp/xskit 放到 LEAN_PATH 最前，并给 -R（否则 import 会去 .lake 找）
LEAN_PATH="/tmp/xskit:$(lake env printenv LEAN_PATH)" \
  nice -n 19 lean -R /tmp/xskit -o /tmp/xskit/Kepler/NliBanks12.olean /tmp/xskit/Kepler/NliBanks12.lean
# 13 依赖 12、14 依赖 13，必须按序
# 认证（区间，纯 Python，无 Lean）
cd /tmp/xskit/scripts && python3 certify.py
```

口径说明（唯一一处）：工单说"只跑 `lake env lean <单文件>`"。跨文件 import 时
`lake env` 会把 `.lake/build/lib` 放在 `LEAN_PATH` 最前，于是 `Kepler.NliBanks12`
会先在 `.lake` 里找而失败；把 `/tmp/xskit` **前置**到 `LEAN_PATH` 并保留 `-R` 即可，
**没有写入任何 `.lake` 产物**（本车道的 olean 全部落在 `/tmp/xskit/Kepler/`）。
`/tmp/xskit/Kepler/` 里另有指向 `.lake/build/lib/lean/Kepler/*` 的**符号链接**（只读），
用途是让 `-R` 根也能解析仓库已有的 `Kepler.Text.*` olean。落库时这些链接不需要，
三个 `.lean` 直接放 `lean/Kepler/` 即可（import 名已按 `Kepler.*` 写死）。

## 8. 纪律核对

| 项 | 状态 |
|---|---|
| `axiom` / `sorry` / `admit` / `native_decide` | 0（正文里只有 docstring 提到这些词；`logs/` 的 axiom 审计全标准三） |
| 陈述改动 | 无（三个文件全部新增；未触碰 `Assembly.lean` / `PackingAuto21.lean`） |
| 新增 `sorry` | 0；`sorry` 净变化 **0** |
| axioms | 19 件关键定理逐条 `#print axioms` = `[propext, Classical.choice, Quot.sound]`；三个文件里 0 个 `axiom`/`sorry`，故 66 个声明都只依赖 import 的（标准三） |
| 编译 | 3 次独立 `-o` 编译，RC=0，0 error |
| 每文件行数 | 360 / 303 / 432 = 1095（均 ≤ 450；`NliBanks12` 原先 630 行已按要求拆成 12+13） |
| 主仓 | 本车道零 tracked 改动（`git status` 里的 3 项 M + 1 项 ?? 属别的车道） |
| `lake build` / `auto_gate.sh` / 地图仪器 | 未跑 |
| Lean 并发 | 实际 1（每次都等上一次结束） |

## 9. 「剩下 47 条里有没有被这套 kit 顺带解锁的」

**没有一条被"顺带"关闭。** 逐条对账：

- 上一轮定论是 **需 x-空间 kit 4 / 认证变号 46 / 被反证 1**。本 kit 把"4 条"里的
  **导数层**（`matan` 三支 + `solEuler` 六轴）做实了，4 条里 **3 条**（T1/T2/T3）
  的 solEuler 半边因此不再欠账；第 4 条（上一轮的 `QITNPEAv2` 以外的 x-kit 消费者）
  同理受益，但**都还需要符号认证**，一条都还不能落库。
- **46 条"认证变号"与本 kit 无关**：它们缺的是区间证书发射（w2-cert-pilot 的车道），
  不是导数。
- **1 条被反证**（`QITNPEAv2` 第一析取被反证）不变。
- 唯一"顺带"的收益是**方法层**：`ivlib.py` 里的做法（超越函数用 Lean 已证的级数界、
  `matanDeriv` 用**无相消**的级数形式、Δ/Δ₄ 用 centered 形式）可以直接搬给
  w2-cert-pilot 与后续 46 条，避免"自然区间扩张直接爆掉"这个坑——本轮的 T2 就是
  被这个坑挡住的。

## 10. 给编排者的三条建议

1. **T1 差得最少**：只差 x1/x4 在角点邻域 1 个盒上的单调性。若要一条银行开张，
   优先把 T1 的 ldih 四槽导数补上（300–400 行）+ x1/x4 两轴闭式界（500–800 行），
   是本轮之后**唯一**可估到"几百行落一条银行"的路径。
2. **T2 先做 Δ₄ 的单调分解**，否则再多的 B&B 盒都没用（`u` 的包络是依赖性问题）。
3. **T3 不要排期**：它要的是顶点恒等式，不是 kit。
