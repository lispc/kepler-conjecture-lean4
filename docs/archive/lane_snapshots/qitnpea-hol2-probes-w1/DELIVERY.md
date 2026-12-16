# DELIVERY — `qitnpea-hol2-probes-w1`（QITNPEA 重启门槛三探针）

日期 2026-11-28。基线 `eb17f51f`。工作树 `/tmp/qitnpea-hol2-probes-w1/wt`；
池 `/tmp/qitnpea-hol2-probes-w1/pool`（`cp -Rc` 复制 `lean/.lake-432/build/lib/lean`，
开池后 `find -type l` = 0；删除了池内 4 条指向主仓 `shadow/` 的自指链）。
主仓 **tracked 零改动**（`git status --porcelain` = 0 行，实测）。不 commit / 不 push /
不 `lake build` / 不跑全树 / 不跑证书农场 / 未新增任何 axiom/sorry/admit/native_decide /
未改 kit 陈述与定义（kit 源逐字节复制，SHA256 见 `logs/kit_sha256.txt`）。

## 0. 判词（三行表）

| 探针 | 按现状（`QITNPEA13031_N13` 实际发射的文本） | 最小修法后（本车道实测） | 性质 |
|---|---|---|---|
| `hev`/`heb` | **FAIL**：`(⟨镜像字面量⟩) = j54.v by rfl` 失败。① 字面量不是 kit 值（lo 高 326/2^256、hi 低 338/2^256，且方向**不 sound**：比 kit 区间更窄）；② 即便字面量正确，`rfl` 也不可能闭合（内核不归约 `Rat.mul`/`Rat.floor`） | **PASS**：`v54 = litKit` 已证（`ProbeHev.lean`，54 节点逐节点 `floor_eq_of`/`ceil_eq_of` + `norm_num`，标准三） | 表示/defeq 问题（两层根因） |
| `hw6` | **FAIL 3/6 轴**（i = 1,4,5）：`linarith failed` 于 `have h3 : lo - c ≤ x - c`（列 130），与 STATUS「3/6」逐轴一致 | **PASS 6/6**：`ProbeHw6Fix.lean`，去掉 `max` 等式、用 `c-lo ≤ w`/`hi-c ≤ w` 两分支 + `neg_le_neg`/`sub_le_sub_right` 纯序引理，标准三 | 纯 tactic 问题（数学为真：六轴 `wQ = max(c-lo, hi-c)` 精确成立，轴 0/2 是相等取 max） |
| `slack6` | **FAIL**：`slack6 leafJet = ⟨字面量⟩ by rfl` 失败，同 `hev` 的 defeq 不可行；且字面量 = **发射器镜像值**，与 kit 语义值不同 | **PASS（最小尺寸）**：`slack6 J = qB z1` 已证（`ProbeSlack.lean`，`v.lo - sum2q6 - errq6/2` 全链路，标准三） | 数值等式 + defeq 双层 |

**restart gate = BLOCKED（按 §10.4 口径，按现状重发同一首叶仍然过不了）。**
但三个机制在“正确的 kit 语义 + 逐节点字面量引理”下**全部可证**；缺口是发射器
语义与 unary box 稳定性，不是数学，也不是缺桥/缺引理。

## 1. 做了什么

1. **kit 原样编译**（4.32.2，单文件 `lean -o`）：`QitnpeaTaylor6` RC=0 12.73 s /
   2.73 GB（1 linter warning）；`QitnpeaKit6` RC=0 10.04 s / 3.37 GB（8 linter warning）；0 error；尾部 30 条
   `#print axioms` 全 = `[propext, Classical.choice, Quot.sound]`
   （`two_mul_div_one_add_sq_monotoneOn` 折行续行同）。
   与 `qitnpea-hol2-lean-leaf-w1` 的 kit_compile96 数字同量级，**kit 未改一字**。
2. **`hev` 探针**：把首叶 `j1..j54` 的 **v 通道**定义式转写成 54 个
   `QInterval` def（用 kit 自己的 `roundOut`/`QInterval.mul/add/neg`，无叶 proof
   term、无 `HOL2Jet6`、无 `f`/`D`/`wQ`），逐节点证明等于 kit 语义字面量。
3. **`hw6` 探针**：六轴各一条定理，(a) 发射器文本逐字复刻 → 复现 3/6 失败；
   (b) 分支无关修法 → 6/6 通过。
4. **`slack6` 探针**：最小 jet `J = hSub6 (hRat6 57/10000) (hRat6 0)`（箱
   `[0,1/10]^6`、`c = 0`、`wQ = 1/10`，**不需要 hMul6/hComp6 ⇒ 不依赖 hseg/hw6**），
   证 `slack6 J = qB z1`；负向探针：`rfl` 失败、发射器字面量（点 `57/10000`）失败。
5. **真叶数值诊断**（Python 双镜像，`src/slack_diag2.py`）：发射器语义 slack
   = 发射字面量（逐位相等，0.0020295396809705967）；kit 语义 slack
   = 0.0020295396809705698，Δ = **−2.703e-17**（仍 > 0）。
6. **新发现（重要，不是原工单内容）**：把 base/comp 值改成 `roundOut` 后，unary box
   的输入区间被加宽 2^-256，`sqrt_outer` 的“浮点 floor/ceil 外包围”**不再 sound**：
   在 sqrt 节点 #8 上断言失败（`I.lo = 4 − 4.21e-78`，`float(I.lo)=4.0` ⇒
   `floor(sqrt·1e12) = 2.000000000000`，其平方 4 > I.lo）。精确整数 sqrt 给出
   1999999999999，可修，但说明 box 生成器必须重做并重证 side conditions。
   复现：`src/sqrt_instability.py`，输出 `logs/sqrt_instability.log`。

## 1b. 为什么 `heb` 不单列第四个探针

`hebN : (⟨镜像字面量⟩) = VBq6 jK` 的 RHS 是
`⟨v.lo − (sum2q6 + errq6/2), v.hi + (sum2q6 + errq6/2)⟩`——与 `slack6` 完全同型的
“值通道 + g/e 通道”组合。它严格包含 `hev`（v 通道）与 `slack6`（`v.lo − (sum2+err/2)`）
两者的全部机制，只是把 54 个节点的 g/e 通道也拉进来；单独做一个 `heb` 探针会是
`slack6` 探针的真超集，不带来新的判定信息。按派单口径（`hev`/`hw6`/`slack6` 三项）
交付，`heb` 的结论由 `hev` + `slack6` 联合覆盖：**v 通道的取整位置（hev）与
值管道字面量（slack6）各自失败 ⇒ `heb` 按现状同样失败，修法同 §2.1**。
若未来要独立钉死 `heb`，最小构造 = `ProbeSlack` 的 jet 加一次 `hMul6`（需要 hseg/hw6），
即 `VBq6` 的交叉项路径；本车道未做（超出三探针口径），标 UNRESOLVED 但机制已覆盖。

## 2. 精确缺口（按 §10.4 “最小修法”口径）

1. **发射器镜像的 roundOut 位置错**：`src/jet6.py` 的 `j_rat`/`j_coord`/`j_const`
   与 `j_comp` 的 value 通道不做 `round_out`，而 kit 的 `hRat6`/`hCoord6`/`hCst6`/
   `hComp6` 一律 `roundOut`。首叶 `hev/heb` 的字面量正是这个未取整的镜像值
   （实测 `emit54 − kit54`：lo `+326/2^256`、hi `−338/2^256`）。
   ⇒ 修法：镜像在这四类节点后加 `round_out`，逐节点重新生成字面量。
2. **`rfl` 是错误证明手段（永久）**：内核不归约 2^256 尺度的 `Rat.mul`（gcd 归一）
   与 `Rat.floor`/`Rat.ceil`（`Nat.div`），**连 `roundOut (const (1/2))` 的 `rfl`
   都失败**（`ProbeHevNeg.lean`、`ProbeReduce*.lean`）。任何 `roundOut`/`slack6`
   等式只能用 `Rat.floor_le/le_floor_iff/floor_lt_iff`（本车道封装为
   `floor_eq_of`/`ceil_eq_of`/`floor_div_eq_of`/`ceil_div_eq_of`）+ `norm_num`，
   **逐节点**做（不要指望一个巨型 `rfl`/`simp` 项；54 节点全链在
   `ProbeHev.lean` 用逐节点引理通过，3.60 s / 3.21 GB）。
3. **`hw6` 的发射文本要换**：`max` 等式本身可证（六轴 `norm_num` 都过），失败点在
   `rw [abs_le, hw]` 之后的 `linarith`：它无法在“cast-of-rat-division”原子下完成
   `4 - c ≤ x - c`（由 `4 ≤ x`）这类**同原子消去**（轴 1/4/5 的 lo 恰是整数 4，
   轴 0/2/3 不是 ⇒ 3/6）。修法：`c-lo ≤ w`、`hi-c ≤ w` 两分支 + 纯序引理
   （`ProbeHw6Fix.lean`）。
4. **unary box 必须重算并重证**：见 §1.6；`atnUnaryBox` 的 `(by norm_num)` 侧条件
   同样要在**取整后**的输入上重跑（本车道只实测了 sqrt 的不稳定，atn/inv 未逐一验证，
   标 UNRESOLVED）。

## 3. ERRATA（不编，按实测改口径）

- **`docs/nli-campaign.md` §10.3 / 快照 `STATUS.md` 把 hw6 失败写成「max 情形」**：
  实测 **`hw : w = max (c-lo) (hi-c)` 在六轴全部通过**；失败在随后的
  `h3`/`h4`（`linarith` 对 cast-rational 原子的同原子消去）。性质是 tactic 问题，
  不是 `max` 分支选错，也不是数值不等。建议下一版 §10.3 改为「hw6 的 linarith
  分支传递（cast-rational 原子）3/6 轴」。
- **§10.3 未记录 unary box 对 2^-256 取整的不稳定性**（本车道新发现，见 §1.6）。
  它不是首叶末轮 7 个错误的一部分（首叶还没走到重算 box），但会阻塞“把 base 取整”
  这条 hev 修法的落地，必须在重启工单里单列。
- 首叶 `hev` 的失败被描述为「roundOut 计算通道与镜像字面量的 defeq 未建立」——
  本车道实测这是**两层**问题（字面量数值本身也不对，且 `rfl` 在内核不可行），
  不是单纯“没证出来”。数值误差 2^-247 量级（相对 slack 2e-3 可忽略），但方向
  比 kit 区间更窄，作为 outer bound **不 sound**。

## 4. 下一步建议（不在本车道执行）

1. 先做**发射器 v2**：镜像全程 `round_out`（rat/coord/const/comp），字面量按
   `qB z`（整数分子 / `roundB`）形状发射；每节点附一条
   `floor_eq_of`/`ceil_eq_of` 风格的 Lean 证明（本车道模板在
   `ProbeHev.lean` §Layer 1，可直接机械化生成）。
2. unary box 同时重做：`sqrt` 用**精确整数 sqrt**（`Nat.sqrt`/`isqrt` on
   `x·10^24`）取外包围，`atn`/`inv` 用取整后端点重跑 `norm_num` 侧条件；
   先做一个“取整后 box 自检”小探针（12 sqrt + 6 atn + 26 inv）再谈首叶。
3. `hw6` 直接换 `ProbeHw6Fix.lean` 的分支无关模板（陈述不变）。
4. **不要**再走“rfl 大项”或“`norm_num` 一把梭整条链”的路线：内核归约不可能
   （本车道已用最小反例钉死）。
5. 真叶 slack 的 2.7e-17 差距远小于 slack 2e-3，数学上没有风险；但若要 leaf 的
   `hslack` 成立，字面量必须换成 kit 语义值（第 1 条自动带来）。

## 5. 资源与合规

- 全部编译 `nice -n 19`、单文件 `lean -o`、护栏（pressure=1；lean 进程 ≤3；
  本车道同一时刻 ≤1）。最高 RSS 3.37 GB（kit），远低于 24 GB 护栏。
- 未跑 `lake build` / 全树 / 地图仪器；未动 certtm / 585 / landed 文件。
- 主仓 `git status --porcelain` = 0 行（收线前实测）。
- 产物清单：`lean/Probe*.lean`（探针 + 归约/linarith 二分探针）、`src/*.py`
  （生成器 + 双镜像诊断 + sqrt 不稳定复现）、`out/*.json`、`logs/*`（24 份）、
  `compile.sh`、`SHA256`（kit 源 + 六份探针源）。
