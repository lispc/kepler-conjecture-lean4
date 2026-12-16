# DELIVERY — ox3q1h-s2a-interactive-w1（2026-11-18 凌晨，任务完成，停轮交闸）

## 交付物

`lean/Kepler/Text/Ox3q1hS2aBox5Y4.lean`（495 行，全新文件）——S2a box5/y4 试点
**四件二阶偏导全绿**（超越工单的 ①②，含 ③ x1 重件）：

| 定理 | 内容 | axioms |
|---|---|---|
| `hasDerivAt_quad_s2a` | 二次式导数 helper（Gamma4Deriv 私有件的非私有复制，idiom 逐字同源） | 恰标准三 |
| `dihXf_second_deriv_x4` | ∂²dihXf/∂x₄²（v9 形态重建；值 = −4x₁²Δ₄/(√u·4x₁Δ)） | 恰标准三 |
| `dihXf_second_deriv_x5` | ∂²dihXf/∂x₅²（重写；值 = 商法则形 over (√u·u₁₃₅)²） | 恰标准三 |
| `dihXf_second_deriv_x6` | ∂²dihXf/∂x₆²（重写；值 = 商法则形 over (√u·u₁₂₆)²） | 恰标准三 |
| `dihXf_second_deriv_x1` | ∂²dihXf/∂x₁²（新写；g4dDihX1 大式求导，值 = 商法则形 over (√u·u₁₂₆·u₁₃₅)²） | 恰标准三 |

验收三件套（本 lane 亲跑，`probe_v35.log`）：
1. `lake env lean <file>` **RC=0，0 error**；
2. 逐定理 `#print axioms` **恰 `[propext, Classical.choice, Quot.sound]`，零 sorryAx**；
3. `rg "sorry|native_decide|admit|^axiom|sorryAx"` 仅头注声明行（第 11 行），零实体。

工件（快照 `~/c17_backup/lane_snapshots/ox3q1h-s2a-interactive-w1/`）：
- `lean/Kepler/Text/Ox3q1hS2aBox5Y4.lean`（整文件，与 /tmp 工作区逐字节一致）
- `patch_s2a_box5y4_full.diff`（new-file diff，a/lean… b/lean… 双侧合规，
  /tmp 迷你 git 仓 `git apply --check` PASS）
- `logs/probe_sig.lean` + `logs/probe_v28–v35.log`（八轮全记录）
- `b/START.md`（开场理解 + 计划）

## 编排者落库须知（重要）

1. **主仓 `lean/Kepler/Text/Ox3q1hS2aBox5Y4.lean` 现存 untracked 旧 WIP（217 行，
   前任基线，含自由变量 t 与两处数学错）**——落库前先删它再
   `git apply patch_s2a_box5y4_full.diff`（否则 new-file patch 撞 already exists），
   或直接 `cp` 快照整文件覆盖后 `git add`。二选一，结果等价。
2. 零删除 diff（纯新文件）→ NOTES-LANE 规则 5 豁免路径适用；闸的 roots 步
   （已禁用）不作为拒绝理由；验收以编排者亲跑 `#print axioms` 为准。
3. 主仓 tracked 文件本 lane 零改动（全程 /tmp 工作区）。

## 与前任交接包的差异（本 lane 实际做了什么）

- **x4 件**：v27 基线链（hu'/sqrt/inv/const_mul 全部 ascription 已验证）保留；
  尾部由 `unfold; exact h2`（值序/函数双不匹配）改为 **`hsqrt2`（`rw [pow_two] +
  Real.mul_self_sqrt`——v27 的 `Real.sq_sqrt` 是错引：sq_sqrt 证 √(a²)=a 而非 (√a)²=a）**
  + 显名 `hv4` 值等式 + `h2.congr_deriv hv4`。
- **x5/x6 件**：放弃 217 行版重写。该版三处硬伤：① 大量自由变量 `t` 出现在值式与
  陈述（v17 日志 unknown t 根因）；② `up135 = upsX x1 x3 x5` 是 x5 的**二次式**
  （斜率 `2*x1+2*x3-2*t`，非 -1）；③ `deltaX5` 的 x6-斜率 = `x2+x3-x4`（非 `x3-x4`，
  漏了 `+x2` 项）。重写版全链显式 ascription + 具名 hv 值等式 + 显式 `rw [show…]`
  函数换形，语句值 = 链原生形（收口纯 `exact h2`，零 congr/ring 尾巴）。
- **x1 件**：全新。deltaX 对 x1 二次（a=-x4）、deltaX4 对 x1 二次（a=-1，斜率恰 =
  K = -2x₁+x₂+x₃-2x₄+x₅+x₆）、g4dDX1 斜率 -2x₄（常数）、sqrt 件走 `4*t*Δ(t)` 链
  （值 4(Δ+x₁G1)/(2√u)，与 landed `dihXf_hasDerivAt_x1` 内部链同形）、u₁₂₆/u₁₃₅
  二次（斜率 2x₂+2x₆-2x₁ / 2x₃+2x₅-2x₁）；N(t)=A+B−C 三积商法则；分母非零由
  `g4d_ups_delta`（Δ₄²+4x₁Δ = u₁₂₆·u₁₃₅）+ 正性推出。收口 `rw [hfun]; exact hND`。

## 方法论沉淀（48 盒 × 6 坐标量产直接可用）

1. **Mathlib 签名（本版实测）**：`HasDerivAt.add_const (c) (hc)` —— c 在前、且结论值
   = f'（+c·0 已在语句内归约，勿再写 `+ 0`）；`const_mul (c) (hc)`、`hasDerivAt_const
   (x) (c)` 同为 c/x 在前；`mul/div` 的函数是 Pi 形 `c*d`/`c/d`；`inv` 值 `-c'/c x^2`。
2. **`(X)/(Y)` 在 ℝ 上对 lambda 是 defeq（rfl）**——x4 件函数侧无需换形；但
   `Neg.neg t ≠ mul (-1) t`（非 defeq）——quad 正形必须逐字 `-1 * (t*t)`。
3. **收口范式**：语句值 = 链原生形（Mathlib 引理输出的未归约形状），终步纯
   `exact`；如需归一形，用**具名 hv** + `congr_deriv hv`（勿在实参位匿名 `by ring`，
   元变量求值次序有坑，§7.1-6 同源）。
4. **paren 纪律**：值式 >30 行时先写深度账（每行 ±计数）再落盘；`Term / (DEN) x1`
   中 `(DEN)` 后直接跟点变量会被吃成函数应用——整值最外层必须包一层。
5. 每轮探针前 guard（真 lean 进程 ≤2——grep 需排除 `CleanupPrepare*`/`/usr/bin/time`
   噪音；pressure<2），单文件 `lake env lean`，WIP+log 每轮落 /tmp 与快照。

## 轮次账

R1 签名微探针 → R2 v28（x4/x5/x6 一发全绿）→ R3 v29（x1 追加，4 错）→
R4 v30（全文件重写，parse 2 错）→ R5 v31/v32/v33（paren 配平三轮，脚本化后定位）→
R6 v34（`(den) x1` 应用陷阱）→ R7 v35 **全绿**。数学面零缺口（预检背书），
全程零新 sorry/axiom、零主仓 tracked 改动。

## 未竟项（后续批次）

- **④ margin″_y4 ≤ 0 ≤ K_y4 装配 + KENV 回填**：需 Gamma4Concave 的 volY″ 链 +
  Gamma4Env 包络模式 + dihY″_y4 的 18 槽 dihXf 二阶链装配（~350+ 行，独立批）。
  本件四条二阶偏导是该装配的全部 dihXf 侧积木（x1/x4/x5/x6 四槽齐）。
- K41=0.864（KENV）vs 预检真值 0.864：装配批回填时按 dyadic 上取整复核。
