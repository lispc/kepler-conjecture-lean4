# DELIVERY — nli-algebraize-fat1-w2（2026-11-18/19）

**状态：Phase 0 全绿交付 + Phase 1 部分小件真证 + pilot 定标进行中（未闭合 bank，未写 −1）。**
主仓零改动（无 patch）；SORRIED 51 不变。零新 axiom/sorry/admit/native_decide。

## 0. 交付物清单

| 件 | 状态 | 位置 |
|---|---|---|
| 修复后误差账 REPAIRED_LEDGER.md | **全绿**（n=4/n=5 各 94 机器断言 PASS） | 快照根 |
| 符号感知 atan 夹逼 T5/T7（全局单侧） | **真证，标准三** | `src/NliQitnpea12Atan.lean` |
| 组结构 + 系数勘误（r2_groups） | **机器验证**（分解对 gamma4fgcy 1e-62） | `src/r2_groups.py` + log |
| enclosure pilot（r3 预探 + r5 精确 + 内核计时） | **完成，NO-GO 判定 + 重启路线** | `src/r3_pilot.py`、`src/r5_exact.py`、`src/SynthLeaf.lean` + logs |
| 一阶 Taylor 下界叶（重启路线） | 设计移交，未实现 | §3 |
| Lean 装配（bank 真证） | **未交**（暂缓） | — |

## 1. Phase 0：修复后的误差账（全绿）

两个审计闸都闭合，另有三个 self-audit 发现（§2）。基线数字（n=5）：

- 两半 ρ（修正后）= **0.08631 / 0.09623 < 1/3**；8 区不变；bB+ G3 单件
  Hermite（有理锚 −0.811112）合格，无需加切/换 T7/加区。
- G4 跨零片符号感知（T7 负片 24/15625 点，T5 正片），负侧 T5 用量 = 0 机器断言。
- 全部 Hermite 段 h′ 恰一次内部变号（+ 后 −），证书形态断言通过。
- 逐组断言：t̂ 全覆盖锚区间、t̂−t ≥ 0、sign(Y)=sign(t̂)、局部方向 ≥ 0；
  √ 核双侧界全网格；6 slab p>0 ∧ rad2>2；外延 bB 主支 min 0.0350 > 0。

详见 REPAIRED_LEDGER.md（含 §6 ERRATA）。

## 2. Self-audit 发现（比审计闸更深）

1. **审计脚本 s_hi 转录偏差**：`local_bound_audit.py` 用 `D<=m1`，m12 实为 `D<=Dmid`。
   两者皆合法上界，但前者在 D∈(m1,Dmid] 松 30 倍——审计的 bB+ G3 −5.15e−5 失败
   部分是这个松版本的产物；用 m12 原定义 + 有理锚，bB+ G3 单件通过。
2. **系数转录错（scout 源头）**：γ4 的 lmfun·dihY atn2 系数实为 +(8mm2/π)·lmfun，
   scout/m12 各多加 −2mm1/π。已对 gamma4fgcy 数值验证到 1e-62；修正后 ρ 如上，
   方向保守、结论增强。
3. **18 项 atn2 归并为 6 个精确三元组**（t 多项式恒等）：Lean 侧只需 6 个 t-函数。
4. **装配路线简化**：最终证明无需 Hermite/T5/T7 夹逼层——
   atan(t_g) ≤ atan(B_g)（单调性）+ atan(B_g) 二进夹逼（树内 32 阶 Taylor 引擎）
   即得组上界 U_g；gap/夹逼两层 slack 整层消失。T5/T7 已证留作备选。
   义务清单：6 t-上界 enclosure + 6 atan(B_g) 夹逼 + G 正性 checkPos + slab/Δ + 接线。

## 3. Phase 1 pilot（gating，已出数据）

- **G 的形式**（每半区一个 IExpr，无 div/trans/ite 节点）：sqrt(Δ)/12 − 4·mm1_hi
  + 4·mm2_lo·Σlm + Σ_g cs_g(lo 口径)·U_g，常数全 Dyadic。
- **精确 Dyadic 语义模拟（r5_exact.py，修复 Δ4 两项符号 + 除法角点后可信）**：
  - 整半盒 G 区间 = [−3.04, −1.89]（bB-）/ [−2.85, −1.76]（bB+），
    而 G 的真值域 = γ4 真值域 ⊂ [0.081, 0.16]：**朴素区间评估的相关性损失
    是致命的**（Δ 区间宽 350 vs 真值域 62）。
  - 贪婪分裂（每次剖最劣叶的最宽轴）6000 步仅把 min G.lo 从 −3.04 抬到 −0.56
    （需 > +0.0114），步均改善持续衰减 ⇒ 外推需 **10⁵–10⁶ 叶/半区**。
  - 表达式整形（按变量分组因式分解）**失败**：U₄ 内 m₁−x₂x₃−x₅x₆ 的互相关
    抵消不可约（Cayley-Menger 本质）。
- **合成 leaf 内核计时**（70 节点 AST，`decide +kernel`）：整文件编译 3.77 s、
  峰值 RSS 132 MB ⇒ 每叶内核 ~1–2 s。10⁵ 叶 ⇒ 1–2 天串行内核时间，不可行。
- **裁决：朴素 checkPos/IExpr 区间路线对本盒 NO-GO**（不是陈述假，是
  评估不收敛；TSKAJXY 当年同为该现象，靠 TM hulls 解决——CertTM 属 hold 层）。
- **可重启路线（建议）**：手搓一阶 Taylor 下界叶（emitter 侧
  `const(Δ(c)) + Σ const(∂ᵢΔ(c))·(yᵢ−cᵢ) − const(R₂)`；R₂ 由 Q(δ)=Δ−Taylor₁
  的朴素 enclosure 在小 δ 盒上自然收紧给出；一次 `ring` 证恒等式 + 每叶
  checkPos(Q+R₂)（小盒上紧））。预计 10³–10⁴ 叶/半区，内核 30–60 min 级。
  这是"新表示级"工作量，超出本车道剩余预算，按工单暂缓、数据移交。

## 4. 已证 Lean 小件

`NliQitnpea12Atan.lean`（140 行，import Mathlib）：
- `nliq12_arctan_le_t5`：arctan t ≤ t − t³/3 + t⁵/5（t ≥ 0，全局）；
- `nliq12_arctan_le_t7_neg`：arctan t ≤ t − t³/3 + t⁵/5 − t⁷/7（t ≤ 0，全局）。
编译 RC=0（4.8 s），0 error，`#print axioms` 两者均恰
`[propext, Classical.choice, Quot.sound]`（log：`logs/lean_nliq12_atan.log`）。
注：按 §2-4 简化路线，这两件非最终装配所必需，留作端点夹逼备选。

## 5. 风险与 caveat

- 全部数值 = ESTIMATE（60–80 dps 网格/精确有理区间；网格导航不是证明）。
- r3 的 mpmath iv 非验证库，仅作预探；可信口径以 r5 精确 Dyadic 模拟为准。
- lmfun 支段子化（y1 折点两半、y3/y2/y5/y6 左支、y4 ≡ 0）需要 4 条小引理
  （盒界直接给），未写。
- hminus 用数值根 1.23175442209…（∈ nb17_hminus_bounds 有理档），Lean 侧走档端点。
- pilot 若判 GO，量产叶数与 TSKAJXY（6,512 叶农场）同数量级风险已在 r5 评估中。

## 6. 未闭合（明确）

bank_QITNPEA1_1_2 未真证：t-enclosure ×6、atan(B_g) 夹逼 ×6、G 正性叶、
slab ×6、Δ>0、atn2 分支 ×6、覆盖引理、Assembly 接线——全部未交。
pilot 已判朴素区间路线 NO-GO（10⁵–10⁶ 叶/半区，内核 1–2 天）；建议重启路线 =
一阶 Taylor 下界叶（§3），预计 10³–10⁴ 叶/半区。状态：**暂缓（可重启）**，
已验小件（T5/T7、修复账、设计 + 数据）全部可复用。
