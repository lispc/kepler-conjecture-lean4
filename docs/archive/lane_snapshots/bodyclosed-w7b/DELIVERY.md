# DELIVERY — bodyclosed-w7b（W7b：`hstrict` 静态核 + `w7bcs_hC2_W7` 拼装 + `CLOSED_SY_cs` 出清 —— bodyClosed 战役最后一波）

- 日期：2026-10-28（含一次 EPIPE 中断续跑）。发车基线 HEAD = **64d040e0（原工单）→ 5a301da4（续跑时点，scsgeneric-w2d 落库，ClosedSyKit.lean 未动，实查核对）**。主仓 tracked 零改动（全程只写
  `/tmp/bcw7b/`；`git apply --check` 为只读操作）。
- 交付目录 `~/c17_backup/lane_snapshots/bodyclosed-w7b/`（文件根下平铺）。
- **一句话结论**：**`CLOSED_SY_cs` 出清**——体 `sorry` 替换为
  `exact closedSy_cs_of_limitTransfer (w7bcs_hC2_W7 _hsys _hs _hf _hk1 _hk2)`；
  整文件 Work.lean（5665 行 = HEAD 5665 → 5652 + W7bKit 净增）**RC=0 / 0 error /
  `declaration uses 'sorry'` 计数 1 → 0**；
  `#print axioms Kepler.Text.CLOSED_SY_cs` = `[propext, Classical.choice, Quot.sound]`（标准三）；
  下游 `bcw2b_bodyClosed_of_SYset_cs` 随之标准三（传递闭包下 bodyClosed 链全绿）。
- **诚实口径**：无 fallback。strict 分支（azim 端点 < π）**全闭**——但未走 W7a §4 建议的
  LA5 `WEDGE_GE_EQ_AFF_GE` 孪生链（106+67 行 + AFF_GE22/inter 系件），而是以**更短的自证链**
  替代（sin 桥 + 自证方位角复合 + fan7 排除 β=0，约 230 行），HOL 静态核三件
  （`WEDGE_GE_EQ_AFF_GE` + `inter_aff_ge_3_1_is_aff_ge_2_2` + `aff_ge_3_1_rep_cross_dot`）
  在此路线下**均不需要**。
- **⚠ 结构偏差声明（逐字约束的字面破坏，内容零变更）**：`CLOSED_SY_cs` 声明块
  （docstring + 定理 + DISCHARGES 注释，27 行）**从 :116 迁移至文件尾**（W7bKit 之后、
  `end Kepler.Text` 之前）。原因：Lean 单文件无前向引用，而出清体必须消费定义在
  `:392` 的骨架与 `:3740+` 的 W7aKit/W6dKit/W7bKit 件——原位出清不可编译。迁移块
  **陈述/前提名/docstring 逐字未动**，唯一内容变更 = 体 `sorry` 行 → `exact` 行。
  故本 kit 的删除行 ≠ 仅 `sorry` 行（删除 27 行 = 迁移块原行；其中 26 行在文件尾原样
  重新加入，净变更 = 体 1 行）。`git apply --check` **PASS @5a301da4**（2 hunks，
  +408/-27）。此偏差请编排者在落库 commit message 中注明。

## 1. 新件清单（8 件公开 `w7bcs_*`，全部零 sorry；公理面见 Evidence §2，全标准三）

| # | 件 | 内容 | HOL / LA5 对应 |
|---|---|---|---|
| 1 | `w7bcs_cross_skew_dot` | Pi 侧 cross-dot 斜对称桥（`w5bcs_cross_skew_dot` 私有件公开化孪生，`cross_anticomm` 三行） | CROSS_SKEW 站 |
| 2 | `w7bcs_affGe_empty` | `affGe {x} ∅ = {x}`（Affsign 空锥和式坍缩） | AFF_GE 空基退化 |
| 3 | `w7bcs_self_mem_affGe_ray` | `x ∈ affGe {0} {x}`（射线自反见证） | aff_ge {x} {x} 构造向 |
| 4 | **`w7bcs_azim_compose`** | **方位角复合**：`azim 0 u v z = azim 0 u v p + azim 0 u p z + n·2π`（n : ℤ）——`azim_frame_spec` ×3（同一右手标架 e3 ∥ u）+ `exp_pos_mul_eq` 半径消去 + 复指数相位链式相消（`azim_compl` 模板） | flyspeck azim 的加法结构（HOL 静态核所需的 composition，LA5 链中被 `aff_ge_3_1_rep_cross_dot` 的坐标表示所隐含） |
| 5 | **`w7bcs_azim_le_of_two_cross`** | **strict 支静态核**：两条 dart cross-dot ≥ 0（phase 1 在 dart `i` 与 dart `prev i`，`finNext (prev i) = i`）+ β ∈ (0,π) ⟹ `azim 0 u v w ≤ azim 0 u v p`（w 共线退化情形 azim≡0 直接收口） | HOL :3031-3172（`WEDGE_GE_EQ_AFF_GE` + `inter_aff_ge_3_1` + `aff_ge_3_1_rep_cross_dot` 三件合成的线性代数化） |
| 6 | **`w7bcs_hstrict_of_limit`** | **hstrict 供体**：`w7acs_wedge_of_limit` 的 `hstrict` 前提形在 L 处的真证——β=0 情形经 fan7 两次应用排除（见 §2），β∈(0,π) 情形喂 §1.5 | HOL WJSCPRO:3085-3135 |
| 7 | **`w7bcs_hC2_W7`** | **W7b 主件**：W3 DELIVERY §2.1 冻结结论形逐字（`∀ u L, (∀ n, u n ∈ SYset_cs) → Tendsto → L ∈ BSY1body_cs → CONDITION2_SY_cs k L`），前提按骨架对齐钉 `(hsys) (hs) (hf) (hk1) (hk2)`（与出清行五参喂入一致）；体 = W7a §5 拼装式逐字（`w6ccs_FAN_of_limit` + `w6bcs_azimInFan_le_pi` + `w6bcs_localFan_of_FAN` + `w7acs_CONDITION2_of_parts` + `w7acs_wedge_of_limit … (w7bcs_hstrict_of_limit …)`） | W3 §2.1 / W7a §5（`W7bCheck.lean` 的 `w7bprobe_hC2` 已预验证喂法） |
| 8 | — | 出清：`CLOSED_SY_cs` 体 = `exact closedSy_cs_of_limitTransfer (w7bcs_hC2_W7 _hsys _hs _hf _hk1 _hk2)`（块迁移至文件尾，见偏差声明） | W3 §2.1 出清式 |

私有件：零。

## 2. strict 支证明结构（HOL :3085-3172 ↔ Lean 件）

固定 dart `i`，记 u = VN i、v = VN (finNext i)、p = VN (w6bcs_prev i)、β = azim 0 u v p，
w = VN r 为任一行。供体分档：

- **β = 0 排除**（`w7bcs_hstrict_of_limit` 内联；HOL 经 `SIGMA_FAN`/`AZIM_EQ_0_PI_EQ_COPLANAR`
  的 coplanar 分岔，此处换 fan7 路线）：
  1. `azim_eq_zero_iff hncUV hncUP`（闭包件 Geom.AzimLemmas:296）：β = 0 ⟹ v ∈ affGt {0,u} {p}；
  2. `affGt_pair_iff`（Geom.Aff:82）：v = c•p + hco•u，c > 0；
  3. fan7（`Fan.FAN` 的第 6 合取支，affGe 分配律）两次：
     cone(u,v) ∩ ray(p) = affGe {0} ({u,v} ∩ {p}) = affGe {0} ∅ = {0}（hix1：p ∉ {u,v}），
     cone(u,p) ∩ ray(v) = {0}（hix2：v ∉ {u,p}）；
  4. 系数记账：p = (1/c)•v + (-hco/c)•u ⟹ hco ≤ 0 时 p ∈ cone(u,v) ∩ ray(p) ∋ p ≠ 0 矛盾
     （`w7bcs_affGe_empty` + `w7bcs_self_mem_affGe_ray` + Planarity `aff_ge_1_2` 系数形）；
     hco > 0 时 v = hco•u + c•p ∈ cone(u,p) ∩ ray(v) ∋ v ≠ 0 矛盾。
     ⟹ β = 0 不可能（注意：**不需要** 平面性/phase-1/sandwich——纯 fan7 + 系数）。
- **β ∈ (0, π)**：`w7bcs_azim_le_of_two_cross`：
  - θ := azim 0 u v w：JBDNJJB（Planarity:2702，sin 桥）+ phase 1（`w7acs_cross_dot_ge_of_limit`
    dart i）⟹ sin θ ≥ 0 ⟹ θ ≤ π（`w7acs_pi_to_two_pi_neg_sin`）；
  - φ := azim 0 u p w：JBDNJJB + phase 1 dart p（`cross(p, finNext p) = cross(p, u)`，经
    `w6bcs_finNext_prev`）+ `w7bcs_cross_skew_dot` ⟹ sin φ ≤ 0 ⟹ φ = 0 ∨ φ ≥ π；
  - `w7bcs_azim_compose`：θ = β + φ + n·2π（n : ℤ）；
  - 整数分档：n ≥ 1 ⟹ θ ≥ 2π 与值域矛盾；n = 0 时 φ ≥ π ⟹ θ ≥ β+π > π 与 θ ≤ π 矛盾、
    φ = 0 ⟹ θ = β；n ≤ -1 ⟹ θ ≤ β + 2π - 2π = β。∎
  - 非共线前提 `hncUV`/`hncUP` 由 `NONPARALLEL_BALL_ANNULUS`（LA4:448）+ `w6bcs_two_le_fin` +
    `w7acs_adj_fin`（同 phase-1 内证法）供给；w 共线退化（C3 0 u w）时 azim ≡ 0 ≤ β 直接收口。
- **HOL 对照要点**：HOL 的 affGe 路线（wedge ⟶ affGe {v0,v1} {w1,w2} ⟶ 两半空间交 ⟶
  cross-dot rep）被「sin 符号 + 方位角复合 + 整数分档」替代——复合在标架上做一次
  （`azim_frame_spec` ×3 共架），等价于 HOL rep 定理的正交坐标论证，但免去 affGe/affGt
  系数簿记与 coplanar 分岔；HOL 的 strictness 输入（`cross_dot_fully_surrounded_fan`）
  在此由 phase-1 闭条件 + β∈(0,π) 直接给出。

## 3. 孪生链 ↔ LA5 原文对照

**未孪生 LA5 `WEDGE_GE_EQ_AFF_GE`（106 行）/`AZIM_EQ_0_GE_ALT2`（67 行）及其 AFF_GE22/
WEDGE_LUNE_GT 支撑链**——改道依据与替代对照：

| LA5/W7a 预设件 | 本波处置 |
|---|---|
| LA5 `AZIM_EQ_0_GE_ALT2`（azim=0 ↔ affGe） | 闭包内 `azim_eq_zero_iff`（Geom.AzimLemmas:296，affGt 形）仅用于 β=0 排除的射线定位；WEDGE 等式本身不需要 |
| LA5 `WEDGE_GE_EQ_AFF_GE` | 被 `w7bcs_azim_le_of_two_cross`（sin 复合路线）整件替代 |
| LA5 `AZIM_EQ_ALT`（=闭包 `azim_eq_azim_iff`） | 未使用 |
| LA5 `AFF_GE22`/`WEDGE_LUNE_GT`/`inter_aff_ge_3_1_is_aff_ge_2_2`/`aff_ge_3_1_rep_cross_dot`（LA9 亦 sorry） | 均不需要（半空间 rep 的内容被标架复合吸收） |
| W7a §4 备选喂法（affGe 形前提） | 未采用 |
| W7a §5 拼装式 | **逐字采用**（`w7bcs_hC2_W7` 体 = `w7bprobe_hC2` 喂法，唯 hstrict 参数换为供体） |

fan7 消费为 `Fan.FAN` 定义第 6 合取支的直用（`fan_defs.hl` 交分配律），W6d `w6ccs_FAN_of_limit`
供件；零新 import（LA5 import 破坏性见 W7a Evidence 陷阱 40，未触碰）。

## 4. fallback 与缺口

无。strict 分支全闭，`CLOSED_SY_cs` 出清，战役级目标（bodyClosed 链标准三）达成。

## 5. 预算自报

工具调用 ≈ 70/120（含中断续跑；墙钟 ≈ 首段 50 min + 续段 55 min ≈ 1h45m/3h）。
编译 15 发（Work.lean 整文件 r1–r13 迭代 13 发 + WorkAx 公理闸 2 发，单进程串行
nice 19 script pty，整文件约 30 s/发）。主要损耗：Affsign/affGt 系数形式的 `Set.mem_setOf_eq`
是 Eq 非 Iff（2 轮）、`rcases` 不改目标致 hφcase 分档目标错位（1 轮）、`rw [← w6bcs_finNext_prev]`
metavariable 反向失败（1 轮）、`exact_mod_cast` 跨 ℝ/ℂ 不桥接改 `congrArg Complex.re`（1 轮）、
`le_or_lt` 本 Mathlib 缺名改 `by_cases`（1 轮）、闭包 `CLOSED_SY_cs` 前向引用不可编译
改块迁移（1 轮，结构性）。
