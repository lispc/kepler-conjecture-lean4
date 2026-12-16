# DELIVERY — ztg-joint6-build-w1, W0 (L0 kit)

车道 `ztg-joint6-build-w1`（用户 2026-11-20 批「先启动 joint-6 W0–W4」）。
本件为 **W0 交付**：按 SCOUT §4.B/§5/§6 的 L0 规格，一次性的
joint-6 角点表施工工具 kit。工作区 `/tmp/ztg-joint6-build-w1/`；
产物快照 `~/c17_backup/lane_snapshots/ztg-joint6-build-w1/`。

## 0. 一句话判词

W0 完成：**`Kepler.Text.ZTGJointKit`（新文件，纯新增 690 行）**——
atn2 上界镜像、dihY 三分支归约、sqrt/atan 括号 kit、认证 D 值小比率
arctan 括号（5/133、19/119、21/179 直括 + 69/64、69/50、79/100、9/13
装配括号）、ztgG→dihY 多项式桥、`Fin 6` slice 装配模板（boxInf 世界）、
点态两标量装配 `ztg_main_pos_of_gD`、盒边/lmfun 角点常数、两枚端到端
冒烟（其中一枚是 **0_0_0_0 的真实 W3 角点 `(2hplus, 2⁵)`**）。
零删除、零既有模块改动、零陈述改动、零解冻；全程岛协议编译（主仓
tracked 零改动）。

## 1. 交付物清单

| 件 | 说明 |
|---|---|
| `patch.diff` | 纯新增 `lean/Kepler/Text/ZTGJointKit.lean`（690 行）；`git apply --check` PASS（对交付时刻 HEAD `fa40f806`，2026-11-20 10:20 复验；HEAD 前移后纯新增单文件 diff 无 base 依赖，重跑 `--check` 即可） |
| `ZTGJointKit.lean` | W0 模块本体（快照内同内容） |
| `logs/compile_w0_*.txt` | 岛协议编译实录（RC / error 计数 / 墙钟 / RSS） |
| `probe/corner_atn2_probe.py` + `probe/corner_atn2.json` | 角点 atn2 分支普查（[sampled]，定 W0 kit 形状的依据） |
| `probe/bracket_constants.py` | 括号常量计算 + Taylor 可行性核查（order-32 wrapper 的 1e-11 尾门全过） |
| `Evidence.md` | 双检证据 + 自审计名清单 + 给编排者的亲跑探针名单 |

## 2. 模块内容（与 SCOUT L0 缺件清单逐项对账）

SCOUT §5「六债尚缺」列出的 L0 缺件 vs 本件：

| SCOUT 缺件 | 本件交付 | 备注 |
|---|---|---|
| `ztg_atn2_le` 上界镜像 | `ztg_atn2_le` + dihY 级 corollary `ztg_dihY_le_arctan` | Kit A 同款分支分析（三分支 + 平凡支），假说形 `\|y\| ≤ s·x → atn2 ≤ arctan s`，与 `ztg_atn2_ge` 的 `s·\|y\| ≤ x → arctan s − π/2 ≤ atn2` 恰成镜像对 |
| 角点求值的 atn2 分支展开 | `ztg_dihY_eq_br1/_br2/_br3` | 分支保真的一次性泛化：br1 = V4 现行内联式（π/2 + arctan(r/√v)）；br2（Δ4<0 支，0_1_0_0 两处活）= `π − arctan(A/−Δ4)`；br3（Δ4>0 支，1_0_0_1 54 处 + 0_1_0_0 52 处活，含 1_0_0_1 主项在其自身 argmin 角点）= `arctan(A/Δ4)`。角点证书只需按地面值 norm_num 关分支比较 |
| 共享 atan/sqrt 括号 kit | `ztg_sqrt_bounds`（`^2` 端点形）、`ztg_atan_sqrt_div_bounds`（`arctan(√d/t)` 双侧，`g4v_atan_ratio_pos_bounds` 只盖 `t/√d` 的镜像） | br2/br3 角点的 arctan 自变量在分子上，正需此件 |
| 新 arctan 小括号（5/133、19/119 等） | `ztg_atan_shift_add`（`arctan y = π/4 + arctan((y−1)/(y+1))`，Ox3q1h 私件 `cvp_atan_shift` 的公开泛化）+ 直括 `ztg_arctan_5_133/_19_119/_21_179/_9_13_bounds` + 装配 `ztg_arctan_69_64/_69_50/_79_100_bounds` | 六债认证 D 值全覆盖：trio 0.82297 / 0_0_0_0 0.94373 / 0_1_0_0 0.66861 / 1_0_0_1 0.60554，双侧、宽度 2e-9 级（π 部分用 in-tree 1e-20 的 `g4v_pi_bounds`） |
| slice 模板 | `ztg_main_fun`（`Fin 6` 包装）+ `ztg_main_fun_cons`（Matrix 桥）+ 四枚按片步进 `ztg_step_of_concave_pair`（kink 三元组）/`ztg_step_of_concave`（端点对）/`ztg_step_of_mono_up_pair`/`_mono_dn_pair`（0_1_0_0 的 2.2 刀正则坐标单点候选）+ `ztg_boxInf_pos`（`Finset.inf'_mem` 正性桥）+ 总装 `ztg_main_pos_of_slice_corners` | 角点正性假说写成六重有界 `∀ cᵢ ∈ cands i`（消费端 `Finset.mem_insert`/`mem_singleton` 逐坐标 case 即可），pi 世界的桥在模板内一次做掉 |
| （点态装配，SCOUT §5 接线清单隐含） | `ztg_main_pos_of_gD` — `ztg_of_global_bounds` 的点态角点形 | 每张角点证书一次消费；逐角点 G/D 就是该角点自己的紧括号，razor 债 0_0_0_0 不吃亏 |
| 多项式侧保险 | `ztg_dihY_ge_arctan_of_Gpos`：`0 ≤ 4y1²Δ − s²Δ4²`（ztgG 展开形）⇒ `arctan s ≤ dihY` | 供可选 root-leaf 保险路线与任何均匀 D 捷径 |
| 盒边/lmfun 角点常数 | `ztg_two_hminus_le_kink`、`ztg_kink_le_two_hplus`、`ztg_kink_le_sqrt8`、`ztg_hminus_lt_h0`、`ztg_lmfun_hminus_eq/_bounds`、`ztg_lmfun_kink_zero` | `lmfun(√8/2)=0` 已在树（`lmfun_sqrt8_div_two`，Gamma4Sharp），不重复造 |

**冒烟两枚**（消费端接口端到端验证，非债务闭合）：
1. `ztg_smoke_0000_2hplus_pos : 0 < ztgMain 0 0 0 0 (2*hplus) 2 2 2 2 2`
   —— **0_0_0_0 的真实 W3 角点**（其 y1 片的 hi 端点），走
   `ztg_main_pos_of_gD` + in-tree V5 角点界 `g4v_corner_2hplus_bounds` +
   in-tree 槽归约 `g4v_2hp_dih_eq1` + in-tree `A1` 括号，数值侧条件
   norm_num 一次收。这就是 W1–W4 角点证书的逐张形状。
2. `ztg_smoke_slice_assembly`：退化盒 `lo = hi = (2hplus, 2⁵)` 走完
   slice 总装模板（hstep/hcorner 的消费端 pattern 全演练）。

## 3. 设计依据（本车道实测，非抄侦察）

- **角点 atn2 分支普查**（`probe/corner_atn2_probe.py`，[sampled]
  mpmath 50 dps）：六债塌缩候选集全角点 × S 和的 12 项 + D 和的 6 项
  dihY 求值逐个判支。结论：trio（1_0_0_0/0_0_1_0/0_0_0_1）与
  0_0_0_0 **全部 100% 落在分支 1**（V4 内联式即可，br1 泛化件每角省
  ~25 行）；1_0_0_1 有 **54 项落分支 3**、0_1_0_0 有 **52 项分支 3 +
  2 项分支 2**——SCOUT 未判过支，这是 W0 必须把 br2/br3 泛化做掉
  的实测依据（也解释了为何「atn2_le 上界镜像」在 L2 侧真正要用到的
  形状是 br2/br3 的精确归约，而不是粗包络）。
- **括号常量可行性**（`probe/bracket_constants.py`）：order-32
  交替 Taylor 的 1e-11 尾门对 5/133、19/119、21/179、9/13 全部可行
  （最差 9/13 尾项 6.4e-13）；79/100 尾项 3.4e-9 超门 ⇒ 走 π/4 移位
  到 21/179（`arctan(79/100) = π/4 − arctan(21/179)`，数值验证逐位）；
  69/64、69/50 移位恒等式数值验证成立
  （`arctan_add` 在 x=−1 处的精确等式，同 Kit A `ztg_arctan_8_5_lb`
  的证明形状）。
- **括号方向核查**：69/64 装配下界 = π/4_lo + arctan(5/133)_lo =
  0.8229744517401… ≥ 0.8229744517 ✓；上界 ≤ 0.8229744538 ✓。其余
  同法逐条（见 Evidence §2）。

## 4. 编译与验收（岛协议）

- **岛协议**（PR-19/PR-36 纪律）：`stage/` 为复制式岛池（0 符号链接），
  `lane_olen.sh`（ztg-bernstein-pilot-w1 同款）= 3 槽信号量
  `/tmp/lean_slot{1,2,3}.d` + `orch_guard`（lean ≤3 ∧ RSS ≤24GB ∧
  pressure <2）+ nice 19 + PPID 自杀 + 主仓 `.lake` 只读。
- **为何岛**：主仓 `.lake` 树缺 `Kepler/Text/ZTGDihKit.olean`（Kit A
  落库后未回灌；`NliBanksZTGIJCF4Dih`/`Gamma4ValArctan2`/
  `Gamma4ValCorner0` 同缺）。本债闭包中缺的只有 ZTGDihKit 一件 ⇒ 先在
  岛内从仓内源编译 `ZTGDihKit.olean` 落岛，再编 W0 模块（LEAN_PATH=
  岛:主仓，岛条目先行，其余 import 回落主仓条目——回退行为经
  `FallbackProbe` 实测确认后才依赖）。
- 编译表（每件：RC / error / 墙钟 / 峰值 RSS）见 §6。
- **验收双检**：error 计数 0 ∧ 文件尾 34 条 `#print axioms` 全部恰
  `[propext, Classical.choice, Quot.sound]`（标准三）。**编排者亲跑**
  `#print axioms` 名单见 Evidence §4（34 条全列）。

## 5. 主仓接触面

- 主仓 tracked 文件 **零改动**（本件纯新增文件，走 patch.diff 交付）。
- 主仓 `.lake` 只读（岛协议，未写入任何 olean）。
- 585 信任基座零触碰；certtm 未动；在飞未跟踪件（Iys 系）未碰。

## 6. 编译表

| # | 件 | RC | error | 墙钟 | 峰值 RSS | 备注 |
|---|---|---|---|---|---|---|
| 1 | `ZTGDihKit.olean`（岛内预建） | 0 | 0 | 12.95 s | 5.76 GB | 仓内源（Kit A，`f47d472f` 落库版），岛内出 olen；文件尾 9 条 `#print axioms` 全恰标准三（logs/compile_w0_ztgdihkit.txt） |
| 2 | `ZTGJointKit.lean`（W0 本体，第 3 轮定型） | 0 | 0 | 7.28 s | 5.84 GB | 34 条 `#print axioms` **全 34/34 恰标准三**，零 sorryAx、零 error、零 warning（logs/compile_w0_ztgjointkit_attempt3.txt） |

三轮迭代史（诚实账）：attempt 1 首轮 9 处局部错（arctan_inv_of_pos 的等式形、
div_eq_div_iff 实参序、mono_dn 假说形状装反、Finset.pi 依赖函数实参、
`ztgW_pos` 所在模块漏 import、antisymm 方向、inf'_mem 实参缺一）；attempt 2
收敛到 1 处（boxInf_le_of_slice_min 的隐式 `x` 需先 `intro`）；attempt 3 全清。
三证负担全在轻量装配层；重件（br1/br2/br3、全套 Taylor 括号、冒烟）首轮即过。

## 7. 给编排者的落库提示

1. `git apply --check patch.diff` → apply（纯新增单文件）。
2. 闸：模块级 `lake env lean` 单文件（或岛协议同款）+ 编排者亲跑
   `#print axioms`（名单见 Evidence §4）。roots 步按 §4 纪律跳过
   （纯新增 diff，①②③ 替代口径）。
   **注意**：主仓 `.lake` 缺 `ZTGDihKit.olean`，编排者闸前需先补建
   `lake env lean -o .lake/build/lib/lean/Kepler/Text/ZTGDihKit.lean
   lean/Kepler/Text/ZTGDihKit.lean`（严格 1 进程；该件在岛内已验
   RC=0 标准三），否则任何 import 它的模块（含 W1–W4 后续件）在主仓
   直接编译会以「olean does not exist」拒载。建议编排者落库时顺手
   回灌（同 C840 `LocalAuto1.olean` 回灌先例）。
3. 对表：`docs/priority-queue.md` §1（在飞：本车道 W0 收线）+ §8
   （一条日志：W0 落库，六债 joint-6 战役开工，W1 trio 在备）。

## 8. 诚实账（含未竟事项）

- **[sampled] 边界**：本件所有 NEW 数值结论（分支普查、括号常量可行性）
  是高精度采样 + 可行性核算；**落库件本身不含任何采样资产**——每个
  进文件的数值断言（括号、冒烟）都有 order-32 Taylor / in-tree V5 界
  的内核证明，即 §7.1 的「采样结论不得直接当已验资产」纪律已执行。
- 角点值证书的 hminus 相关逐角点工作（含 2hminus 为无理数时的
  γ4/S/D 单调括号化）属 W1–W4 的 L2 范围，W0 只提供泛化工具与
  精度档论证（0.108615–0.108654 的 lmfun(hminus) 括号已入 kit）。
- 模块尾部 `#print axioms` 全表在 Evidence §4；若编排者亲跑发现任何
  非「propext/Classical.choice/Quot.sound」条目，即判本交付作废。
- W1（trio 一张表）的施工面已被 W0 全部覆盖（8 片 kink/凹步进 ×
  36 值库 + 3 适配器）；预算校正见 Evidence §5。
