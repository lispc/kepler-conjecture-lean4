# DELIVERY — 车道 `ejrcfjd-dw-B2-pred-w1` — EJRCFJD 深水攻坚（车道 B2：前沿 F1 方位环前驱存在性）

- 日期：2026-10-31　|　基底：B 车道终态 `~/c17_backup/lane_snapshots/ejrcfjd-dw-B-orbit-w1/LA35Sfx31u.lean.final`（6668 行，`head -6668 | cmp` 交付前实测通过）
- 产出：`kit-dw-B2.diff`（**单 hunk 末尾纯追加 +455 行**，`@@ -6666,3 +6666,455 @@`；patch 正向 `cmp` FORWARD_IDENTICAL、`patch -R` 反向 REVERSE_IDENTICAL 双实测）；文件终态 7120 行；**公开件 4 + 机器反例**
- 自报预算：**工具调用 ≈43/110（2× 口径 ≈86/110）**；**墙钟 ≈60 min（20:55–21:55），2× 口径 ≈2h**——按条款边界内收尾
- 纪律实测：主仓 tracked 零改动（全部工作在 `/tmp/la35split/lane_B2/` 与 `$S`）；零 `lake` 子命令；未触 `lean/.lake/`；探针单进程串行 `nice -n 19` + `lean -M 12000`（发前 `ps aux | grep 'bin/lean '` 查占用，与 lane_NC 交替让槽）；新增件零 sorry / 零 admit / 零 native_decide / 零 open Classical（grep + axioms 实测背书）；warning 多重集与基底**逐位一致**（51 条，sorted-diff 实测 IDENTICAL）

## 0. 裁定（诚实账）：**F1 逐字陈述为假——机器证伪，不交付假定理**

任务书指定的 B-DELIVERY §3 F1 陈述（`azimCyclePred_p35`：仅 `W.Finite` + `z ∈ W` + `∃ y ∈ W, y ≠ z`）**不可证**。本波以 Lean 定理 `b2AzimCyclePredFalse_p35` 给出反例：

> 取任意 `u₀ ≠ 0` 的右手 ON 标架（`exists_on3_eq_smul`）`e = f1`、`ax = f3`，令 `W = {-e, e, 2·e}`、`u = ax`、`z = -e`。
> - `e` 与 `2·e` **同射线**：正实数倍点方位为 0（`b2AzimSmulZero_p35`）；
> - 自 `z = -e` 看两竞争者方位均 **π**（`b2AzimSmulPi_p35`，负实数倍方位 π）；
> - 自 `z` 处 ε-谓词的范数次序被打平（同线点投影范数同为 1 ≤ 2，`projection` 逐字计算）；
> - 三个点的 ε-值全部**钉死** ≠ -e：`z` 处谓词首合取 `t ≠ z`；`e`/`2e` 处唯一见证分别是 `2e`/`e`（方位 0 < π 严格支配），ε-值 = z₀ 在 `q := 2e`/`e` 处违反支配。
> 故 `∀ x ∈ W, azimCycle_p3 W 0 ax x ≠ z`，与 F1 结论矛盾。

**失败机制精确定尺**：`azimCycle_p3` 的 ε-argmin 以「方位主序 + 投影范数次序」取后继。同射线（正实数倍）点对之间方位恒 0、投影范数沿线恒同，导致 (i) 后继映射在射线类内可成 2-循环（`e ⇄ 2e`），(ii) 从射线类点看外部点方位 > 0 永远输给同射线点。因此只要 `W` 内存在「非 z 的同射线对」，z 的前驱即不存在；反之若所有方位-自-z 值两两互异（无同射线对、无同水平向点），z 的前驱恒存在。**缺失的正是「一般位置」假设。**

## 1. 件清单（`kit-dw-B2.diff`，均 `Kepler.Text` 内、公开 `theorem`、b2 前缀）

| 件 | 内容 | 前提 |
|---|---|---|
| `b2AzimCyclePredInj_p35` | **修正纯引理（F1 闭合形）**：`∃ x ∈ W, azimCycle_p3 W 0 u x = z`，在 `hinj : Set.InjOn (fun p => azim 0 u z p) W` 前提下 | `hWf : W.Finite`、`hzW : z ∈ W`、`h2 : ∃ y ∈ W, y ≠ z`、`hinj`（方位-自-z 单射 = 一般位置） |
| `b2AzimCyclePredFalse_p35` | **机器反例**：`¬ ∀ W u z, W.Finite → z ∈ W → (∃ y ∈ W, y ≠ z) → ∃ x ∈ W, azimCycle_p3 W 0 u x = z` | 无 |
| `b2AzimSmulZero_p35` | **T1（纯）**：`azim 0 u y (c • y) = 0`（`0 < c`）——`azim_eq_zero_iff`（AZIM_EQ_0）+ `affGt_pair_iff` 射线关系 `y = c⁻¹•(c•y)` | `hcol : ¬Collinear3 0 u y` |
| `b2AzimSmulPi_p35` | **T2（纯）**：`azim 0 u y (c • y) = Real.pi`（`c < 0`）——基底私有件 `ozAzmPi_p35`（LDURDPN 核心：轴锥开段 `(-c)•y + 1•(c•y) = 0` 跨轴线）的 8 行应用 | `hcol : ¬Collinear3 0 u y` |

修正引理证法（全部复用栈内已有件，零新方位算术）：
1. `Set.exists_max_image` 取 `x ∈ W ∖ {z}` 为 `θ(p) := azim 0 u z p` 的 argmax；
2. `hinj` + `azim_self` 推出：`u ≠ 0`、`θ(z)=0`、`∀ p ∈ W, p ≠ z → θ(p) ≠ 0`、`¬Collinear3 0 u z`、`∀ p ∈ W, p ≠ z → ¬Collinear3 0 u p`（共线支使方位归零与 `hinj` 矛盾）；
3. `hinj` + argmax 把 `θ(q) ≤ θ(x)` 加严为 `θ(q) < θ(x)`（θ-tie ⟹ `q = z`，与 `q ≠ z` 矛盾——注意若仅要求「θ 非零」不排除同水平向 tie，该情形引理仍假，见 §0）；
4. **`azimAddTriple_p35`**（LA35Pre:4161，FAN-free 方位加法，hle 支取 `θ(q) ≤ θ(x)`）给 `azim 0 u q x = θ(x) − θ(q)`；两个 **`azim_compl`**（AZIM_COMPL）给 `azim 0 u x z = 2π − θ(x)`、`azim 0 u x q = 2π − (θ(x) − θ(q))`；
5. 严格支配 `azim(x→z) < azim(x→q)` ⟸ `θ(q) > 0`（linarith）；ε-谓词在 `q = z` 支 tie-self 通过、在 `t ∈ W∖{x,z}` 支被支配反向矛盾 ⟹ **ε-见证唯一 = z**（`Classical.epsilon_spec` + 唯一性，B4 同构收尾）。

## 2. 消费形（下游 4 槽装配配方）

`hstepSlotOfPred_p35`（B 车道 B6，基底第 **6609–6610 行**）的 `hpred` 槽逐字核对：

```lean
    (hpred : ∀ u ∈ ⋃₀ E', ∀ z ∈ EE_p3 u E',
      ∃ x ∈ EE_p3 u E', azimCycle_p3 (EE_p3 u E') (0:V3) u x = z) :
```

供给配方（B-DELIVERY §2 配方修订版）：
```lean
hpredE := fun u hu z hz =>
  b2AzimCyclePredInj_p35 (eeFiniteOfAugFan_p35 hfanAug.2.2.1.1 hVf u) hz
    (h2E u hu z hz) (hinjE u z)
```
- `hfin` 支 = B8 `eeFiniteOfAugFan_p35`（闭合）；`h2` 支 = B6 槽形原样（前沿 h2，未变）；
- **`hinjE u z : Set.InjOn (azim 0 u z) (EE_p3 u E')` 是新增前提**——即 `EE_p3 u E'` 内**无同射线对**（无同水平向点）：`EE_p3 u E'` 的元在 Kepler 局部扇内落在球面 `‖v‖ = 2`（中心 0）上，同方位 ⟹ 水平投影正实数倍 ⟹ 范数相等 ⟹ 点相等。该排出链需 sphere-norm 几何（`FAN 0 V E` 的 ball/sphere 合取），属 **gap C/E 接口**——与 B 车道 DELIVERY §3 角点支同账，非本车道预算。若下游无法从根排出，装配的 `hstepU/hstepW` 需在 `h2E` 旁并列挂 `hinjE` 前提（防御形态）。

## 3. HOL 对应说明

F1 无独立 HOL 引理——`ivs_azim_cycle` 的 ε-前驱在 chapter 2 体内隐式使用（local_lemmas1.hl:2233 `FACE_MAP_AT_TURNING_DART` 体内的 `IVS_AZIM_EQ_INVERSE_SIGMA_FAN` + `UNIQUE_SIGMA_FAN` 链）：HOL 的 `sigmaFan` 邻域上方位单射**隐式成立**（`sigma_fan` 的点在球面、非对角互异 ⟹ 无同射线对），纯化到任意有限 ≥2 元集后该一般位置前提丢失——这正是 B-DELIVERY 陈述假、本波修正形真的根本原因。修正引理把 HOL 的隐式几何事实显式化为 `hinj`，与 HOL 语义逐点对应；反例则在 HOL 语境下不可实现（球面点无正倍点对），故本波结论与 HOL 理论无冲突。

## 4. axioms 实测（`probe_ax.log`，EXIT=0，0 error）

| 件 | axioms |
|---|---|
| `b2AzimCyclePredInj_p35` / `b2AzimCyclePredFalse_p35` / `b2AzimSmulZero_p35` / `b2AzimSmulPi_p35` | 全部 `[propext, choice, Quot.sound]`（标准三 ✓） |

## 5. 终态实测（`probe.log`，全文件 7120 行直译）

- **EXIT=0，0 error**；warning 51 条，多重集与 B 车道终态 `probe.log` **sorted-diff IDENTICAL**（实测，含追加块零新 warning）。
- 纯追加 `head -6668 | cmp` 通过（既有行含空行零改动）；禁词 grep：新块仅注释行「零 sorry。」文字命中，代码零命中。
- 命名查重：四件名 + `azimCyclePred_p35` 在基底与 LA35Pre 内零命中（各件唯一）。
- 依赖栈内件清单：`azimAddTriple_p35`（LA35Pre:4161）、`azim_compl`/`azim_eq_zero_iff`（Kepler.Geom.AzimLemmas，经 LA35Pre 导入链在作用域）、`ozAzmPi_p35`（基底私有件，同文件可见）、`azim_self`/`azim_nonneg`/`azim_lt_two_pi`（Kepler.Geom.Azim）、`Set.exists_max_image`/`exists_min_image`（Mathlib）、`exists_on3_eq_smul`（ON 标架，反例构形）。

## 6. 迭代账 + 留档

- dev 探针 6 轮（Bdev2.lean：骨架 → sub_zero/ofLp 推压 → smul_eq_mul → hc.ne 方向 → 字面量替代 subst → 全绿 EXIT=0）+ axioms 探针（`Bdev2_ax.lean` 限定名修正后并入终态 `LA35Sfx31u_ax.lean` 重跑）+ 终态全文件 2 轮（52→51 warning 修 unused-simp 后复跑核对）。
- 关键修：`sub_zero`（非 `sub_self`）成对消 `x − 0`；V3 点积在 `WithLp.ofLp` 包裹下先 `WithLp.ofLp_smul` 再 `smul_dotProduct`/`smul_eq_mul`；`affGt_pair_iff` 的 `hv0v1` 方向 `Ne.symm hu0`；`InjOn` 消费方向的结语变元须与结论 `≠` 两侧一致；case-分析用 `rw [hx0] at hxval` + 字面量点替代 `subst`（subst 杀变量致 lambda 失名）；ε-项方程走 `show (if …) = …` + `if_neg` 方程 + `Classical.epsilon_spec`。
- 留档：`kit-dw-B2.diff`（单 hunk +455，ROUNDTRIP 双向 IDENTICAL）、`LA35Sfx31u.final.lean`（终态 7120 行）、`probe.log`（终态）、`probe_ax.log`（含 #print 行）、`Bdev2.lean`（开发沙盒，含 dev 版 `ozAzmPi` 副本——交付文件内已换回基底私有原件 `ozAzmPi_p35`）。
- 下游交接：F1 槽 = `b2AzimCyclePredInj_p35` 供 `hpred`（附 `hinjE` 前提，gap C/E 内排出）+ F2（hvisit 抽象窗口供给，gap C/E/F 联合章）+ 角点排除（gap C/E 内）——三线并账后 B-DELIVERY §2 四槽配方即可全闭合。
