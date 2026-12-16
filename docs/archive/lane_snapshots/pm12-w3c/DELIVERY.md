# DELIVERY — pm12-w3c（pmPlaneCrowding 收口 Wave 3c：hG6k6d2 + hG6k5 双槽）

日期：2026-10-28。基座 = base v2 `/tmp/lane_pm12w3c/LA35.lean`（35,122 行 =
现 HEAD + pm12 W1 kit + W2b kit + W2a kit，唯一代码 sorry = :8950 `hroot`）。
工作区 /tmp/lane_pm12w3c；主仓只读零改动；零 lake；`/tmp/lfainteg/` 未触。
探针基础设施：全程使用编排者快照路径 `LEAN_PATH="$(cat /tmp/leanpath_pm12.txt)"`
（换轨通知已执行，`/tmp/leanpath.txt` 未再使用）。

## 0. 诚实结论（先读）

**本波未关闭任何一个前提槽**（`pm12HrootTree_p35` 的 hG6k5 / hG6k6d2 析取
原样未动；:8950 根 sorry 原样未动；diff 纯插入 +548/−0，round-trip 双向
cmp IDENTICAL）。本波交付：

(a) **14 件已编译、零 sorry 的新件**（全 standard-three axcheck ✓）：
线代地基 T1（正交平行）/ T2（平行环对弦挤压）、主镖读数展开 DARTREAD、
方位符号→方位角双 helps（AZle/AZGe）、方位数值常数三件（α₀≤π/3、
β₀<3α₀、2α₀≤β₀）、对窗挤压 PairRefine、打包击杀 SlotKill（符号结论形）。
全文件直译 1/1 轮 EXIT=0、sorry 计数不变（唯一代码 sorry 仍为 :8950 根）。

(b) **数学再定尺（本波主要产出）**：对 W2a §3.1/§3.2 蓝图的逐支重推发现
两槽的核心结构是一个**统一即时击杀**（见 §2），W2a 预估的 150–350 行挤压树
大部分不会被执行；同时把真正存活的残差收窄为**两个明确角落**（§3 残差账）。

## 1. 新件清单（14 件 private `_p35`，全部零 sorry、standard-three）

插入点：base v2 :8834 之后（= W2a 件 `pm12OrthoTriple_p35` 末行后、
`pmPlaneCrowding_p35` docstring 前），纯插入单 hunk +548/−0。

| # | 件名 | 内容 |
|---|---|---|
| 1 | `pm12w3cDartRead_p35` | **主镖读数展开**：a = a'+s·ax, b = b'+t·ax（a',b',x ⊥ ax）⟹ (a×b)⬝x = s·(ax⬝b'×x) − t·(a'⬝ax×x)。T0 杀 a'×b' 项、dot_cross_self 杀自叉项、pmDetCyc 轮换混合项。 |
| 2 | `pm12w3cOrthoParallel_p35`（**T1**） | x ⊥ ax, y ⊥ ax, (x×y)⬝ax = 0, x ≠ 0 ⟹ ∃c, y = c•x。坐标法：三组交比恒等式 (xᵢyⱼ−xⱼyᵢ)·‖ax‖² = det·ax_k（linear_combination 自 T0 型展开），按 x 非零坐标取 c。 |
| 3 | `pm12w3cSandwich_p35`（**T2**） | 平行环对挤压：w = c•u、双 annulus、dist(u,w) ∈ [2, cstab] ⟹ False（同向射线 pmNotSameRay；反向 chord = 范数和 ≥ 4 > cstab）。 |
| 4–5 | `pm12w3cCosMidLo/Hi_p35` | 0<z<π 与 π<z<2π 的 cos 严格内界（−1 < cos z < 1）。 |
| 6 | `pm12w3cCosM1_p35` | 反向射线（y = c•x, c<0）⟹ cos(azim x y) = −1（pmAzimOrthoCos + 范数计算）。 |
| 7–8 | `pm12w3cAzLe_p35` / `pm12w3cAzGe_p35` | **符号→方位角双 helps**：(x×y)⬝ax ≥ 0 ⟹ azim ≤ π；(x×y)⬝ax ≤ 0 ⟹ π ≤ azim。退化支（det = 0）走 T1 + cos 中界 + chord≥2 反同线（pmOrthoTriAzimNe0/pmNotSameRay）。 |
| 9 | `pm12w3cAlphaCos_p35` | cos α₀ = 2719/3969（Real.cos_arccos）。 |
| 10 | `pm12w3cAlphaLePi3_p35` | α₀ ≤ π/3。 |
| 11 | `pm12w3cBetaLt3Alpha_p35` | **β₀ < 3α₀**（cos 3α₀ = 4c³−3c 精确有理 + cos 单调）。挤压机器的引擎常数。 |
| 12 | `pm12w3cTwoAlphaLeBeta_p35` | 2α₀ ≤ β₀（窗口非空性）。 |
| 13 | `pm12w3cPairRefine_p35` | **对窗挤压**：两个 ⊥ax 环点的 u-参照方位同落 [Lo, Hi]、Hi−Lo ≤ β₀−2α₀、相互 chord ≥ 2 ⟹ False（链式 + Gap46 + β₀<3α₀）。 |
| 14 | `pm12w3cSlotKill_p35` | **双镖即时击杀**（符号结论形）：sd1 : 0 ≤ u⬝(w×ax)、sd2 : u⬝(w×ax) ≤ 0 + annulus + 对角弦 [2, cstab] ⟹ False（T1 + T2 链）。 |

## 2. 数学再定尺：两槽的统一即时击杀结构

W2a §3.1/§3.2 蓝图按「离面 witness 的高度八分 + 方位窗逐支挤压」定尺。
逐支重推发现：**slot witness 永远与某个面内对角端点 z ∈ {u, w} 环相邻**，
而 z 的两条翼镖在同侧端点 z' 读出**同一个行列式 det[z, z', ax] 的反号倍数**：

* 低翼镖（z 的另一邻，高度只需 t ≥ 0，由 hup 投影保证）：读数
  t_low · det[z, z', ax] ≥ 0；
* 高翼镖（witness 为镖头，t_xm > 0 严格）：读数 −t_xm · det[z, z', ax] ≥ 0，
  强推 det ≤ 0；

⟹ det = 0 ⟹ **T1 ⟹ 对角对平行 ⟹ T2 环对挤压 ⟹ False**。
注意低翼镖必须**严格离面**该方向才有效（t_low = 0 时读数无信息）——
这正是各树仍需按「低翼镖高度」分裂的原因。

各配置的归约（θ_w := azim u w）：
* **k6d2 情形 A**（witness = vv(a6+1)，即 u 的后继）：v5 = vv(a6+5) 高 ⟹
  SlotKill 即杀；v5 面内 ∧ v4 高 ⟹ dart (v4,v5)@w + dart (y1,w)@v5
  ⟹ azim w v5 = π ⟹ 链（azim w u ≤ azim w v5 = π）⟹ azim u v5 = π −
  azim w u ∈ (0,π) vs dart (u,y1)@v5 的 azim u v5 ≥ π 矛盾；v5、v4 全面内
  ⟹ δ-窗（azim v· u ∈ [α₀, α−α₀]，α := azim w u ∈ [α₀,β₀]）+ chord v4–v5
  ≥ 2 ⟹ PairRefine。**情形 A 全闭**（y1 = witness 恒高，楔 unconditional）。
* **k5 gap-2**（w = vv(a5+2)，witness ∈ {vv(a5+1), vv(a5+3)}）：
  p-wit（v1 高）：{v4 高 ⟹ SlotKill；v3 高 ⟹ dart (w,v3)@u ⟹ azim w u ≥ π
  vs azim w u = 2π−θ_w ∈ [α₀,β₀] 矛盾；v3、v4 面内 ⟹ 对窗挤压}；q-wit
  （v3 高）：{v1 高 ⟹ 双镖 ⟹ azim w u = π ∉ 弦窗；v4 高 ⟹ dart (v4,u)@w
  ⟹ azim u w ≤ π vs θ_w ≥ 2π−β₀ > π 矛盾；v1、v4 面内 ⟹ 对窗挤压}。
  **gap-2 双 witness 全闭**。
* **k5 gap-3**：q-wit（witness = vv(a5+4) = w 的后继）：{v1 高 ⟹ SlotKill
  （低翼 = v4 = witness 高）；v1 面内 ∧ v2 高 ⟹ dart (v2,w)@u 反号矛盾；
  v1、v2 面内 ⟹ θ ∈ [α₀, θ_w−α₀] 对窗挤压}。**全闭**。
  p-wit（witness = vv(a5+1) = v1 高）：{v2 面内两支全闭（v4 面内 ⟹
  θ_v2 = θ_w 同线 NotSameRay；v4 高 ⟹ dart (v4,u)@v2 ⟹ azim u v2 ≤ π vs
  θ_v2 ∈ [θ_w, 2π−α₀] 矛盾）；v2 高 ∧ v4 高 ⟹ dart (v4,u)@w 即杀；**残差**：
  v2 高 ∧ v4 面内（θ_v4 ∈ [θ_w+α₀, 2π−α₀] 的 4° 级窄带，需三弦范数积
  挤压，见 §3）}。

## 3. 诚实残差账（两处，均为「面内点 + 高点投影自由」角落）

* **R-w3c-1（k5 gap-3 p-wit）**：v2 高 ∧ v4 面内。v4 已钉入
  [θ_w+α₀, 2π−α₀]（θ_w ∈ [2π−β₀, 2π−2α₀] 同时被逼），v2 的投影方位自由。
  候选杀形：三弦范数积挤压（c(u,w) ≤ cstab 于大方位 + c(w,v4) ≥ 2 于小方位
  ⟹ ‖w‖ 被双向夹紧 ⟹ ‖v4‖ > 2.52）——边界情形 Δ = α₀ 处 margin ~0.19，
  可写成 `dist² ≥ a²+b²−2ab·cos(β₀−α₀)` 型 linarith 挤压，但 cos(β₀−α₀)
  需 sin α₀ 的上下界（2891/3969 ≤ sin α₀ ≤ 2892/3969）双端有理化。
  定尺 ~60–80 行 + 树装配 ~60 行。
* **R-w3c-2（k6d2 情形 B = witness vv(a6+3)）**：y1 面内支。y1 高支已闭
  （v5 高 ⟹ azim u w = π 弦窗矛盾；v5 面内 ⟹ azim w v5 = π 链式矛盾，同
  情形 A 的 K2）。y1 面内时楔为 [θ_w−π, θ_w−α₀]（宽 133°），v4/v5 四个高度
  组合中：v5 高 ∧ v4 面内已闭（azim v5 u ≤ π vs 楔 θ_v5 ≤ θ_w−α₀ < π）；其余
  组合存活，需 §R-w3c-1 同款三弦挤压 + y1 的双枝边窗（[α₀,θ_w−α₀] ∪
  [2π−β₀, θ_w]）分拆。定尺 ~120–180 行。

## 4. 装配实例化行（下一车道；树件按 §2 装配后）

`pm12HrootTree_p35` 内两处槽调用（k=5 gap-2 :8129、k=5 gap-3 :8165、
k=6 gap-2 :8227 附近）将 `hG6k5 j ⟨cu,du,hcu⟩ ⟨cw,dw,hcw⟩ hupR ⟨xm, hwit, hoff⟩`
替换为（以 k=6 gap-2 p-侧为例，情形 A 树装配后）：
`exact pm12w3cG6k6d2CaseA_p35 hscs hdiag hdist hp hq hBB hE hFF hk6 hgap2 j
⟨cu,du,hcu⟩ ⟨cw,dw,hcw⟩ hupR ⟨vv (a6+1), Or.inl (by rw [ha6d]), hx1P⟩`；
k=5 两分支同理换成 `pm12w3cG6k5Gap2_p35 / pm12w3cG6k5Gap3_p35`（残差角落
装配 §3 的挤压件后并槽）。本波交付的 `pm12w3cSlotKill_p35` 即两树共用的
核心击杀件（T1+T2 链已并）。

## 5. 纪律账

- 主仓 tracked 零改动（只读）；工作区 /tmp/lane_pm12w3c；零 lake；
  `.lake/` 未触；`/tmp/lfainteg/` 未触；探针换 `/tmp/leanpath_pm12.txt` 后
  未再用旧路径。
- 全文件直译 1/2 轮（`probe_fullfile.log`，EXIT=0 / 0 error）；axcheck
  孪生 1/2 轮（`axioms.log`，EXIT=0，14 件全部 standard-three、零 sorryAx
  新增）；微探针 ~20 轮（`probe1.log` 为最后一轮 EXIT=0 前的状态留档）。
- diff 纯插入单 hunk +548/−0；`pm12HrootTree_p35`、W1/W2a/W2b 件与 :8950
  根 sorry 逐字未动；git apply 正向 → cmp 与 LA35w3c.lean IDENTICAL、
  反向 → cmp 与 base v2 IDENTICAL（round-trip 双向校验 ✓）。
- 新件零 sorry / 零 native_decide / 零新增 open Classical；`#print axioms`
  14 件全部 [propext, Classical.choice, Quot.sound]。

## 6. 预算自报（2×）

- 工具调用 ≈ **84**（读快照/仓/文件 20、探针编译 16、文件写改 28、校验交付
  8、其余 12）——110 限内。
- 墙钟 ≈ **150 min**（预算 120 超支 ~25%；主因：T1/AZ 件的坐标—方位换行的
  Lean 环境坑轮（cos 单调/strict 引理名、Fin 字面量 rw、lemmas 顺序）迭代
  超预估；树件在剩余预算内未起编译，按 §2/§3 蓝图 + 已编译工具件交付）。
- 全文件直译 1/2、axcheck 1/2（快照口径）。
